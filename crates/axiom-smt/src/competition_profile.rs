use axiom_smt::reader::{Node, NodeKind, TokenKind};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CompetitionTrack {
    SingleQuery,
    Incremental,
    ModelValidation,
    #[allow(
        dead_code,
        reason = "The command matrix covers Unsat Core before the CLI exposes that track."
    )]
    UnsatCore,
    Parallel,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ProfileOption {
    PrintSuccess,
    ProduceModels,
    ProduceUnsatCores,
    Other,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum NamedTerms {
    None,
    TopLevelAssertion,
    /// Includes every named occurrence below the complete assertion term.
    Nested,
}

/// Track-relevant command shape; the executor validates syntax and logic support.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CommandClass {
    SetOption(ProfileOption, bool),
    SetLogic,
    SetInfo,
    DeclareSort(usize),
    DefineSort(usize),
    DeclareFun,
    DefineFun { named: bool },
    DeclareDatatype,
    DeclareDatatypes,
    Assert(NamedTerms),
    CheckSat,
    Push(usize),
    Pop(usize),
    GetModel,
    GetUnsatCore,
    Exit,
    CheckSatAssuming,
    Reset,
    ResetAssertions,
    GetValue,
    GetOption,
    GetInfo,
    GetAssertions,
    GetAssignment,
    GetProof,
    DeclareConst,
    DefineConst,
    DefineFunRec,
    DefineFunsRec,
    Echo,
    Other,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Artifact {
    Model,
    UnsatCore,
}

impl Artifact {
    fn option(self) -> ProfileOption {
        match self {
            Self::Model => ProfileOption::ProduceModels,
            Self::UnsatCore => ProfileOption::ProduceUnsatCores,
        }
    }
}

struct TrackRules {
    print_success: bool,
    artifact: Option<Artifact>,
    incremental: bool,
    named_assertions: bool,
    exit_required: bool,
}

impl CompetitionTrack {
    fn rules(self) -> TrackRules {
        match self {
            Self::SingleQuery | Self::Parallel => TrackRules {
                print_success: false,
                artifact: None,
                incremental: false,
                named_assertions: false,
                exit_required: false,
            },
            Self::Incremental => TrackRules {
                print_success: true,
                artifact: None,
                incremental: true,
                named_assertions: false,
                exit_required: true,
            },
            Self::ModelValidation => TrackRules {
                print_success: false,
                artifact: Some(Artifact::Model),
                incremental: false,
                named_assertions: false,
                exit_required: false,
            },
            Self::UnsatCore => TrackRules {
                print_success: false,
                artifact: Some(Artifact::UnsatCore),
                incremental: false,
                named_assertions: true,
                exit_required: false,
            },
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Phase {
    PrintSuccess,
    ArtifactOption,
    Logic,
    Body,
    Exited,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TrackCommandProfile {
    track: CompetitionTrack,
    phase: Phase,
    depth: usize,
    checked: bool,
    artifact_seen: bool,
    artifact_required: bool,
    exit_required: bool,
}

#[must_use]
pub(crate) struct PendingTransition {
    before: TrackCommandProfile,
    after: TrackCommandProfile,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ProfileError {
    RequiredPrintSuccess,
    RequiredArtifactOption,
    RequiredLogic,
    ForbiddenCommand,
    NamedTerm,
    RepeatedCheck,
    ScopeNumeral,
    ScopeUnderflow,
    ScopeOverflow,
    ArtifactOrder,
    MissingCheck,
    MissingArtifact,
    MissingExit,
    AfterExit,
    StaleTransition,
}

impl TrackCommandProfile {
    pub(crate) fn new(track: CompetitionTrack) -> Self {
        Self {
            track,
            phase: Phase::PrintSuccess,
            depth: 0,
            checked: false,
            artifact_seen: false,
            artifact_required: false,
            exit_required: false,
        }
    }

    /// Stages a classified command without changing the profile.
    pub(crate) fn preflight(
        &self,
        command: CommandClass,
    ) -> Result<PendingTransition, ProfileError> {
        let rules = self.track.rules();
        let mut after = self.clone();
        match self.phase {
            Phase::PrintSuccess => {
                if command == CommandClass::SetLogic {
                    after.phase = Phase::Body;
                } else if command
                    != CommandClass::SetOption(ProfileOption::PrintSuccess, rules.print_success)
                {
                    return Err(ProfileError::RequiredPrintSuccess);
                } else {
                    after.exit_required = rules.exit_required;
                    after.phase = if rules.artifact.is_some() {
                        Phase::ArtifactOption
                    } else {
                        Phase::Logic
                    };
                }
            }
            Phase::ArtifactOption => {
                let artifact = rules.artifact.ok_or(ProfileError::RequiredArtifactOption)?;
                if command == CommandClass::SetLogic {
                    after.phase = Phase::Body;
                } else if command != CommandClass::SetOption(artifact.option(), true) {
                    return Err(ProfileError::RequiredArtifactOption);
                } else {
                    after.artifact_required = true;
                    after.phase = Phase::Logic;
                }
            }
            Phase::Logic => {
                if command != CommandClass::SetLogic {
                    return Err(ProfileError::RequiredLogic);
                }
                after.phase = Phase::Body;
            }
            Phase::Body => after.apply_body(command, &rules)?,
            Phase::Exited => return Err(ProfileError::AfterExit),
        }
        Ok(PendingTransition {
            before: self.clone(),
            after,
        })
    }

    /// Applies a staged transition after command execution succeeds.
    pub(crate) fn commit(&mut self, pending: PendingTransition) -> Result<(), ProfileError> {
        if *self != pending.before {
            return Err(ProfileError::StaleTransition);
        }
        *self = pending.after;
        Ok(())
    }

    pub(crate) fn finish(&self) -> Result<(), ProfileError> {
        match self.phase {
            Phase::PrintSuccess => return Err(ProfileError::RequiredPrintSuccess),
            Phase::ArtifactOption => return Err(ProfileError::RequiredArtifactOption),
            Phase::Logic => return Err(ProfileError::RequiredLogic),
            Phase::Body | Phase::Exited => {}
        }
        let rules = self.track.rules();
        self.require_complete(&rules)?;
        if self.exit_required && self.phase != Phase::Exited {
            return Err(ProfileError::MissingExit);
        }
        Ok(())
    }

    fn require_complete(&self, rules: &TrackRules) -> Result<(), ProfileError> {
        if !self.checked {
            return Err(ProfileError::MissingCheck);
        }
        if self.artifact_required && rules.artifact.is_some() && !self.artifact_seen {
            return Err(ProfileError::MissingArtifact);
        }
        Ok(())
    }

    fn apply_body(
        &mut self,
        command: CommandClass,
        rules: &TrackRules,
    ) -> Result<(), ProfileError> {
        match command {
            CommandClass::SetInfo
            | CommandClass::DeclareSort(0)
            | CommandClass::DefineSort(0)
            | CommandClass::DeclareFun
            | CommandClass::DefineFun { named: false }
            | CommandClass::DeclareDatatype
            | CommandClass::DeclareDatatypes
            | CommandClass::Assert(NamedTerms::None) => {}
            CommandClass::Assert(NamedTerms::TopLevelAssertion) if rules.named_assertions => {}
            CommandClass::Assert(_) | CommandClass::DefineFun { named: true } => {
                return Err(ProfileError::NamedTerm);
            }
            CommandClass::CheckSat => {
                if self.checked && !rules.incremental {
                    return Err(ProfileError::RepeatedCheck);
                }
                self.checked = true;
            }
            CommandClass::Push(amount) | CommandClass::Pop(amount) => {
                if !rules.incremental {
                    return Err(ProfileError::ForbiddenCommand);
                }
                if amount != 1 {
                    return Err(ProfileError::ScopeNumeral);
                }
                self.depth = if matches!(command, CommandClass::Push(_)) {
                    self.depth
                        .checked_add(1)
                        .ok_or(ProfileError::ScopeOverflow)?
                } else {
                    self.depth
                        .checked_sub(1)
                        .ok_or(ProfileError::ScopeUnderflow)?
                };
            }
            CommandClass::GetModel => self.apply_artifact(Artifact::Model, rules)?,
            CommandClass::GetUnsatCore => self.apply_artifact(Artifact::UnsatCore, rules)?,
            CommandClass::Exit => {
                self.require_complete(rules)?;
                self.phase = Phase::Exited;
            }
            _ => return Err(ProfileError::ForbiddenCommand),
        }
        Ok(())
    }

    fn apply_artifact(
        &mut self,
        artifact: Artifact,
        rules: &TrackRules,
    ) -> Result<(), ProfileError> {
        if rules.artifact != Some(artifact) {
            return Err(ProfileError::ForbiddenCommand);
        }
        if !self.checked || self.artifact_seen {
            return Err(ProfileError::ArtifactOrder);
        }
        self.artifact_seen = true;
        Ok(())
    }
}

fn symbol(node: Node<'_>) -> Option<&str> {
    match node.kind() {
        NodeKind::Atom(token)
            if matches!(
                token.kind(),
                TokenKind::Reserved | TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Some(token.text())
        }
        _ => None,
    }
}

fn numeral(node: Node<'_>) -> Option<usize> {
    match node.kind() {
        NodeKind::Atom(token) if token.kind() == TokenKind::Numeral => token.text().parse().ok(),
        _ => None,
    }
}

fn contains_named(root: Node<'_>) -> bool {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        match node.kind() {
            NodeKind::Atom(token)
                if token.kind() == TokenKind::Keyword && token.text() == ":named" =>
            {
                return true;
            }
            NodeKind::List(items) => pending.extend(items.iter()),
            _ => {}
        }
    }
    false
}

pub(crate) fn classify(root: Node<'_>) -> CommandClass {
    use CommandClass::*;
    let NodeKind::List(items) = root.kind() else {
        return Other;
    };
    let Some(head) = items.first().and_then(symbol) else {
        return Other;
    };
    match head {
        "set-option" if items.len() == 3 => {
            let NodeKind::Atom(key) = items.get(1).kind() else {
                return Other;
            };
            if key.kind() != TokenKind::Keyword {
                return Other;
            }
            let option = match key.text() {
                ":print-success" => ProfileOption::PrintSuccess,
                ":produce-models" => ProfileOption::ProduceModels,
                ":produce-unsat-cores" => ProfileOption::ProduceUnsatCores,
                _ => ProfileOption::Other,
            };
            match symbol(items.get(2)) {
                Some("true") => SetOption(option, true),
                Some("false") => SetOption(option, false),
                _ => Other,
            }
        }
        "set-logic" => SetLogic,
        "set-info" => SetInfo,
        "declare-sort" if items.len() == 3 => {
            numeral(items.get(2)).map(DeclareSort).unwrap_or(Other)
        }
        "define-sort" if items.len() == 4 => match items.get(2).kind() {
            NodeKind::List(parameters) => DefineSort(parameters.len()),
            _ => Other,
        },
        "declare-fun" => DeclareFun,
        "define-fun" => DefineFun {
            named: contains_named(root),
        },
        "declare-datatype" => DeclareDatatype,
        "declare-datatypes" => DeclareDatatypes,
        "assert" if items.len() == 2 => {
            let term = items.get(1);
            if !contains_named(term) {
                Assert(NamedTerms::None)
            } else if let NodeKind::List(annotation) = term.kind() {
                if annotation.first().and_then(symbol) == Some("!")
                    && annotation.len() >= 2
                    && !contains_named(annotation.get(1))
                {
                    Assert(NamedTerms::TopLevelAssertion)
                } else {
                    Assert(NamedTerms::Nested)
                }
            } else {
                Assert(NamedTerms::Nested)
            }
        }
        "check-sat" => CheckSat,
        "push" if items.len() == 2 => numeral(items.get(1)).map(Push).unwrap_or(Other),
        "pop" if items.len() == 2 => numeral(items.get(1)).map(Pop).unwrap_or(Other),
        "get-model" => GetModel,
        "get-unsat-core" => GetUnsatCore,
        "exit" => Exit,
        "check-sat-assuming" => CheckSatAssuming,
        "reset" => Reset,
        "reset-assertions" => ResetAssertions,
        "get-value" => GetValue,
        "get-option" => GetOption,
        "get-info" => GetInfo,
        "get-assertions" => GetAssertions,
        "get-assignment" => GetAssignment,
        "get-proof" => GetProof,
        "declare-const" => DeclareConst,
        "define-const" => DefineConst,
        "define-fun-rec" => DefineFunRec,
        "define-funs-rec" => DefineFunsRec,
        "echo" => Echo,
        _ => Other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TRACKS: [CompetitionTrack; 5] = [
        CompetitionTrack::SingleQuery,
        CompetitionTrack::Incremental,
        CompetitionTrack::ModelValidation,
        CompetitionTrack::UnsatCore,
        CompetitionTrack::Parallel,
    ];
    const ALL: u8 = 0b11111;
    const INCREMENTAL: u8 = 0b00010;
    const MODEL: u8 = 0b00100;
    const CORE: u8 = 0b01000;

    fn prefix(track: CompetitionTrack) -> Vec<CommandClass> {
        use CommandClass::*;
        use ProfileOption::*;
        match track {
            CompetitionTrack::SingleQuery | CompetitionTrack::Parallel => {
                vec![SetOption(PrintSuccess, false), SetLogic]
            }
            CompetitionTrack::Incremental => vec![SetOption(PrintSuccess, true), SetLogic],
            CompetitionTrack::ModelValidation => vec![
                SetOption(PrintSuccess, false),
                SetOption(ProduceModels, true),
                SetLogic,
            ],
            CompetitionTrack::UnsatCore => vec![
                SetOption(PrintSuccess, false),
                SetOption(ProduceUnsatCores, true),
                SetLogic,
            ],
        }
    }

    fn apply(profile: &mut TrackCommandProfile, command: CommandClass) {
        let before = profile.clone();
        let pending = profile.preflight(command).unwrap();
        assert_eq!(*profile, before);
        profile.commit(pending).unwrap();
    }

    fn body(track: CompetitionTrack) -> TrackCommandProfile {
        let mut profile = TrackCommandProfile::new(track);
        for command in prefix(track) {
            apply(&mut profile, command);
        }
        profile
    }

    fn artifact(track: CompetitionTrack) -> Option<CommandClass> {
        match track {
            CompetitionTrack::ModelValidation => Some(CommandClass::GetModel),
            CompetitionTrack::UnsatCore => Some(CommandClass::GetUnsatCore),
            _ => None,
        }
    }

    fn rejected(profile: &TrackCommandProfile, command: CommandClass, error: ProfileError) {
        let before = profile.clone();
        assert_eq!(profile.preflight(command).err(), Some(error));
        assert_eq!(*profile, before);
    }

    #[test]
    fn competition_profile_command_matrix() {
        use CommandClass::*;
        use ProfileOption::*;
        let cases = [
            (SetOption(PrintSuccess, false), 0, 0),
            (SetOption(PrintSuccess, true), 0, 0),
            (SetOption(ProduceModels, false), 0, 0),
            (SetOption(ProduceModels, true), 0, 0),
            (SetOption(ProduceUnsatCores, false), 0, 0),
            (SetOption(ProduceUnsatCores, true), 0, 0),
            (SetOption(ProfileOption::Other, false), 0, 0),
            (SetOption(ProfileOption::Other, true), 0, 0),
            (SetLogic, 0, 0),
            (SetInfo, ALL, ALL),
            (DeclareSort(0), ALL, ALL),
            (DeclareSort(1), 0, 0),
            (DefineSort(0), ALL, ALL),
            (DefineSort(1), 0, 0),
            (DeclareFun, ALL, ALL),
            (DefineFun { named: false }, ALL, ALL),
            (DefineFun { named: true }, 0, 0),
            (DeclareDatatype, ALL, ALL),
            (DeclareDatatypes, ALL, ALL),
            (Assert(NamedTerms::None), ALL, ALL),
            (Assert(NamedTerms::TopLevelAssertion), CORE, CORE),
            (Assert(NamedTerms::Nested), 0, 0),
            (CheckSat, ALL, INCREMENTAL),
            (Push(1), INCREMENTAL, INCREMENTAL),
            (Push(0), 0, 0),
            (Push(2), 0, 0),
            (Pop(1), INCREMENTAL, INCREMENTAL),
            (Pop(0), 0, 0),
            (Pop(2), 0, 0),
            (GetModel, 0, MODEL),
            (GetUnsatCore, 0, CORE),
            (Exit, 0, ALL & !(MODEL | CORE)),
            (CheckSatAssuming, 0, 0),
            (Reset, 0, 0),
            (ResetAssertions, 0, 0),
            (GetValue, 0, 0),
            (GetOption, 0, 0),
            (GetInfo, 0, 0),
            (GetAssertions, 0, 0),
            (GetAssignment, 0, 0),
            (GetProof, 0, 0),
            (DeclareConst, 0, 0),
            (DefineConst, 0, 0),
            (DefineFunRec, 0, 0),
            (DefineFunsRec, 0, 0),
            (Echo, 0, 0),
            (CommandClass::Other, 0, 0),
        ];
        for (index, track) in TRACKS.into_iter().enumerate() {
            let initial = TrackCommandProfile::new(track);
            let mut ready = body(track);
            if track == CompetitionTrack::Incremental {
                apply(&mut ready, Push(1));
            }
            let mut checked = ready.clone();
            apply(&mut checked, CheckSat);
            let mut complete = checked.clone();
            if let Some(command) = artifact(track) {
                apply(&mut complete, command);
            }
            let mut exited = complete.clone();
            apply(&mut exited, Exit);
            for (command, before_check, after_check) in cases {
                for (profile, allowed) in [
                    (&initial, command == prefix(track)[0] || command == SetLogic),
                    (&ready, before_check & (1 << index) != 0),
                    (&checked, after_check & (1 << index) != 0),
                    (
                        &complete,
                        if matches!(command, GetModel | GetUnsatCore) {
                            false
                        } else if command == Exit {
                            true
                        } else {
                            after_check & (1 << index) != 0
                        },
                    ),
                    (&exited, false),
                ] {
                    let before = profile.clone();
                    let pending = profile.preflight(command);
                    assert_eq!(
                        pending.is_ok(),
                        allowed,
                        "{track:?} {command:?} {profile:?}"
                    );
                    assert_eq!(*profile, before);
                    if let Ok(pending) = pending {
                        let mut committed = before;
                        committed.commit(pending).unwrap();
                    }
                }
            }
        }
    }

    #[test]
    fn competition_profile_checks_options_and_order_when_present() {
        for track in TRACKS {
            let commands = prefix(track);
            let mut profile = TrackCommandProfile::new(track);
            for (index, &expected) in commands.iter().enumerate() {
                let error = match profile.phase {
                    Phase::PrintSuccess => ProfileError::RequiredPrintSuccess,
                    Phase::ArtifactOption => ProfileError::RequiredArtifactOption,
                    Phase::Logic => ProfileError::RequiredLogic,
                    _ => unreachable!(),
                };
                for option in [
                    ProfileOption::PrintSuccess,
                    ProfileOption::ProduceModels,
                    ProfileOption::ProduceUnsatCores,
                    ProfileOption::Other,
                ] {
                    for value in [false, true] {
                        let command = CommandClass::SetOption(option, value);
                        if command != expected {
                            rejected(&profile, command, error);
                        }
                    }
                }
                for command in [
                    CommandClass::SetInfo,
                    CommandClass::DeclareFun,
                    CommandClass::CheckSat,
                    CommandClass::Exit,
                ] {
                    rejected(&profile, command, error);
                }
                for &command in &commands[..index] {
                    rejected(&profile, command, error);
                }
                assert_eq!(profile.finish(), Err(error));
                apply(&mut profile, expected);
            }
            for command in commands {
                rejected(&profile, command, ProfileError::ForbiddenCommand);
            }
        }
    }

    #[test]
    fn competition_profile_check_artifact_and_exit_cardinality() {
        for track in TRACKS {
            let mut profile = body(track);
            assert_eq!(profile.finish(), Err(ProfileError::MissingCheck));
            rejected(&profile, CommandClass::Exit, ProfileError::MissingCheck);
            if let Some(command) = artifact(track) {
                rejected(&profile, command, ProfileError::ArtifactOrder);
            }
            apply(&mut profile, CommandClass::CheckSat);
            if track == CompetitionTrack::Incremental {
                for _ in 0..3 {
                    apply(&mut profile, CommandClass::CheckSat);
                }
                assert_eq!(profile.finish(), Err(ProfileError::MissingExit));
            } else {
                rejected(
                    &profile,
                    CommandClass::CheckSat,
                    ProfileError::RepeatedCheck,
                );
            }
            if let Some(command) = artifact(track) {
                assert_eq!(profile.finish(), Err(ProfileError::MissingArtifact));
                rejected(&profile, CommandClass::Exit, ProfileError::MissingArtifact);
                apply(&mut profile, command);
                rejected(&profile, command, ProfileError::ArtifactOrder);
            }
            if track != CompetitionTrack::Incremental {
                assert_eq!(profile.finish(), Ok(()));
            }
            apply(&mut profile, CommandClass::Exit);
            assert_eq!(profile.finish(), Ok(()));
            rejected(&profile, CommandClass::Exit, ProfileError::AfterExit);
            rejected(&profile, CommandClass::CheckSat, ProfileError::AfterExit);
        }
    }

    #[test]
    fn competition_profile_incremental_scopes_are_transactional() {
        let mut profile = body(CompetitionTrack::Incremental);
        rejected(&profile, CommandClass::Pop(1), ProfileError::ScopeUnderflow);
        for amount in [0, 2, usize::MAX] {
            rejected(
                &profile,
                CommandClass::Push(amount),
                ProfileError::ScopeNumeral,
            );
            rejected(
                &profile,
                CommandClass::Pop(amount),
                ProfileError::ScopeNumeral,
            );
        }
        apply(&mut profile, CommandClass::Push(1));
        apply(&mut profile, CommandClass::Push(1));
        assert_eq!(profile.depth, 2);
        apply(&mut profile, CommandClass::CheckSat);
        apply(&mut profile, CommandClass::Pop(1));
        assert_eq!(profile.depth, 1);
        apply(&mut profile, CommandClass::CheckSat);
        apply(&mut profile, CommandClass::Exit);
        assert_eq!(profile.finish(), Ok(()));

        let mut overflow = body(CompetitionTrack::Incremental);
        overflow.depth = usize::MAX;
        rejected(
            &overflow,
            CommandClass::Push(1),
            ProfileError::ScopeOverflow,
        );
        apply(&mut overflow, CommandClass::Pop(1));
        assert_eq!(overflow.depth, usize::MAX - 1);
    }

    #[test]
    fn competition_profile_preflight_can_be_discarded_after_execution_failure() {
        for track in TRACKS {
            let mut profile = TrackCommandProfile::new(track);
            let mut commands = prefix(track);
            commands.push(CommandClass::CheckSat);
            if let Some(command) = artifact(track) {
                commands.push(command);
            }
            commands.push(CommandClass::Exit);
            for command in commands {
                let before = profile.clone();
                let _discarded = profile.preflight(command).unwrap();
                assert_eq!(profile, before);
                apply(&mut profile, command);
            }
            assert_eq!(profile.finish(), Ok(()));
        }
        let mut profile = body(CompetitionTrack::Incremental);
        for command in [CommandClass::Push(1), CommandClass::Pop(1)] {
            let before = profile.clone();
            let _discarded = profile.preflight(command).unwrap();
            assert_eq!(profile, before);
            apply(&mut profile, command);
        }
        assert_eq!(profile.depth, 0);
    }

    #[test]
    fn competition_profile_rejects_stale_or_wrong_track_transition() {
        let mut profile = body(CompetitionTrack::SingleQuery);
        let pending = profile.preflight(CommandClass::CheckSat).unwrap();
        apply(&mut profile, CommandClass::CheckSat);
        let before = profile.clone();
        assert_eq!(profile.commit(pending), Err(ProfileError::StaleTransition));
        assert_eq!(profile, before);

        let donor = body(CompetitionTrack::Parallel);
        let pending = donor.preflight(CommandClass::CheckSat).unwrap();
        assert_eq!(profile.commit(pending), Err(ProfileError::StaleTransition));
        assert_eq!(profile, before);
    }

    #[test]
    fn competition_profile_retains_body_commands_after_check() {
        for track in TRACKS {
            let mut profile = body(track);
            apply(&mut profile, CommandClass::CheckSat);
            apply(&mut profile, CommandClass::SetInfo);
            if let Some(command) = artifact(track) {
                apply(&mut profile, command);
            }
            apply(&mut profile, CommandClass::DeclareFun);
            apply(&mut profile, CommandClass::Assert(NamedTerms::None));
            apply(&mut profile, CommandClass::Exit);
            assert_eq!(profile.finish(), Ok(()));
        }
    }
}
