use super::*;

pub(super) fn resolve(
    arguments: impl Clone + ExactSizeIterator<Item = TermRef>,
    resolve: impl Fn(TermRef) -> Result<usize, CertificateError>,
) -> Result<Vec<usize>, CertificateError> {
    #[cfg(test)]
    let expected = arguments
        .clone()
        .map(&resolve)
        .collect::<Result<Vec<_>, _>>();
    let result = resolve_current(arguments, resolve);
    #[cfg(test)]
    assert_eq!(result, expected);
    result
}

fn resolve_current(
    arguments: impl ExactSizeIterator<Item = TermRef>,
    resolve: impl Fn(TermRef) -> Result<usize, CertificateError>,
) -> Result<Vec<usize>, CertificateError> {
    let mut resolved = Vec::with_capacity(arguments.len());
    for argument in arguments {
        resolved.push(resolve(argument)?);
    }
    Ok(resolved)
}

#[cfg(test)]
#[path = "symmetry_operands_tests.rs"]
mod tests;
