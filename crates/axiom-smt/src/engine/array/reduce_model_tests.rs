use std::collections::BTreeSet;

use crate::term::Term;

use super::reduce_tests::{decide, run};
use super::test_support::{constant, Fixture};

const INDEX_VALUES: usize = 3;
const ELEMENT_VALUES: usize = 8;

#[derive(Clone, Debug)]
enum Array {
    Constant(usize),
    Store(Box<Array>, usize, Box<Element>),
}

#[derive(Clone, Debug)]
enum Element {
    Constant(usize),
    Read(Box<Array>, usize),
}

#[derive(Clone, Debug)]
enum Atom {
    IndexEqual(usize, usize),
    IndexDistinct(usize, usize),
    ElementEqual(Element, Element),
    ElementDistinct(Element, Element),
    ArrayEqual(Array, Array),
    ArrayDistinct(Array, Array),
}

struct Model {
    indices: [usize; 2],
    elements: [u8; 2],
    arrays: [[u8; INDEX_VALUES]; 2],
}

impl Model {
    fn array(&self, term: &Array) -> [u8; INDEX_VALUES] {
        match term {
            Array::Constant(position) => self.arrays[*position],
            Array::Store(base, index, value) => {
                let mut array = self.array(base);
                array[self.indices[*index]] = self.element(value);
                array
            }
        }
    }

    fn element(&self, term: &Element) -> u8 {
        match term {
            Element::Constant(position) => self.elements[*position],
            Element::Read(array, index) => self.array(array)[self.indices[*index]],
        }
    }

    fn atom(&self, atom: &Atom) -> bool {
        match atom {
            Atom::IndexEqual(a, b) => self.indices[*a] == self.indices[*b],
            Atom::IndexDistinct(a, b) => self.indices[*a] != self.indices[*b],
            Atom::ElementEqual(a, b) => self.element(a) == self.element(b),
            Atom::ElementDistinct(a, b) => self.element(a) != self.element(b),
            Atom::ArrayEqual(a, b) => self.array(a) == self.array(b),
            Atom::ArrayDistinct(a, b) => self.array(a) != self.array(b),
        }
    }
}

fn store(base: Array, index: usize, value: Element) -> Array {
    Array::Store(Box::new(base), index, Box::new(value))
}

fn read(array: Array, index: usize) -> Element {
    Element::Read(Box::new(array), index)
}

fn atoms() -> Vec<Atom> {
    let a = Array::Constant(0);
    let b = Array::Constant(1);
    let e = Element::Constant(0);
    let f = Element::Constant(1);
    let ai = store(a.clone(), 0, e.clone());
    let aij = store(ai.clone(), 1, f.clone());
    let aj = store(a.clone(), 1, f.clone());
    let aji = store(aj, 0, e.clone());
    vec![
        Atom::IndexEqual(0, 1),
        Atom::IndexDistinct(0, 1),
        Atom::ElementEqual(e.clone(), f.clone()),
        Atom::ElementDistinct(e.clone(), f.clone()),
        Atom::ArrayEqual(a.clone(), b.clone()),
        Atom::ArrayDistinct(a.clone(), b.clone()),
        Atom::ElementEqual(read(a.clone(), 0), e.clone()),
        Atom::ElementEqual(read(b.clone(), 1), f.clone()),
        Atom::ElementEqual(read(a.clone(), 0), read(b.clone(), 1)),
        Atom::ElementEqual(read(ai.clone(), 0), f),
        Atom::ElementEqual(read(ai.clone(), 1), read(a.clone(), 1)),
        Atom::ArrayEqual(ai.clone(), a.clone()),
        Atom::ArrayEqual(ai, b.clone()),
        Atom::ArrayEqual(aij, aji),
        Atom::ArrayEqual(store(a.clone(), 0, read(b.clone(), 1)), b.clone()),
        Atom::ElementDistinct(read(a, 1), read(b, 0)),
    ]
}

fn build_array(f: &mut Fixture, term: &Array, e: &[Term; 2]) -> Term {
    match term {
        Array::Constant(position) => [f.a, f.b][*position],
        Array::Store(base, index, value) => {
            let base = build_array(f, base, e);
            let value = build_element(f, value, e);
            f.context
                .apply(f.roles.store, &[base, [f.i, f.j][*index], value])
                .unwrap()
        }
    }
}

fn build_element(f: &mut Fixture, term: &Element, e: &[Term; 2]) -> Term {
    match term {
        Element::Constant(position) => e[*position],
        Element::Read(array, index) => {
            let array = build_array(f, array, e);
            f.select(array, [f.i, f.j][*index])
        }
    }
}

fn build_atom(f: &mut Fixture, atom: &Atom, e: &[Term; 2]) -> Term {
    let (left, right, distinct) = match atom {
        Atom::IndexEqual(a, b) => ([f.i, f.j][*a], [f.i, f.j][*b], false),
        Atom::IndexDistinct(a, b) => ([f.i, f.j][*a], [f.i, f.j][*b], true),
        Atom::ElementEqual(a, b) => (build_element(f, a, e), build_element(f, b, e), false),
        Atom::ElementDistinct(a, b) => (build_element(f, a, e), build_element(f, b, e), true),
        Atom::ArrayEqual(a, b) => (build_array(f, a, e), build_array(f, b, e), false),
        Atom::ArrayDistinct(a, b) => (build_array(f, a, e), build_array(f, b, e), true),
    };
    if distinct {
        f.context.distinct(&[left, right]).unwrap()
    } else {
        f.context.equal(left, right).unwrap()
    }
}

// Restricted-growth assignments enumerate every element equality pattern, modulo value renaming.
fn next_assignment(values: &mut [u8; ELEMENT_VALUES]) -> bool {
    for position in (1..values.len()).rev() {
        let maximum = values[..position].iter().copied().max().unwrap() + 1;
        if values[position] < maximum {
            values[position] += 1;
            values[position + 1..].fill(0);
            return true;
        }
    }
    false
}

fn enumerate_models(atoms: &[Atom]) -> (Vec<u32>, usize) {
    let mut truth_sets = BTreeSet::new();
    let mut count = 0;
    for second_index in 0..2 {
        let mut values = [0; ELEMENT_VALUES];
        loop {
            let model = Model {
                indices: [0, second_index],
                elements: [values[0], values[1]],
                arrays: [
                    [values[2], values[3], values[4]],
                    [values[5], values[6], values[7]],
                ],
            };
            let mut truth = 0u32;
            for (position, atom) in atoms.iter().enumerate() {
                if model.atom(atom) {
                    truth |= 1 << position;
                }
            }
            truth_sets.insert(truth);
            count += 1;
            if !next_assignment(&mut values) {
                break;
            }
        }
    }
    (truth_sets.into_iter().collect(), count)
}

fn formula(
    f: &mut Fixture,
    atoms: &[Atom],
    literals: &[Term],
    truth_sets: &[u32],
    positions: &[usize],
) -> bool {
    let mut positive = 0u32;
    let mut negative = 0u32;
    for &position in positions {
        if position % 2 == 0 {
            positive |= 1 << (position / 2);
        } else {
            negative |= 1 << (position / 2);
        }
    }
    let expected = truth_sets
        .iter()
        .any(|truth| truth & positive == positive && truth & negative == 0);
    let roots = positions.iter().map(|&p| literals[p]).collect::<Vec<_>>();
    let (_, result) = run(&mut f.context, &roots, &[], &[f.roles]);
    let all = roots
        .iter()
        .copied()
        .chain(result.lemmas.iter().map(|l| l.term))
        .collect::<Vec<_>>();
    let actual = decide(&f.context, &all);
    assert_eq!(
        actual,
        expected,
        "finite array disagreement: {:?}",
        positions
            .iter()
            .map(|p| (p % 2 == 0, &atoms[p / 2]))
            .collect::<Vec<_>>()
    );
    let shape = f.check(&roots);
    let pruned = super::reduce::reduce_with(
        &mut f.context,
        &shape,
        &mut super::reduce::WitnessCache::default(),
        &super::ArrayBudget::default(),
        &crate::check_control::CheckControl::new(&crate::query::CheckLimits::default()),
    )
    .unwrap();
    let mut pruned_roots = roots;
    pruned_roots.extend(pruned.lemmas.iter().map(|lemma| lemma.term));
    assert_eq!(
        decide(&f.context, &pruned_roots),
        expected,
        "pruned: {positions:?}"
    );
    expected
}

#[test]
fn small_array_models_agree_on_every_conjunction_of_up_to_three_literals() {
    let atoms = atoms();
    assert_eq!(atoms.len(), 16);
    let (truth_sets, models) = enumerate_models(&atoms);
    assert_eq!(models, 8_280);
    let mut f = Fixture::new();
    let other = constant(&mut f.context, "f", f.roles.element);
    let elements = [f.e, other];
    let mut literals = Vec::new();
    for atom in &atoms {
        let term = build_atom(&mut f, atom, &elements);
        literals.push(term);
        literals.push(f.context.not(term).unwrap());
    }
    let mut sat = 0;
    let mut unsat = 0;
    let mut check = |positions: &[usize]| {
        if formula(&mut f, &atoms, &literals, &truth_sets, positions) {
            sat += 1;
        } else {
            unsat += 1;
        }
    };
    check(&[]);
    for first in 0..literals.len() {
        check(&[first]);
        for second in first + 1..literals.len() {
            check(&[first, second]);
            for third in second + 1..literals.len() {
                check(&[first, second, third]);
            }
        }
    }
    assert_eq!(sat + unsat, 5_489);
    assert!(sat > 0 && unsat > 0);
    println!("self-check: problems={} sat={sat} unsat={unsat} disagreements=0 models={models} index_values={INDEX_VALUES} element_values={ELEMENT_VALUES} truth_sets={}",
        sat + unsat, truth_sets.len());
}

#[test]
fn finite_model_evaluation_reads_the_last_write_and_the_unchanged_cells() {
    let model = Model {
        indices: [0, 1],
        elements: [6, 7],
        arrays: [[0, 1, 2], [3, 4, 5]],
    };
    let array = store(
        store(Array::Constant(0), 0, Element::Constant(0)),
        0,
        Element::Constant(1),
    );
    assert_eq!(model.array(&array), [7, 1, 2]);
    assert_eq!(model.element(&read(array.clone(), 0)), 7);
    assert_eq!(model.element(&read(array, 1)), 1);
    assert!(!model.atom(&Atom::ArrayEqual(Array::Constant(0), Array::Constant(1))));
}

// Stores change only the two named indices. One additional position distinguishes the two bases;
// two constants and six base-array cells use at most eight element values.
#[test]
fn unnamed_index_can_distinguish_arrays_with_all_named_reads_equal() {
    let model = Model {
        indices: [0, 1],
        elements: [0, 0],
        arrays: [[0, 0, 0], [0, 0, 1]],
    };
    assert!(model.atom(&Atom::ElementEqual(
        read(Array::Constant(0), 0),
        read(Array::Constant(1), 0)
    )));
    assert!(model.atom(&Atom::ElementEqual(
        read(Array::Constant(0), 1),
        read(Array::Constant(1), 1)
    )));
    assert!(model.atom(&Atom::ArrayDistinct(Array::Constant(0), Array::Constant(1))));
}
