//! Greedy list colouring shared by finite-domain candidate searches.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::check_control::{CheckControl, StopReason};

/// Each vertex and its chosen colour, or no candidate when a list is exhausted.
pub(crate) fn colour(
    neighbours: &[Vec<usize>],
    allowed: &[Option<Vec<bool>>],
    constructors: usize,
    control: &CheckControl,
) -> Result<Option<Vec<(usize, usize)>>, StopReason> {
    let count = neighbours.len();
    let allows = |vertex: usize, colour: usize| {
        allowed[vertex]
            .as_ref()
            .is_none_or(|allowed| allowed[colour])
    };
    let mut seen = vec![vec![false; constructors]; count];
    let mut open: Vec<_> = (0..count)
        .map(|vertex| {
            (0..constructors)
                .filter(|&colour| allows(vertex, colour))
                .count()
        })
        .collect();
    let mut colours = vec![None; count];
    // The vertex with the fewest colours left goes first, the one with most neighbours among
    // equals: on vertices with no list that is the most saturated, as in DSATUR.
    let mut queue: BinaryHeap<_> = (0..count)
        .map(|vertex| {
            (
                Reverse(open[vertex]),
                neighbours[vertex].len(),
                Reverse(vertex),
            )
        })
        .collect();
    let mut order = Vec::with_capacity(count);
    while let Some((Reverse(left), _, Reverse(vertex))) = queue.pop() {
        if colours[vertex].is_some() || left != open[vertex] {
            continue;
        }
        if order.len() % 1024 == 0 {
            control.poll()?;
        }
        let Some(colour) =
            (0..constructors).find(|&colour| !seen[vertex][colour] && allows(vertex, colour))
        else {
            return Ok(None);
        };
        colours[vertex] = Some(colour);
        order.push((vertex, colour));
        for &neighbour in &neighbours[vertex] {
            if colours[neighbour].is_none() && !seen[neighbour][colour] {
                seen[neighbour][colour] = true;
                if allows(neighbour, colour) {
                    open[neighbour] -= 1;
                    queue.push((
                        Reverse(open[neighbour]),
                        neighbours[neighbour].len(),
                        Reverse(neighbour),
                    ));
                }
            }
        }
    }
    Ok(Some(order))
}
