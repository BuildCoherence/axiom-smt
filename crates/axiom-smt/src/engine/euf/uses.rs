//! Use lists of all classes in one arena. A list is a slice of the arena that moves to its end
//! when it outgrows its capacity; shrinking keeps the capacity, so backtracking never moves one.

const MIN_CAPACITY: u32 = 4;

#[derive(Clone, Copy, Default)]
struct Span {
    start: u32,
    len: u32,
    capacity: u32,
}

#[derive(Default)]
pub(super) struct UseLists {
    spans: Vec<Span>,
    arena: Vec<u32>,
}

impl UseLists {
    /// Adds an empty list, numbered after the existing ones.
    pub(super) fn add_list(&mut self) {
        self.spans.push(Span::default());
    }

    #[inline]
    pub(super) fn len(&self, list: u32) -> usize {
        self.spans[list as usize].len as usize
    }

    #[inline]
    pub(super) fn get(&self, list: u32) -> &[u32] {
        let span = self.spans[list as usize];
        &self.arena[span.start as usize..(span.start + span.len) as usize]
    }

    pub(super) fn push(&mut self, list: u32, value: u32) {
        let span = &mut self.spans[list as usize];
        if span.len == span.capacity {
            let start = self.arena.len();
            let capacity = (span.capacity * 2).max(MIN_CAPACITY);
            assert!(
                start + capacity as usize <= u32::MAX as usize,
                "use-list arena exhausted"
            );
            self.arena
                .extend_from_within(span.start as usize..(span.start + span.len) as usize);
            self.arena.resize(start + capacity as usize, 0);
            span.start = start as u32;
            span.capacity = capacity;
        }
        self.arena[(span.start + span.len) as usize] = value;
        span.len += 1;
    }

    pub(super) fn pop(&mut self, list: u32) -> Option<u32> {
        let span = &mut self.spans[list as usize];
        if span.len == 0 {
            return None;
        }
        span.len -= 1;
        Some(self.arena[(span.start + span.len) as usize])
    }

    /// Shortens the list to `len` entries; longer lengths leave it unchanged.
    pub(super) fn truncate(&mut self, list: u32, len: usize) {
        let span = &mut self.spans[list as usize];
        span.len = span.len.min(len as u32);
    }
}
