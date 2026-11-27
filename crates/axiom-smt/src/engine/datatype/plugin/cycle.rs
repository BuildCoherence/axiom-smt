//! The acyclicity rule's search for a cycle of constructor field edges among the classes that
//! hold a constructor.

use super::*;

impl DatatypePlugin {
    pub(super) fn cycle(
        &self,
        constructors: &FxHashMap<NodeId, usize>,
        cx: &PluginCtx<'_, '_>,
    ) -> Result<Option<CycleEdges>, crate::check_control::StopReason> {
        struct Frame {
            root: NodeId,
            next: usize,
            incoming: Option<(usize, usize, usize)>,
        }
        let mut ordered: Vec<_> = constructors.keys().copied().collect();
        ordered.sort_unstable();
        let mut colors = FxHashMap::<NodeId, u8>::default();
        let mut work = 0usize;
        for start in ordered {
            if colors.get(&start).copied().unwrap_or_default() != 0 {
                continue;
            }
            colors.insert(start, 1);
            let mut stack = vec![Frame {
                root: start,
                next: 0,
                incoming: None,
            }];
            while !stack.is_empty() {
                if work.is_multiple_of(1024) {
                    cx.check_control().poll()?;
                }
                work = work.wrapping_add(1);
                let last = stack.len() - 1;
                let source = constructors[&stack[last].root];
                let constructor = &self.input.constructors[source];
                if stack[last].next == constructor.arguments.len() {
                    colors.insert(stack[last].root, 2);
                    stack.pop();
                    continue;
                }
                let field = stack[last].next;
                stack[last].next += 1;
                let signature = &self.input.signature.sorts[constructor.sort_index].constructors
                    [constructor.constructor_index];
                if !self
                    .input
                    .signature
                    .sorts
                    .iter()
                    .any(|sort| sort.sort == signature.fields[field])
                {
                    continue;
                }
                let target_root = self.root(constructor.arguments[field], cx);
                let Some(&target) = constructors.get(&target_root) else {
                    continue;
                };
                let edge = (source, field, target);
                match colors.get(&target_root).copied().unwrap_or_default() {
                    0 => {
                        colors.insert(target_root, 1);
                        stack.push(Frame {
                            root: target_root,
                            next: 0,
                            incoming: Some(edge),
                        });
                    }
                    1 => {
                        let at = stack
                            .iter()
                            .position(|frame| frame.root == target_root)
                            .unwrap();
                        let mut edges: Vec<_> = stack[at + 1..]
                            .iter()
                            .map(|frame| frame.incoming.unwrap())
                            .collect();
                        edges.push(edge);
                        return Ok(Some(edges));
                    }
                    _ => {}
                }
            }
        }
        Ok(None)
    }
}
