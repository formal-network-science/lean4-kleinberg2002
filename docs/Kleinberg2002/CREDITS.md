# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who chose the paper and asked for its formalization.
- Formalization: Claude Code 2.1.358, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and its sub-agents, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill.
- Review: no person has reviewed the proofs. Sub-agents independent of the writer (Claude Opus 5.6)
  checked the statements against the published pages, compared the proofs with the paper's arguments,
  and checked the report's findings and its account of the literature.

## First formalization (2026-12-26)

How it was made:

- The main session read the published pages (there is no TeX source), wrote the inventory of the paper's
  claims, the statements and the Challenge. It found the claims that fail in some case (E1, E3 and E6 of
  the [report](REPORT.md)).
- An independent sub-agent checked every statement against the published pages. The statements that it
  found missing were added.
- The main session wrote the proofs, the Solution and the audit, and ran the route check and Comparator.
- An independent sub-agent compared the proofs with the paper's arguments. It found that the proof of
  Theorem 4.1 lacked one of the two claims of the paper's sketch, which was then proved.
- The main session found the exact number of points from which Theorem 4.1 holds, and rewrote its proof
  for that bound.
- The main session searched the literature and wrote the documents. An independent sub-agent checked the
  report's findings and the proof of Theorem 4.1. It found that the proof divided `X` into halves of
  different sizes, without need, when `X` had an odd number of points. The main session rewrote it with
  halves of equal size, as in the paper, and the sub-agent checked the new proof and the corrected documents.
- Another independent sub-agent checked the account of the literature. The works that it found missing were
  added after their statements were checked in their texts.

Figures, from the start, 2026-12-26 06:59 (UTC−08:00), to the commit that completes the first version of
[`REPORT.md`](REPORT.md), 2026-12-26 08:00 (UTC−08:00), from the session transcript:

| | |
| --- | --- |
| Elapsed | 1.0 h |
| Sub-agents | 4, at most 2 at once, one of them resumed once |
| Sub-agents' work | 0.5 h; 152 tool calls; tokens: 0.17M output, 1.10M input, 8M cache reads |
| Main session | 208 tool calls; tokens: 0.39M output, 1.26M input, 29M cache reads |
| Cost | not tracked |
