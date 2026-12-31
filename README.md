# CL-proofs

Lean 4 formalization of the results of the paper *Beyond Homogeneity: A Classification of
Conservation Laws in Neural Networks* (Alexandru Crăciun, Debarghya Ghoshdastidar,
Harish Guruprasad Ramaswamy).

| Lean library | Statements to check |
|---|---|
| [`lean/ConservationLaws/`](lean/ConservationLaws/) | [`lean/ComparatorChallenges/`](lean/ComparatorChallenges/README.md) |

## Status

The paper has been checked by me (Alexandru Crăciun). The Lean formalization was written by an AI agent (Claude,
run in Claude Code) working from the LaTeX source of the paper. The Lean library builds with
Lean 4 and Mathlib, without `sorry` and without axioms beyond the three standard ones
(`propext`, `Classical.choice`, `Quot.sound`).

Lean guarantees that a formal statement is proved, not that it says what the paper says. For this
reason the main statements are collected, with the definitions they use and nothing else, in
[`lean/ComparatorChallenges/`](lean/ComparatorChallenges/README.md). I have compared these challenge
modules with the formalization, and to the best of my knowledge it is correct. This check does not
cover the statements of the library that have no challenge module.

For every theorem and proposition of the main text there is one theorem with the paper's
statement in `lean/ConservationLaws/MainText/`, and for the statements of the appendices in
`lean/ConservationLaws/Appendix/`. The table from paper labels to Lean declarations is in
[`lean/README.md`](lean/README.md).

## Layout

- [`lean/`](lean/README.md): the Lake package, with build instructions, the table from paper
  labels to Lean declarations, and the differences between the formal statements and the
  wording of the paper.
- [`lean/ComparatorChallenges/`](lean/ComparatorChallenges/README.md): the main statements in
  isolation, for an independent check with the Lean comparator.
- [`lean/formalization.yaml`](lean/formalization.yaml): machine-readable catalogue of the
  formalized results.
- [`tools/`](tools/): the scripts that produce the challenge modules.

## Build

```sh
cd lean
lake exe cache get
lake build
```

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
