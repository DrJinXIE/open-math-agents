# The sharp direct-sum constant for complex three-tensors

**XIE JIN** ([@DrJinXIE](https://github.com/DrJinXIE)) · 14 December 2026 · Lean 4.34.1

This is a proposed disproof of the order-three statement [mo-444412](https://lefttosolve.com/p/mo-444412) on Left to Solve. The local Lean checks below passed. Verification by the platform is pending a suitable way to check a multi-module project.

For every real ε > 0 there are two finite complex three-tensors X and Y with

    R(X ⊕ Y) < (1/2 + ε) (R(X) + R(Y)).

Here R is ordinary exact tensor rank, and the direct sum is taken in all three factors. Projection onto either summand gives the lower bound with constant 1/2. The strict inequality above rules out every uniform improvement. The dimensions may depend on ε.

## Check the statement first

- [Target.lean](Target.lean) proves `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444412.main)` by applying `Geo.explicit_negative`. The [comparison log](logs/Target-check.log) shows the expanded type, the axiom reports and the local kernel replay.
- [AllLinked.lean](src/AllLinked.lean) instantiates the geometric input. The theorem `Geo.arbitrarily_close` takes only ε and its positivity. Neither the matrix multiplication exponent estimate nor the existence of a planar spectral functional remains a hypothesis.
- [MatrixLinked.lean](src/MatrixLinked.lean) contains the construction and the main rank estimates. The declaration named `OMA.solution` there proves only the intermediate H1 of an earlier reduction. The answer to the original problem is the negative theorem in [Target.lean](Target.lean).

The [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/44a8e963848a30969d5242d01a9072ac9aa3e352/statements/mo-444412.lean) is reproduced unmodified in [audit/upstream.txt](audit/upstream.txt). The standalone proof turns the target into a proposition called `weakStatement` and has no need for the upstream placeholder. [verify_target.py](verify_target.py) additionally checks the definitions and proposition against the snapshot, replaces the local definitions with an import of the original statement, and recompiles the two entry modules and `Target`. The snapshot contains the original unsolved theorem with its placeholder. Only its type is used. Neither `OMA.disproof` nor `Geo.arbitrarily_close` depends on `sorryAx`. Lean reports exactly `propext`, `Classical.choice` and `Quot.sound` for both.

## Proof outline

Pair a rectangular tensor with a block tensor whose blocks share their third factor. Aggregating their rank-one terms makes the mixed terms inexpensive. Counting parameters gives the first individual rank bound. For the second, differentiating a short decomposition would force a decomposition of an inclusion tensor into two pieces with small matrix ranks on different cuts. Replace a shared index by a matrix multiplication tensor. One planar placement of the resulting four edges rules out both bounds holding at once.

| Step | Declarations |
| --- | --- |
| Rectangular tensor and aggregation | `Rectangle.rectangle`, `Aggregate.aggregate` |
| Derivations and finite group action | `Geo.differential`, `Geo.twirl`, `Geo.saturate` |
| Matrix multiplication and graph | `Geo.matrix_bound`, `Geo.matrix_seed`, `Geo.graph_lift` |
| Planar functionals and the two cuts | `Geo.plane_exists`, `Geo.ports_of_plane`, `Geo.graph_cost` |
| Block bound and conclusion | `Geo.linked_array`, `Geo.explicit_negative`, `Geo.arbitrarily_close` |

## Reproduce the checks

Use a Linux filesystem with elan, Git, Python 3.10 or newer and enough disk space and memory for a large Mathlib build. From the root of this branch run

```sh
sha256sum -c SHA256SUMS
python3 verify.py --list
lake update
lake exe cache get
lake env python3 verify.py --jobs 2 --replay
lake env python3 verify_target.py
```

The first two commands check file integrity and the dependency graph. The last two compile the proof and compare it with the original target. Reduce the job count to one on memory-constrained machines. The toolchain is Lean 4.34.1 with [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) pinned. The verifier fetches [Lemmata](https://github.com/ZIB-IOL/lemmata/tree/a2dd430f283febd755a6ee6932d0b0fdabfb330c/lean) at a fixed revision, applies the supplied patch and verifies the source hashes. To use a local copy of those patched sources, pass `--lemmata /path/to/lemmata/lean` to the build command.

The [manifest](modules.json) lists 1,816 compilation units for the standalone proof. Some upstream modules were grouped to reduce loading time. The [audit directory](audit/) records grouping, original hashes and edits to imports, identifiers and proofs. The verifier reconstructs the checked input bytes from the sources, removing only a fixed distribution notice where one has been added, and verifies each hash before compilation.

The original build ran incrementally. Local [kernel replays](logs/replay.log) used compiled imports. The [target comparison](logs/Target-check.log) recompiled the entries against those dependencies and replayed the new modules. There has been no second clean rebuild of the entire dependency closure. This project requires additional imports beyond the standard single-file submission rules.

## Sources and credit

- [Nick Chen's question](https://mathoverflow.net/questions/444412) and [Yaroslav Shitov's answer](https://mathoverflow.net/a/518543) in order four. [MBMMurad](https://github.com/lefttosolve2/open-math-agents/pull/118832) formalized the order-three question for Left to Solve.
- The cut estimate adapts [Xuyang Peng, Lemma A.1](https://hexagonmath.org/pdf/2611.01470v1#page=5). The planar input is the ordinary spectral functional from [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L35-L53) and [Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L249).
- The code uses the [matrix exponent bound](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/MatrixExponent/UpperBound.lean) and [planar existence theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean) of OpenAI/math at the linked revision.
- OpenAI Codex (GPT-6) contributed substantially to the mathematical argument, the Lean formalization, verification and documentation.

Original contributions are provided under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) and [licenses](licenses/) for third-party attribution and terms.
