# Existential-Positive Sparsification of Partially Reflexive Monadically Dependent Graph Classes

[![Palomar Mechanical Preflight](https://github.com/linh-math-proofs/pilipczuk79-ep-sparsification-conj13/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/linh-math-proofs/pilipczuk79-ep-sparsification-conj13/actions/workflows/palomar-preflight.yml)

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.25321055](https://doi.org/10.5281/zenodo.25321055)  
**Source Problem:** [arXiv:2601.15890](https://arxiv.org/abs/2601.15890)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

## Quick Idea (Overview)

[![Research Overview](OVERVIEW.png)](OVERVIEW.pdf)

**Download:** [Overview PDF](https://github.com/linh-math-proofs/pilipczuk79-ep-sparsification-conj13/raw/main/OVERVIEW.pdf) · [Research Note PDF](https://github.com/linh-math-proofs/pilipczuk79-ep-sparsification-conj13/raw/main/RESEARCH_NOTE.pdf) · [Preview PDFs on Zenodo](https://doi.org/10.5281/zenodo.25321055)

We resolve affirmatively the Existential Positive Sparsification Conjecture of Mählmann and Siebertz (arXiv:2601.15890, Conjecture 1.6) and establish a five-way characterization for all classes of finite partially reflexive undirected graphs: a class C is semi-ladder-free, irreflexive-clique-free, and monadically dependent if and only if no existential-positive (∃^+) formula has the monadic non-equality-property on C, if and only if C is an ∃^+-transduction of a nowhere dense class of irreflexive (simple), reflexive, or partially reflexive graphs. In the forward direction, a single fixed non-copying, symmetric, equality-free, negation-free ∃^+-interpretation recovers C identically from a nowhere dense class of simple graphs and from its reflexive closure. As corollaries, we strengthen Mählmann and Siebertz's preservation theorem (Theorem 1.8) to include irreflexive-clique-freeness, and show that every co-matching-free monadically stable class of simple graphs is structurally nowhere dense, reducing the general Sparsification Conjecture (Ossona de Mendez, STACS 2021; Pilipczuk, arXiv:2501.04166, Conjecture 3) to first-order transducibility from co-matching-free monadically stable classes. Both forward sparsification and the converse refutation of the monadic non-equality-property are purely finite and self-contained, relying solely on finite hypergraph Ramsey's theorem, an equality-free 2-level positive CNF poset at a single realizability threshold, and a fixed 4-sort height-colored host graph.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.36.0` (`leanprover/lean4:v4.36.0`) and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Size.** 12 Lean modules (10,831 lines total), including the 265-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (265 lines, SHA-256 `886b552e77d21322…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `MS2601Conj16.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `MS2601Conj16.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `MS2601Conj16.PRGraph` | Partially reflexive undirected graph G = (V(G), E_G) |
| `MS2601Conj16.GraphClass` | Class C of finite partially reflexive undirected graphs |
| `MS2601Conj16.IsReflexiveClass` | Class of finite reflexive undirected graphs |
| `MS2601Conj16.SemiLadderFree` | Semi-ladder-free (half-graph-free and co-matching-free) |
| `MS2601Conj16.MonadicallyDependent` | Monadically dependent (does not FO-transduce all finite simple graphs) |
| `MS2601Conj16.NowhereDense` | Nowhere dense graph class (excludes K_t as depth-r shallow minor) |
| `MS2601Conj16.EPTransduces` | Existential-positive (∃^+) transduction |
| `MS2601Conj16.bipartite_ramsey` | Lemma 2.1 (Multi-Dimensional Bipartite Ramsey) |
| `MS2601Conj16.gravier_dichotomy` | Lemma 2.2 (Quantitative Bipartite Fiber Dichotomy) |
| `MS2601Conj16.Params.thetaSet` | Equality-free 2-level positive CNF definable set θ(G; z) |
| `MS2601Conj16.Params.RealK` | k-realizability predicate Real_k(X) |
| `MS2601Conj16.Params.SFamily` | k-realizable θ-definable family S^(k)(G) |
| `MS2601Conj16.Params.family_lemma` | Lemma 3.4 (Single-Threshold Family Lemma) |
| `MS2601Conj16.no_coding` | Lemma 4.1 (Elementary Finite No-Coding) |
| `MS2601Conj16.hostSimp` | 4-sort simple host graph H_simp(G) (Definition 4.2) |
| `MS2601Conj16.hostSimp_biclique_free` | Uniform K_{R,R}-freeness of H_simp(G) (Theorem 4.3, Step 1) |
| `MS2601Conj16.exists_nowhereDense_hostClassRefl` | Theorem 4.3 (Direct nowhere-denseness of the 4-sort host class) |
| `MS2601Conj16.hostClassRefl_epTransduces` | Theorem 1.1 (1) => (4) (4-sort height-colored Hasse ∃^+-sparsifier) |
| `MS2601Conj16.main_target` | Corollary 1.2 (1) => (2) (Mählmann-Siebertz Conjecture 1.6) |

**Scope:** Proves MS2601Conj16.answer = true and MS2601Conj16.main_target (Conjecture 1.6 of Mählmann and Siebertz, arXiv:2601.15890v1; Corollary 1.2 (1) => (2)): every semi-ladder-free, monadically dependent class of finite reflexive undirected graphs is an ∃^+-transduction of a nowhere dense class of finite reflexive undirected graphs. Internally establishes the general partially reflexive forward direction Theorem 1.1 (1) => (4) for arbitrary forbidden parameters (t_0, c_0) >= (1, 1) via exists_nowhereDense_hostClassRefl and hostClassRefl_epTransduces, together with finite hypergraph Ramsey, Lemma 2.1, Lemma 2.2, Section 3 (Lemmas 3.1, 3.2, and 3.4, and Corollaries 3.3 and 3.5), Lemma 4.1 (No-Coding), Definition 4.2, and Theorem 4.3. Independently verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** Lean verifies MS2601Conj16.answer = true and MS2601Conj16.main_target (Conjecture 1.6 of Mählmann and Siebertz) together with the general partially reflexive forward sparsification Theorem 1.1 (1) => (4) (exists_nowhereDense_hostClassRefl and hostClassRefl_epTransduces) using only standard Lean axioms (propext, Quot.sound, Classical.choice). The simultaneous irreflexive-host instantiation Theorem 1.1 (1) => (3), the elementary MNEP refutation (Theorem 5.1), the converse implications (5) => (1) and (2) => (1), and Corollary 1.3 are established in prose in the Research Note.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=12 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `886b552e77d21322…`, `Defs.lean` `0dfd0b7c33888ad6…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).

```bash
git clone https://github.com/linh-math-proofs/pilipczuk79-ep-sparsification-conj13
cd pilipczuk79-ep-sparsification-conj13
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms MS2601Conj16.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) / [`OVERVIEW.tex`](OVERVIEW.tex) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`CNFPoset.lean`](CNFPoset.lean), [`FOBuilder.lean`](FOBuilder.lean), [`HostFO.lean`](HostFO.lean), [`HostGraph.lean`](HostGraph.lean), [`NoCoding.lean`](NoCoding.lean), [`NowhereDense.lean`](NowhereDense.lean), +3 more | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.36.0` kernel;
- Mathlib (`fc4f59e577fe`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_pilipczuk79_ep_sparsification_conj13,
  author       = {Linh V. H. Le},
  title        = {Existential-Positive Sparsification of Partially Reflexive Monadically Dependent Graph Classes},
  year         = {2026},
  doi          = {10.5281/zenodo.25321055},
  url          = {https://doi.org/10.5281/zenodo.25321055}
}
```
