# Review guide: Existential-Positive Sparsification of Partially Reflexive Monadically Dependent Graph Classes

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25321055](https://doi.org/10.5281/zenodo.25321055)
- **Source problem:** [arXiv:2601.15890](https://arxiv.org/abs/2601.15890)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 265 | `886b552e77d21322c5f0f804abdfff46e104f5ecc3c2e689812813ef594e5a64` |
| [`Defs.lean`](Defs.lean) | 215 | `0dfd0b7c33888ad64ea0d75214ba06320e256c4efff1fab8f58edb4a9e3df0ed` |
| [`comparator.json`](comparator.json) | 15 | `31cf75d8477c376b5967727af96b70ac5d253e074a48bf2297792ec729a319fe` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `MS2601Conj16.main_target`
- **Exported answer/definition(s):** `MS2601Conj16.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.ModelTheory.Semantics

@[expose] public section

/-!
# Existential Positive Sparsification Conjecture

Formalization of Conjecture 1.6 (`\label{conjecture:positive-general}`) from:
Nikolas Mählmann and Sebastian Siebertz,
*Existential Positive Transductions of Sparse Graphs*, `arXiv:2601.15890v1` (2026).

In `arXiv:2601.15890v1`, Conjecture 1.6 asks whether, for every class `𝒞` of finite reflexive
undirected graphs, `𝒞` is semi-ladder-free and monadically dependent if and only if `𝒞` is an
existential-positive (`∃⁺` / EP) transduction of a nowhere dense class of finite reflexive graphs.
The reverse implication (`(2) ⇒ (1)`) is already established in the same paper as Theorem 1.8
(`\label{thm:co-matching-freeness-preserved}`), leaving the forward implication (`(1) ⇒ (2)`)
as the open conjecture. Since the truth value of Conjecture 1.6 is open in the source paper,
`main_target` is parameterized by `answer : Bool`.

## Notation Dictionary
- `PRGraph V`: finite (or general) partially reflexive undirected graph (symmetric binary edge
  relation `Adj`, allowing arbitrary self-loops; Section 2, Preliminaries).
- `PRGraph.IsReflexive G`: every vertex of `G` has a self-loop (`∀ v, G.Adj v v`).
- `PRGraph.toSimpleGraph G`: underlying loopless simple graph obtained by removing self-loops.
- `GraphClass`: class of finite partially reflexive graphs over canonical vertex types `Fin n`.
- `IsReflexiveClass C`: every graph in `C` is reflexive.
- `allSimpleGraphs`: the class of all finite irreflexive (simple) undirected graphs.
- `HasSemiInducedHalfGraph G t`, `HalfGraphFree C`: semi-induced half-graph of order `t`
  (`a_i b_j ∈ E(G) ↔ i ≤ j` on disjoint sides of size `t`; Definition 1.1).
- `HasSemiInducedCoMatching G t`, `CoMatchingFree C`: semi-induced co-matching of order `t`
  (`a_i b_j ∈ E(G) ↔ i ≠ j` on disjoint sides of size `t`; Definition 1.1).
- `SemiLadderFree C`: `HalfGraphFree C ∧ CoMatchingFree C` (Definition 1.1).
- `coloredGraphLanguage k`: relational first-order language with one binary adjacency relation
  and `k` unary color predicates (Section 2).
- `IsEPBoundedFormula`, `IsEPFormula`: existential-positive (`∃⁺`) first-order formulas built
  from `⊥`, `⊤`, `=`, atomic relations, `∧`, `∨`, and `∃` (no `¬`, no `∀`; Section 2).
- `GraphTransduction`, `Transduces`, `EPTransduces`: non-copying first-order and `∃⁺` graph
  transductions (`I ∘ Γ_σ`; Section 2). Global symmetry of the edge formula is absorbable via
  `η(x, y) ⊓ η(y, x)`, which preserves both FO and `∃⁺` formulas.
- `MonadicallyDependent C`: `C` does not FO-transduce `allSimpleGraphs` (Section 2).
- `ShallowMinorModel`, `HasShallowMinor`, `NowhereDense C`: depth-`r` shallow minors and nowhere
  dense graph classes (Nešetřil–Ossona de Mendez; Section 1).
-/

namespace MS2601Conj16

/-- A partially reflexive undirected graph on vertex type `V`: a symmetric binary adjacency
relation `Adj`, allowing arbitrary self-loops (`arXiv:2601.15890v1`, Section 2). -/
structure PRGraph (V : Type*) where
  /-- The adjacency relation. -/
  Adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : Symmetric Adj

/-- A partially reflexive graph is reflexive if every vertex has a self-loop
(`arXiv:2601.15890v1`, Section 1 & Section 2). -/
def PRGraph.IsReflexive {V : Type*} (G : PRGraph V) : Prop :=
  ∀ v : V, G.Adj v v

/-- The underlying loopless simple graph of a partially reflexive graph `G`, obtained by
removing all self-loops (`u ≠ v ∧ G.Adj u v`). -/
def PRGraph.toSimpleGraph {V : Type*} (G : PRGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.Adj u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, G.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A class of finite partially reflexive undirected graphs, represented on the canonical
vertex types `Fin n`. -/
abbrev GraphClass : Type :=
  ∀ n : ℕ, PRGraph (Fin n) → Prop

/-- A graph class consists of reflexive graphs if every member is reflexive
(`arXiv:2601.15890v1`, Section 1 & Section 2). -/
def IsReflexiveClass (C : GraphClass) : Prop :=
  ∀ (n : ℕ) (G : PRGraph (Fin n)), C n G → G.IsReflexive

/-- The class of all finite irreflexive (simple) undirected graphs. -/
def allSimpleGraphs : GraphClass :=
  fun _ G => ∀ v, ¬ G.Adj v v

/-- `G` contains a semi-induced half-graph of order `t`: two disjoint `t`-element sequences of
distinct vertices `a, b : Fin t → V` with `G.Adj (a i) (b j) ↔ i ≤ j` for all `i, j : Fin t`
(`arXiv:2601.15890v1`, Definition 1.1). -/
def HasSemiInducedHalfGraph {V : Type*} (G : PRGraph V) (t : ℕ) : Prop :=
  ∃ (a b : Fin t → V), Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j : Fin t, G.Adj (a i) (b j) ↔ i ≤ j

/-- `G` contains a semi-induced co-matching of order `t`: two disjoint `t`-element sequences of
distinct vertices `a, b : Fin t → V` with `G.Adj (a i) (b j) ↔ i ≠ j` for all `i, j : Fin t`
(`arXiv:2601.15890v1`, Definition 1.1). -/
def HasSemiInducedCoMatching {V : Type*} (G : PRGraph V) (t : ℕ) : Prop :=
  ∃ (a b : Fin t → V), Function.Injective a ∧ Function.Injective b ∧
    (∀ i j, a i ≠ b j) ∧ ∀ i j : Fin t, G.Adj (a i) (b j) ↔ i ≠ j

/-- A graph class is half-graph-free if some semi-induced half-graph is excluded across all
graphs in the class (`arXiv:2601.15890v1`, Definition 1.1). -/
def HalfGraphFree (C : GraphClass) : Prop :=
  ∃ t : ℕ, ∀ (n : ℕ) (G : PRGraph (Fin n)), C n G → ¬ HasSemiInducedHalfGraph G t

/-- A graph class is co-matching-free if some semi-induced co-matching is excluded across all
graphs in the class (`arXiv:2601.15890v1`, Definition 1.1). -/
def CoMatchingFree (C : GraphClass) : Prop :=
  ∃ t : ℕ, ∀ (n : ℕ) (G : PRGraph (Fin n)), C n G → ¬ HasSemiInducedCoMatching G t

/-- A graph class is semi-ladder-free if it is both half-graph-free and co-matching-free
(`arXiv:2601.15890v1`, Definition 1.1 & Section 1). -/
def SemiLadderFree (C : GraphClass) : Prop :=
  HalfGraphFree C ∧ CoMatchingFree C

/-- Relation symbols for `k`-colored graphs: one binary edge relation `adj` and `k` unary
color predicates `color i` (`arXiv:2601.15890v1`, Section 2). -/
inductive ColoredGraphRel (k : ℕ) : ℕ → Type
  /-- The binary adjacency relation symbol `E`. -/
  | adj : ColoredGraphRel k 2
  /-- The `i`-th unary color predicate symbol. -/
  | color (i : Fin k) : ColoredGraphRel k 1

/-- The purely relational first-order language of `k`-colored graphs. -/
def coloredGraphLanguage (k : ℕ) : FirstOrder.Language :=
  ⟨fun _ => Empty, ColoredGraphRel k⟩

/-- A graph `G` expanded with `k` unary color predicates `col`, viewed as a first-order
structure for `coloredGraphLanguage k`. -/
abbrev coloredGraphStructure {V : Type*} {k : ℕ} (G : PRGraph V) (col : Fin k → Set V) :
    (coloredGraphLanguage k).Structure V where
  funMap f := Empty.elim f
  RelMap
    | .adj => fun x => G.Adj (x 0) (x 1)
    | .color i => fun x => x 0 ∈ col i

/-- Realization of a formula `φ` over `coloredGraphLanguage k` in the colored graph `(G, col)`
at valuation `v`. -/
def RealizeIn {V : Type*} {k : ℕ} {α : Type*} (G : PRGraph V) (col : Fin k → Set V)
    (φ : (coloredGraphLanguage k).Formula α) (v : α → V) : Prop :=
  letI := coloredGraphStructure G col
  φ.Realize v

/-- Syntactic existential-positive (`∃⁺` / EP) bounded formulas over a first-order language `L`:
formulas built from `⊥`, `⊤`, positive equality `=`, atomic relations, conjunction `⊓`,
disjunction `⊔`, and existential quantification `ex` (no negation, no universal quantification;
`arXiv:2601.15890v1`, Section 2). -/
inductive IsEPBoundedFormula {L : FirstOrder.Language} {α : Type*} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  /-- Falsum `⊥`. -/
  | bot {n} : IsEPBoundedFormula (⊥ : L.BoundedFormula α n)
  /-- Verum `⊤`. -/
  | top {n} : IsEPBoundedFormula (⊤ : L.BoundedFormula α n)
  /-- Positive equality `t₁ = t₂`. -/
  | equal {n} (t₁ t₂ : L.Term (α ⊕ Fin n)) :
      IsEPBoundedFormula (FirstOrder.Language.BoundedFormula.equal t₁ t₂)
  /-- Positive atomic relation `R(ts)`. -/
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ Fin n)) :
      IsEPBoundedFormula (FirstOrder.Language.BoundedFormula.rel R ts)
  /-- Conjunction `φ ∧ ψ`. -/
  | inf {n} {φ ψ : L.BoundedFormula α n} :
      IsEPBoundedFormula φ → IsEPBoundedFormula ψ → IsEPBoundedFormula (φ ⊓ ψ)
  /-- Disjunction `φ ∨ ψ`. -/
  | sup {n} {φ ψ : L.BoundedFormula α n} :
      IsEPBoundedFormula φ → IsEPBoundedFormula ψ → IsEPBoundedFormula (φ ⊔ ψ)
  /-- Existential quantification `∃ x, φ`. -/
  | ex {n} {φ : L.BoundedFormula α (n + 1)} :
      IsEPBoundedFormula φ → IsEPBoundedFormula φ.ex

/-- A first-order formula `φ : L.Formula α` is existential-positive (`∃⁺`) if it satisfies
`IsEPBoundedFormula` (`arXiv:2601.15890v1`, Section 2). -/
abbrev IsEPFormula {L : FirstOrder.Language} {α : Type*} (φ : L.Formula α) : Prop :=
  IsEPBoundedFormula φ

/-- A non-copying first-order graph transduction `I ∘ Γ_σ`: `colors` unary color predicates,
a unary domain formula `domain` (`ν(x)`), and a binary edge formula `edge` (`η(x, y)`)
(`arXiv:2601.15890v1`, Section 2). -/
structure GraphTransduction where
  /-- The number of unary color predicates in the coloring step `Γ_σ`. -/
  colors : ℕ
  /-- The domain formula `ν(x)` selecting output vertices. -/
  domain : (coloredGraphLanguage colors).Formula (Fin 1)
  /-- The edge formula `η(x, y)` defining output adjacency. -/
  edge : (coloredGraphLanguage colors).Formula (Fin 2)

/-- A graph transduction is existential-positive (`∃⁺` / EP) if both its domain formula and its
edge formula are existential-positive (`arXiv:2601.15890v1`, Section 2). -/
def GraphTransduction.IsEP (T : GraphTransduction) : Prop :=
  IsEPFormula T.domain ∧ IsEPFormula T.edge

/-- The transduction `T` produces every graph in `D` (up to isomorphism) from some coloring of
some graph in `C` (`D ⊆ T(C)`; `arXiv:2601.15890v1`, Section 2). -/
def RealizesTransduction (T : GraphTransduction) (C D : GraphClass) : Prop :=
  ∀ (m : ℕ) (H : PRGraph (Fin m)), D m H →
    ∃ (n : ℕ) (G : PRGraph (Fin n)), C n G ∧
      ∃ (col : Fin T.colors → Set (Fin n)) (f : Fin m ↪ Fin n),
        (∀ x : Fin n, x ∈ Set.range f ↔ RealizeIn G col T.domain ![x]) ∧
        ∀ u v : Fin m, H.Adj u v ↔ RealizeIn G col T.edge ![f u, f v]

/-- Class `C` FO-transduces class `D` (`D` is a transduction of `C`;
`arXiv:2601.15890v1`, Section 2). -/
def Transduces (C D : GraphClass) : Prop :=
  ∃ T : GraphTransduction, RealizesTransduction T C D

/-- Class `C` `∃⁺`-transduces class `D` (`D` is an existential-positive transduction of `C`;
`arXiv:2601.15890v1`, Section 2). -/
def EPTransduces (C D : GraphClass) : Prop :=
  ∃ T : GraphTransduction, T.IsEP ∧ RealizesTransduction T C D

/-- A graph class is monadically dependent if it does not FO-transduce the class of all finite
simple graphs (`arXiv:2601.15890v1`, Section 2 & Section 3.1). -/
def MonadicallyDependent (C : GraphClass) : Prop :=
  ¬ Transduces C allSimpleGraphs

/-- A model of a simple graph `H` as a depth-`r` shallow minor of a simple graph `G`:
pairwise disjoint nonempty branch sets of radius at most `r` (witnessed by walks inside each
branch set from a center vertex) with an edge of `G` between branch sets of adjacent vertices
of `H`. -/
structure ShallowMinorModel {V W : Type*} (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V) where
  /-- The branch set representing each vertex of `H`. -/
  branch : W → Set V
  /-- The center vertex of each branch set. -/
  center : W → V
  /-- Every center lies in its branch set (ensuring branch sets are nonempty). -/
  center_mem : ∀ u, center u ∈ branch u
  /-- Distinct branch sets are pairwise disjoint. -/
  disjoint : ∀ u v, u ≠ v → Disjoint (branch u) (branch v)
  /-- Every vertex in a branch set is reached from its center by a walk of length at most `r`
  staying inside the branch set. -/
  radius_le : ∀ u, ∀ x ∈ branch u, ∃ w : G.Walk (center u) x,
    w.length ≤ r ∧ ∀ y ∈ w.support, y ∈ branch u
  /-- Adjacent vertices of `H` have at least one edge of `G` between their branch sets. -/
  adj : ∀ u v, H.Adj u v → ∃ x ∈ branch u, ∃ y ∈ branch v, G.Adj x y

/-- `H` is a depth-`r` shallow minor of `G`. -/
def HasShallowMinor {V W : Type*} (G : SimpleGraph V) (r : ℕ) (H : SimpleGraph W) : Prop :=
  Nonempty (ShallowMinorModel r H G)

/-- A graph class is nowhere dense if for every depth `r : ℕ`, there exists `t : ℕ` such that
no graph in the class has the complete graph `K_t` as a depth-`r` shallow minor of its
underlying simple graph (Nešetřil–Ossona de Mendez; `arXiv:2601.15890v1`, Section 1). -/
def NowhereDense (C : GraphClass) : Prop :=
  ∀ r : ℕ, ∃ t : ℕ, ∀ (n : ℕ) (G : PRGraph (Fin n)), C n G →
    ¬ HasShallowMinor G.toSimpleGraph r (⊤ : SimpleGraph (Fin t))

/-- Truth value of the Existential Positive Sparsification Conjecture
(`arXiv:2601.15890v1`, Conjecture 1.6 / `\label{conjecture:positive-general}`):
`true` if every semi-ladder-free, monadically dependent class of finite reflexive undirected
graphs is an `∃⁺`-transduction of a nowhere dense class of finite reflexive undirected graphs,
and `false` otherwise. -/
def answer : Bool := sorry

/-- Main target: resolution of Mählmann & Siebertz's Existential Positive Sparsification
Conjecture (`arXiv:2601.15890v1`, Conjecture 1.6 / `\label{conjecture:positive-general}`).
The converse implication (`EPTransduces D C` with `D` nowhere dense implies `C` semi-ladder-free
and monadically dependent) is already proved in `arXiv:2601.15890v1`, Theorem 1.8. -/
theorem main_target :
    if answer then
      ∀ C : GraphClass, IsReflexiveClass C → SemiLadderFree C → MonadicallyDependent C →
        ∃ D : GraphClass, IsReflexiveClass D ∧ NowhereDense D ∧ EPTransduces D C
    else
      ¬ ∀ C : GraphClass, IsReflexiveClass C → SemiLadderFree C → MonadicallyDependent C →
        ∃ D : GraphClass, IsReflexiveClass D ∧ NowhereDense D ∧ EPTransduces D C := by
  sorry

end MS2601Conj16
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves MS2601Conj16.answer = true and MS2601Conj16.main_target (Conjecture 1.6 of Mählmann and Siebertz, arXiv:2601.15890v1; Corollary 1.2 (1) => (2)): every semi-ladder-free, monadically dependent class of finite reflexive undirected graphs is an ∃^+-transduction of a nowhere dense class of finite reflexive undirected graphs. Internally establishes the general partially reflexive forward direction Theorem 1.1 (1) => (4) for arbitrary forbidden parameters (t_0, c_0) >= (1, 1) via exists_nowhereDense_hostClassRefl and hostClassRefl_epTransduces, together with finite hypergraph Ramsey, Lemma 2.1, Lemma 2.2, Section 3 (Lemmas 3.1, 3.2, and 3.4, and Corollaries 3.3 and 3.5), Lemma 4.1 (No-Coding), Definition 4.2, and Theorem 4.3. Independently verified using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** Lean verifies MS2601Conj16.answer = true and MS2601Conj16.main_target (Conjecture 1.6 of Mählmann and Siebertz) together with the general partially reflexive forward sparsification Theorem 1.1 (1) => (4) (exists_nowhereDense_hostClassRefl and hostClassRefl_epTransduces) using only standard Lean axioms (propext, Quot.sound, Classical.choice). The simultaneous irreflexive-host instantiation Theorem 1.1 (1) => (3), the elementary MNEP refutation (Theorem 5.1), the converse implications (5) => (1) and (2) => (1), and Corollary 1.3 are established in prose in the Research Note.
- **Statement divergences from source paper:** 1. The exported theorem MS2601Conj16.main_target states the reflexive-class conjecture (Corollary 1.2 (1) => (2)), while the internal theorems exists_nowhereDense_hostClassRefl and hostClassRefl_epTransduces prove the general partially reflexive forward implication Theorem 1.1 (1) => (4) on the reflexive host class; although hostSimp and its uniform biclique-freeness are formalized, the exported EPTransduces theorem is stated on hostClassRefl rather than simultaneously on the irreflexive host class (Theorem 1.1 (1) => (3)). 2. The elementary MNEP refutation (Theorem 5.1), the converse arrows (5) => (1) and (2) => (1) of Theorem 1.1, and Corollary 1.3 are proved in prose in the Research Note and are not formalized in Lean. 3. In Theorem 4.3 Step 1, HostGraph.lean uses 12 directed edge-block colors rather than 8 undirected blocks, yielding an equivalent Ramsey bound hostBicliqueBound with the same conclusion. 4. GraphTransduction in Defs.lean does not encode symmetry of the edge formula in its type signature, whereas the constructed ∃^+-interpretation in HostGraph.lean is explicitly symmetric, equality-free, and negation-free.

## 3. Proof architecture and module map

Defs.lean defines partially reflexive graphs, first-order and ∃^+ formulas/transductions, monadic dependence, and nowhere density. Ramsey.lean proves finite hypergraph Ramsey, Multi-Dimensional Bipartite Ramsey, and the Bipartite Fiber Dichotomy. CNFPoset.lean develops the equality-free 2-level positive CNF poset, chain-height and universal-set bounds, the downward-induction Family Lemma, and all four biclique bounds on I_min, H_cov, E_res, and J_max. NoCoding.lean proves elementary finite no-coding; HostGraph.lean builds the 4-sort host, proves uniform K_{R,R}-freeness, and proves the height-colored Hasse ∃^+-transduction; FOBuilder.lean, Subdivision.lean, HostFO.lean, PathGrid.lean, and NowhereDense.lean establish direct nowhere-denseness via the (L_sub - 1)-subdivision pullback, and Solution.lean assembles MS2601Conj16.main_target.

Total Lean source: **12 modules** (**10,831 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`CNFPoset.lean`](CNFPoset.lean) | 1692 | CNFPoset: Single-Threshold Equality-Free 2-Level CNF Poset and Biclique Bounds — `HasIrreflClique` (L32), `not_hasIrreflClique_one_of_isReflexive` (L36), `HasSemiInducedHalfGraph.mono` (L42), `HasSemiInducedCoMatching.mono` (L51), `Params` (L61), `L` (L71), +51 more |
| [`Challenge.lean`](Challenge.lean) | 265 | Existential Positive Sparsification Conjecture — `PRGraph` (L54), `PRGraph.IsReflexive` (L62), `PRGraph.toSimpleGraph` (L67), `GraphClass` (L74), `IsReflexiveClass` (L79), `allSimpleGraphs` (L83), +22 more |
| [`Defs.lean`](Defs.lean) | 215 | Shared Definitions for the Existential Positive Sparsification Conjecture — `PRGraph` (L24), `PRGraph.IsReflexive` (L32), `PRGraph.toSimpleGraph` (L37), `GraphClass` (L44), `IsReflexiveClass` (L49), `allSimpleGraphs` (L53), +20 more |
| [`FOBuilder.lean`](FOBuilder.lean) | 393 | FOBuilder: First-Order and Existential-Positive Formula Combinators — `fvar` (L25), `bvar` (L29), `liftTerm` (L33), `newVar` (L38), `adjBF` (L42), `colBF` (L47), +24 more |
| [`HostFO.lean`](HostFO.lean) | 1118 | HostFO: First-Order Encoding of the 4-Sort Host Profile Transduction — `HostSort3` (L25), `arity` (L38), `ValidRep` (L44), `decode` (L51), `EqRep` (L58), `AdjRep` (L64), +8 more |
| [`HostGraph.lean`](HostGraph.lean) | 1211 | HostGraph: 4-Sort Host Graph, Uniform Biclique-Freeness, and Hasse EP Sparsifier — `HostVertex` (L31), `hostSimpAdj` (L62), `hostSimp` (L78), `hostSimp_irrefl` (L102), `hostRefl` (L112), `hostRefl_isReflexive` (L117), +6 more |
| [`NoCoding.lean`](NoCoding.lean) | 878 | NoCoding: Elementary Finite No-Coding Lemma (Lemma 4.1) — `IdxPart` (L25), `mergeTuple` (L29), `T_sub` (L38), `no_coding` (L553) |
| [`NowhereDense.lean`](NowhereDense.lean) | 3250 | NowhereDense: Direct Nowhere-Denseness of the 4-Sort Host Class (Theorem 4.3 Steps 3–6) — `transduces_allSimpleGraphs_of_profileGrid` (L2393), `exists_nowhereDense_hostClassRefl` (L3234) |
| [`PathGrid.lean`](PathGrid.lean) | 577 | PathGrid: Cross-Disjoint Path Grid of Fixed Profile (Theorem 4.3 Step 2) — `ProfileGrid` (L27), `exists_fixed_profile_of_not_nowhereDense` (L348) |
| [`Ramsey.lean`](Ramsey.lean) | 714 | Ramsey: Finite Hypergraph Ramsey, Multi-Dimensional Bipartite Ramsey, and Gravier Dichotomy — `HypergraphRamseyProp` (L33), `hypergraphRamseyNumber` (L38), `HypergraphRamseyProp.hypergraphRamseyNumber_le` (L41), `HypergraphRamseyProp.exists_monochromatic_subset` (L45), `HypergraphRamseyProp.mono` (L59), `HypergraphRamseyProp.exists_le` (L65), +17 more |
| [`Solution.lean`](Solution.lean) | 58 | Solution: Resolution of the Existential Positive Sparsification Conjecture — `answer` (L29), `main_target` (L34) |
| [`Subdivision.lean`](Subdivision.lean) | 460 | Subdivision: The `(L_sub - 1)`-Subdivision `F` and Exact Edge Recovery via Distance Bounds — `OrientedEdge` (L23), `SubdivVertex` (L30), `SubdivVertex.layer` (L36), `SubdivVertex.isLeft` (L42), `subdivGraph` (L47), `subdivGraph_bipartite` (L93), +3 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=12 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms MS2601Conj16.main_target'
```
