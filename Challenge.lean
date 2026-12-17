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
