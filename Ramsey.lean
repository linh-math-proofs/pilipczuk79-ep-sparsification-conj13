module

public import Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Ramsey: Finite Hypergraph Ramsey, Multi-Dimensional Bipartite Ramsey, and Gravier Dichotomy

Self-contained finite Ramsey preliminaries (Section 2):
- Finite hypergraph Ramsey's theorem (`HypergraphRamseyProp`, `hypergraphRamseyNumber`,
  `exists_hypergraphRamseyProp`, adapted from `TauCeti.Combinatorics.Ramsey.Hypergraph`, Apache-2.0).
- Lemma 2.1 (`bipartiteRamseyNumber`, `bipartite_ramsey`): Multi-Dimensional Bipartite Ramsey.
- Lemma 2.2 (`gravierRamseyNumber`, `gravier_dichotomy`): Quantitative Finite Gravier Dichotomy.
-/

open Finset

namespace MS2601Conj16

section HypergraphRamsey

variable {K V : Type*} {f : K → ℕ} {m n N : ℕ}

/-- Every colouring of the `m`-element subsets of `Fin n` has a set of `f k` vertices all of whose
`m`-element subsets have colour `k`, for some colour `k`. -/
def HypergraphRamseyProp (m : ℕ) (f : K → ℕ) (n : ℕ) : Prop :=
  ∀ c : {t : Finset (Fin n) // #t = m} → K,
    ∃ k, ∃ S : Finset (Fin n), #S = f k ∧ ∀ t, (ht : #t = m) → t ⊆ S → c ⟨t, ht⟩ = k

/-- The least number of vertices with the hypergraph Ramsey property (for finite `K`). -/
noncomputable def hypergraphRamseyNumber (m : ℕ) (f : K → ℕ) : ℕ :=
  sInf {n | HypergraphRamseyProp m f n}

theorem HypergraphRamseyProp.hypergraphRamseyNumber_le (h : HypergraphRamseyProp m f n) :
    hypergraphRamseyNumber m f ≤ n :=
  Nat.sInf_le h

theorem HypergraphRamseyProp.exists_monochromatic_subset (h : HypergraphRamseyProp m f n)
    (c : {t : Finset V // #t = m} → K) {A : Finset V} (hA : n ≤ #A) :
    ∃ k, ∃ S ⊆ A, #S = f k ∧ ∀ t, (ht : #t = m) → t ⊆ S → c ⟨t, ht⟩ = k := by
  let e : Fin n ↪ V :=
    (Fin.castLEEmb hA).trans (A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  obtain ⟨k, S, hS, hc⟩ := h (fun t ↦ c ⟨t.val.map e, by simp [t.property]⟩)
  refine ⟨k, S.map e, ?_, by simpa using hS, ?_⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := mem_map.1 hx
    simp [e]
  · intro t ht htS
    obtain ⟨u, hu, rfl⟩ := subset_map_iff.1 htS
    exact hc u (by simpa using ht) hu

theorem HypergraphRamseyProp.mono (h : HypergraphRamseyProp m f n) (hn : n ≤ N) :
    HypergraphRamseyProp m f N := by
  intro c
  obtain ⟨k, S, -, hS, hc⟩ := h.exists_monochromatic_subset c (A := univ) (by simpa using hn)
  exact ⟨k, S, hS, hc⟩

theorem HypergraphRamseyProp.exists_le [Nonempty K] (h : HypergraphRamseyProp m f n) :
    ∃ k, f k ≤ n := by
  obtain ⟨k, S, hS, -⟩ := h fun _ ↦ Classical.arbitrary K
  exact ⟨k, hS ▸ by simpa using S.card_le_univ⟩

theorem hypergraphRamseyProp_of_lt_uniformity {k : K} (hk : f k < m) (hn : f k ≤ n) :
    HypergraphRamseyProp m f n := by
  intro c
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hn)
  refine ⟨k, S, hS, ?_⟩
  intro t ht htS
  have := card_le_card htS
  omega

theorem hypergraphRamseyProp_of_eq_zero (hm : 0 < m) {k : K} (hk : f k = 0) :
    HypergraphRamseyProp m f n :=
  hypergraphRamseyProp_of_lt_uniformity (hk ▸ hm) (by simp [hk])

@[simp]
theorem hypergraphRamseyProp_zero_uniformity_iff :
    HypergraphRamseyProp 0 f n ↔ ∀ k, f k ≤ n := by
  constructor
  · intro h k
    obtain ⟨j, S, hS, hc⟩ := h (fun _ ↦ k)
    have hj : k = j := hc ∅ (by simp) (empty_subset _)
    subst j
    simpa [hS] using S.card_le_univ
  · intro h c
    let k := c ⟨∅, by simp⟩
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (by simpa using h k)
    refine ⟨k, S, hS, ?_⟩
    intro t ht _
    have : t = ∅ := card_eq_zero.1 ht
    subst t
    rfl

theorem hypergraphRamseyProp_succ [DecidableEq K] {g : K → ℕ}
    (h : ∀ k, HypergraphRamseyProp (m + 1) (Function.update f k (f k - 1)) (g k))
    (hN : HypergraphRamseyProp m g N) : HypergraphRamseyProp (m + 1) f (N + 1) := by
  by_cases h0 : ∃ k, f k = 0
  · obtain ⟨k, hk⟩ := h0
    exact hypergraphRamseyProp_of_eq_zero (by omega) hk
  push Not at h0
  intro c
  let e : Fin N ↪ Fin (N + 1) := Fin.succEmb N
  let d : {t : Finset (Fin N) // #t = m} → K := fun t ↦
    c ⟨insert 0 (t.val.map e), by simp [e, t.property]⟩
  obtain ⟨k, S, hS, hd⟩ := hN d
  obtain ⟨j, T, hTS, hT, hc⟩ :=
    (h k).exists_monochromatic_subset c (A := S.map e) (by simpa using hS.ge)
  by_cases hj : j = k
  · subst j
    have hzero : (0 : Fin (N + 1)) ∉ T := by
      intro hmem
      have := hTS hmem
      simp [e] at this
    refine ⟨k, insert 0 T, ?_, ?_⟩
    · rw [card_insert_of_notMem hzero, hT, Function.update_self]
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (h0 k))
    · intro t ht htT
      by_cases ht0 : 0 ∈ t
      · have hsub : t.erase 0 ⊆ T := by
          intro x hx
          exact (mem_insert.mp (htT (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
        obtain ⟨u, hu, heq⟩ := subset_map_iff.1 (hsub.trans hTS)
        have hu_card : #u = m := by
          have := card_erase_add_one ht0
          rw [heq, card_map, ht] at this
          omega
        have heq' : insert 0 (u.map e) = t := by rw [← heq, insert_erase ht0]
        simpa only [d, heq'] using hd u hu_card hu
      · apply hc t ht
        intro x hx
        exact (mem_insert.mp (htT hx)).resolve_left (fun hx0 ↦ ht0 (hx0 ▸ hx))
  · refine ⟨j, T, ?_, hc⟩
    simpa [Function.update_of_ne hj] using hT

/-- **Finite Ramsey's theorem for uniform hypergraphs**. -/
theorem exists_hypergraphRamseyProp [Finite K] (m : ℕ) (f : K → ℕ) :
    ∃ n, HypergraphRamseyProp m f n := by
  classical
  let := Fintype.ofFinite K
  induction m generalizing f with
  | zero =>
    exact ⟨univ.sup f, hypergraphRamseyProp_zero_uniformity_iff.2 fun k ↦ le_sup (mem_univ k)⟩
  | succ m ihm =>
    suffices ∀ s, ∀ f : K → ℕ, (∑ k, f k) = s → ∃ n, HypergraphRamseyProp (m + 1) f n from
      this _ f rfl
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro f hs
      by_cases h0 : ∃ k, f k = 0
      · obtain ⟨k, hk⟩ := h0
        exact ⟨0, hypergraphRamseyProp_of_eq_zero (by omega) hk⟩
      push Not at h0
      have key (k : K) : ∃ n,
          HypergraphRamseyProp (m + 1) (Function.update f k (f k - 1)) n := by
        refine ih _ ?_ _ rfl
        rw [sum_update_of_mem (mem_univ k), sdiff_singleton_eq_erase]
        have := sum_erase_add univ f (mem_univ k)
        have := h0 k
        omega
      choose g hg using key
      obtain ⟨N, hN⟩ := ihm g
      exact ⟨N + 1, hypergraphRamseyProp_succ hg hN⟩

theorem hypergraphRamseyProp_hypergraphRamseyNumber [Finite K] (m : ℕ) (f : K → ℕ) :
    HypergraphRamseyProp m f (hypergraphRamseyNumber m f) :=
  Nat.sInf_mem (s := {n | HypergraphRamseyProp m f n}) (exists_hypergraphRamseyProp m f)

theorem hypergraphRamseyProp_iff [Finite K] :
    HypergraphRamseyProp m f n ↔ hypergraphRamseyNumber m f ≤ n :=
  ⟨HypergraphRamseyProp.hypergraphRamseyNumber_le,
    (hypergraphRamseyProp_hypergraphRamseyNumber m f).mono⟩

/-- Diagonal graph Ramsey number `R_C(M)`: least `N` such that every coloring of 2-element subsets
of `Fin N` with `Fin C` admits a monochromatic `M`-subset. -/
noncomputable def ramseyGraph (C M : ℕ) : ℕ :=
  hypergraphRamseyNumber 2 (fun (_ : Fin C) => M)

/-- Diagonal graph Ramsey lower bound `M ≤ R_C(M)` whenever `C ≥ 1`. -/
theorem le_ramseyGraph {C M : ℕ} (hC : 1 ≤ C) : M ≤ ramseyGraph C M := by
  haveI : Nonempty (Fin C) := ⟨⟨0, hC⟩⟩
  obtain ⟨_, hk⟩ := (hypergraphRamseyProp_hypergraphRamseyNumber 2 (fun (_ : Fin C) => M)).exists_le
  exact hk

/-- Ordered-pair version of diagonal graph Ramsey: for `N ≥ R_C(M)` and any coloring
`χ : Fin N → Fin N → Fin C` of pairs `i < j`, there exist a color `k` and a strictly increasing
`e : Fin M ↪o Fin N` such that `χ (e r) (e s) = k` for all `r < s`. -/
theorem ramseyGraph_ordered {C M N : ℕ} (hN : ramseyGraph C M ≤ N)
    (χ : Fin N → Fin N → Fin C) :
    ∃ (k : Fin C) (e : Fin M ↪o Fin N), ∀ r s : Fin M, r < s → χ (e r) (e s) = k := by
  let c : {t : Finset (Fin N) // #t = 2} → Fin C := fun t =>
    have hne : t.val.Nonempty := card_pos.mp (by omega)
    χ (t.val.min' hne) (t.val.max' hne)
  obtain ⟨k, S, hS, hc⟩ := (hypergraphRamseyProp_iff.2 hN) c
  refine ⟨k, S.orderEmbOfFin hS, ?_⟩
  intro r s hrs
  let e := S.orderEmbOfFin hS
  have hlt : e r < e s := e.strictMono hrs
  have hne : e r ≠ e s := ne_of_lt hlt
  let t : Finset (Fin N) := {e r, e s}
  have ht : #t = 2 := card_pair hne
  have htS : t ⊆ S := by
    intro x hx
    simp only [t, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact orderEmbOfFin_mem S hS r
    · exact orderEmbOfFin_mem S hS s
  have hct := hc t ht htS
  have hne_t : t.Nonempty := card_pos.mp (by omega)
  have hmin : t.min' hne_t = e r := by
    apply le_antisymm
    · exact min'_le t (e r) (by simp [t])
    · refine le_min' t hne_t (e r) ?_
      intro x hx
      simp only [t, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact le_of_lt hlt
  have hmax : t.max' hne_t = e s := by
    apply le_antisymm
    · refine max'_le t hne_t (e s) ?_
      intro x hx
      simp only [t, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact le_of_lt hlt
      · exact le_rfl
    · exact le_max' t (e s) (by simp [t])
  simpa [c, hmin, hmax] using hct

end HypergraphRamsey

section BipartiteRamsey

/-- Two `ℓ`-tuples over linear orders have the same order type iff they agree on all pairwise
`≤` comparisons. -/
def SameOrderType {α β : Type*} [LinearOrder α] [LinearOrder β] {ℓ : ℕ}
    (a : Fin ℓ → α) (b : Fin ℓ → β) : Prop :=
  ∀ s t : Fin ℓ, a s ≤ a t ↔ b s ≤ b t

/-- Canonical finite representation of order types of `ℓ`-tuples: a cardinality `p ≤ ℓ` together
with a surjection `Fin ℓ → Fin p`. -/
abbrev OrderType (ℓ : ℕ) : Type :=
  Σ p : Fin (ℓ + 1), {π : Fin ℓ → Fin p // Function.Surjective π}

/-- The multi-dimensional bipartite Ramsey threshold `R_bip(m; K, ℓ)` from Lemma 2.1. -/
noncomputable def bipartiteRamseyNumber (K : Type*) [Finite K] (ℓ m : ℕ) : ℕ :=
  hypergraphRamseyNumber (2 * ℓ) (fun (_ : OrderType ℓ × OrderType ℓ → K) => 2 * m + 2 * ℓ)

private theorem orderEmbedding_fin_le_self {p : ℕ} (f : Fin p ↪o Fin p) (x : Fin p) :
    x ≤ f x := by
  rcases x with ⟨n, hn⟩
  show n ≤ (f ⟨n, hn⟩).val
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : k < p := by omega
    have h1 : k ≤ (f ⟨k, hk⟩).val := ih hk
    have h2 : (f ⟨k, hk⟩).val < (f ⟨k + 1, hn⟩).val :=
      f.strictMono (show (⟨k, hk⟩ : Fin p) < ⟨k + 1, hn⟩ by simp)
    omega

private theorem orderIso_fin_eq_refl {p : ℕ} (e : Fin p ≃o Fin p) (x : Fin p) :
    e x = x := by
  apply le_antisymm
  · have h := orderEmbedding_fin_le_self e.symm.toOrderEmbedding (e x)
    simpa using h
  · exact orderEmbedding_fin_le_self e.toOrderEmbedding x

private theorem orderEmbOfFin_eq_of_map_univ {k N : ℕ} (g : Fin k ↪o Fin N)
    {S : Finset (Fin N)} (hS : S = Finset.univ.map g.toEmbedding) (hcard : #S = k) :
    S.orderEmbOfFin hcard = g := by
  classical
  apply DFunLike.ext
  intro i
  have hmem : ∀ x : S, ∃ j : Fin k, g j = x.val := fun x => by
    have hx : x.val ∈ Finset.univ.map g.toEmbedding := hS ▸ x.property
    rw [mem_map] at hx
    rcases hx with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let isoG : Fin k ≃o S :=
    { toFun := fun j => ⟨g j, by rw [hS]; exact mem_map.2 ⟨j, mem_univ j, rfl⟩⟩
      invFun := fun x => Classical.choose (hmem x)
      left_inv := fun j => by
        apply g.injective
        exact Classical.choose_spec (hmem ⟨g j, by rw [hS]; exact mem_map.2 ⟨j, mem_univ j, rfl⟩⟩)
      right_inv := fun x => Subtype.ext (Classical.choose_spec (hmem x))
      map_rel_iff' := fun {a b} => g.map_rel_iff }
  let e : Fin k ≃o Fin k := (S.orderIsoOfFin hcard).trans isoG.symm
  have hi : e i = i := orderIso_fin_eq_refl e i
  have h1 : isoG (e i) = isoG i := congrArg isoG hi
  have h2 : isoG (e i) = S.orderIsoOfFin hcard i := by simp [e]
  have h3 : (S.orderIsoOfFin hcard i).val = (isoG i).val :=
    congrArg Subtype.val (h2.symm.trans h1)
  exact h3

private noncomputable def toOrderType {ℓ m : ℕ} (a : Fin ℓ → Fin m) : OrderType ℓ :=
  let U : Finset (Fin m) := Finset.univ.image a
  have hU : U.card ≤ ℓ := by
    calc U.card ≤ (Finset.univ : Finset (Fin ℓ)).card := card_image_le
      _ = ℓ := card_fin ℓ
  let p : Fin (ℓ + 1) := ⟨U.card, Nat.lt_succ_of_le hU⟩
  let iso : Fin p.val ≃o U := U.orderIsoOfFin rfl
  let π : Fin ℓ → Fin p.val := fun r => iso.symm ⟨a r, mem_image_of_mem a (mem_univ r)⟩
  ⟨p, π, fun k => by
    have hk : (iso k).val ∈ U := (iso k).property
    rw [mem_image] at hk
    rcases hk with ⟨r, _, hr⟩
    refine ⟨r, ?_⟩
    dsimp only [π]
    apply iso.injective
    ext
    simp [hr]⟩

private theorem orderEmbOfFin_toOrderType {ℓ m : ℕ} (a : Fin ℓ → Fin m) (r : Fin ℓ) :
    (Finset.univ.image a).orderEmbOfFin rfl ((toOrderType a).2.1 r) = a r := by
  change (((Finset.univ.image a).orderIsoOfFin rfl)
    (((Finset.univ.image a).orderIsoOfFin rfl).symm ⟨a r, _⟩)).val = a r
  simp

private theorem orderType_eq_of_rel_iff {ℓ : ℕ} (ot₁ ot₂ : OrderType ℓ)
    (hrel : ∀ s t : Fin ℓ, ot₁.2.1 s ≤ ot₁.2.1 t ↔ ot₂.2.1 s ≤ ot₂.2.1 t) :
    ot₁ = ot₂ := by
  classical
  rcases ot₁ with ⟨p₁, π₁, hπ₁⟩
  rcases ot₂ with ⟨p₂, π₂, hπ₂⟩
  dsimp only at hrel
  have heq_iff : ∀ s t : Fin ℓ, π₁ s = π₁ t ↔ π₂ s = π₂ t := by
    intro s t
    simp only [le_antisymm_iff, hrel]
  let g : Fin p₁.val → Fin p₂.val := fun i => π₂ (Classical.choose (hπ₁ i))
  let gInv : Fin p₂.val → Fin p₁.val := fun j => π₁ (Classical.choose (hπ₂ j))
  have hg_comp : ∀ s : Fin ℓ, g (π₁ s) = π₂ s := fun s =>
    (heq_iff _ _).1 (Classical.choose_spec (hπ₁ (π₁ s)))
  have hgInv_comp : ∀ s : Fin ℓ, gInv (π₂ s) = π₁ s := fun s =>
    (heq_iff _ _).2 (Classical.choose_spec (hπ₂ (π₂ s)))
  let iso : Fin p₁.val ≃o Fin p₂.val :=
    { toFun := g
      invFun := gInv
      left_inv := fun i => by
        obtain ⟨s, rfl⟩ := hπ₁ i
        rw [hg_comp, hgInv_comp]
      right_inv := fun j => by
        obtain ⟨s, rfl⟩ := hπ₂ j
        rw [hgInv_comp, hg_comp]
      map_rel_iff' := fun {i₁ i₂} => by
        obtain ⟨s₁, rfl⟩ := hπ₁ i₁
        obtain ⟨s₂, rfl⟩ := hπ₁ i₂
        change g (π₁ s₁) ≤ g (π₁ s₂) ↔ π₁ s₁ ≤ π₁ s₂
        rw [hg_comp, hg_comp, hrel] }
  have hp_val : p₁.val = p₂.val := by
    have := Fintype.card_congr iso.toEquiv
    simpa using this
  have hp : p₁ = p₂ := Fin.ext hp_val
  subst hp
  congr 1
  apply Subtype.ext
  funext s
  have := orderIso_fin_eq_refl iso (π₁ s)
  simpa [iso, hg_comp] using this.symm

private theorem toOrderType_eq_of_sameOrderType {ℓ m : ℕ} {a₁ a₂ : Fin ℓ → Fin m}
    (h : SameOrderType a₁ a₂) : toOrderType a₁ = toOrderType a₂ := by
  apply orderType_eq_of_rel_iff
  intro s t
  have h1 : ∀ x y : Fin (toOrderType a₁).1.val,
      x ≤ y ↔ (Finset.univ.image a₁).orderEmbOfFin rfl x ≤
        (Finset.univ.image a₁).orderEmbOfFin rfl y :=
    fun x y => ((Finset.univ.image a₁).orderEmbOfFin rfl).le_iff_le.symm
  have h2 : ∀ x y : Fin (toOrderType a₂).1.val,
      x ≤ y ↔ (Finset.univ.image a₂).orderEmbOfFin rfl x ≤
        (Finset.univ.image a₂).orderEmbOfFin rfl y :=
    fun x y => ((Finset.univ.image a₂).orderEmbOfFin rfl).le_iff_le.symm
  rw [h1, orderEmbOfFin_toOrderType a₁ s, orderEmbOfFin_toOrderType a₁ t, h s t,
    h2, orderEmbOfFin_toOrderType a₂ s, orderEmbOfFin_toOrderType a₂ t]

/-- **Lemma 2.1 (Multi-Dimensional Bipartite Ramsey).**
For any finite color type `K`, arity `ℓ`, target size `m`, and `N ≥ R_bip(m; K, ℓ)`, every
coloring `f : (Fin ℓ → Fin N) → (Fin ℓ → Fin N) → K` admits strictly increasing embeddings
`φ ψ : Fin m ↪o Fin N` on which `f (φ ∘ a) (ψ ∘ b)` depends solely on the order types of `a`
and `b`. -/
theorem bipartite_ramsey {K : Type*} [Finite K] (ℓ m : ℕ) {N : ℕ}
    (hN : bipartiteRamseyNumber K ℓ m ≤ N)
    (f : (Fin ℓ → Fin N) → (Fin ℓ → Fin N) → K) :
    ∃ (φ ψ : Fin m ↪o Fin N),
      ∀ (a₁ a₂ b₁ b₂ : Fin ℓ → Fin m),
        SameOrderType a₁ a₂ → SameOrderType b₁ b₂ →
        f (φ ∘ a₁) (ψ ∘ b₁) = f (φ ∘ a₂) (ψ ∘ b₂) := by
  let c : {S : Finset (Fin N) // #S = 2 * ℓ} → (OrderType ℓ × OrderType ℓ → K) :=
    fun ⟨S, hS⟩ ⟨⟨p, π, _⟩, ⟨q, σ, _⟩⟩ =>
      let s : Fin (2 * ℓ) ↪o Fin N := S.orderEmbOfFin hS
      f (fun r => s ⟨(π r).val, by have := p.isLt; have := (π r).isLt; omega⟩)
        (fun r => s ⟨2 * ℓ - q.val + (σ r).val, by have := q.isLt; have := (σ r).isLt; omega⟩)
  obtain ⟨k, H, hH, hc⟩ := (hypergraphRamseyProp_iff.2 hN) c
  let hEmb : Fin (2 * m + 2 * ℓ) ↪o Fin N := H.orderEmbOfFin hH
  let φ : Fin m ↪o Fin N :=
    OrderEmbedding.ofStrictMono (fun r => hEmb ⟨r.val, by omega⟩) (by
      intro i j hij
      exact hEmb.strictMono (show (⟨i.val, _⟩ : Fin (2 * m + 2 * ℓ)) < ⟨j.val, _⟩ by
        change i.val < j.val; exact hij))
  let ψ : Fin m ↪o Fin N :=
    OrderEmbedding.ofStrictMono (fun r => hEmb ⟨m + 2 * ℓ + r.val, by omega⟩) (by
      intro i j hij
      exact hEmb.strictMono (show (⟨m + 2 * ℓ + i.val, _⟩ : Fin (2 * m + 2 * ℓ)) <
        ⟨m + 2 * ℓ + j.val, _⟩ by
          change m + 2 * ℓ + i.val < m + 2 * ℓ + j.val
          have : i.val < j.val := hij
          omega))
  have hval : ∀ a b : Fin ℓ → Fin m, f (φ ∘ a) (ψ ∘ b) = k (toOrderType a, toOrderType b) := by
    intro a b
    let U : Finset (Fin m) := Finset.univ.image a
    let V : Finset (Fin m) := Finset.univ.image b
    have hU : U.card ≤ ℓ := by
      calc U.card ≤ (Finset.univ : Finset (Fin ℓ)).card := card_image_le
        _ = ℓ := card_fin ℓ
    have hV : V.card ≤ ℓ := by
      calc V.card ≤ (Finset.univ : Finset (Fin ℓ)).card := card_image_le
        _ = ℓ := card_fin ℓ
    let uEmb : Fin U.card ↪o Fin m := U.orderEmbOfFin rfl
    let vEmb : Fin V.card ↪o Fin m := V.orderEmbOfFin rfl
    let tFun : Fin (2 * ℓ) → Fin (2 * m + 2 * ℓ) := fun i =>
      if h1 : i.val < U.card then
        ⟨(uEmb ⟨i.val, h1⟩).val, by have := (uEmb ⟨i.val, h1⟩).isLt; omega⟩
      else if h2 : i.val < 2 * ℓ - V.card then
        ⟨m + (i.val - U.card), by omega⟩
      else
        ⟨m + 2 * ℓ + (vEmb ⟨i.val - (2 * ℓ - V.card), by omega⟩).val,
          by have := (vEmb ⟨i.val - (2 * ℓ - V.card), by omega⟩).isLt; omega⟩
    have htMono : StrictMono tFun := by
      intro i j hij
      change (tFun i).val < (tFun j).val
      have hij' : i.val < j.val := hij
      dsimp only [tFun]
      split_ifs with h1i h1j h2j h2i h1j' h2j'
      · exact uEmb.strictMono (show (⟨i.val, h1i⟩ : Fin U.card) < ⟨j.val, h1j⟩ from hij')
      · dsimp only; have := (uEmb ⟨i.val, h1i⟩).isLt; omega
      · dsimp only; have := (uEmb ⟨i.val, h1i⟩).isLt; omega
      · omega
      · dsimp only; omega
      · dsimp only; omega
      · omega
      · omega
      · dsimp only
        have hlt : (vEmb ⟨i.val - (2 * ℓ - V.card), by omega⟩).val <
            (vEmb ⟨j.val - (2 * ℓ - V.card), by omega⟩).val :=
          vEmb.strictMono (show (⟨i.val - (2 * ℓ - V.card), _⟩ : Fin V.card) <
            ⟨j.val - (2 * ℓ - V.card), _⟩ by
              change i.val - (2 * ℓ - V.card) < j.val - (2 * ℓ - V.card); omega)
        omega
    let g : Fin (2 * ℓ) ↪o Fin N := (OrderEmbedding.ofStrictMono tFun htMono).trans hEmb
    let S : Finset (Fin N) := Finset.univ.map g.toEmbedding
    have hS : #S = 2 * ℓ := by simp [S]
    have hSH : S ⊆ H := by
      intro x hx
      rw [mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact orderEmbOfFin_mem H hH (tFun i)
    have hSg : S.orderEmbOfFin hS = g := orderEmbOfFin_eq_of_map_univ g rfl hS
    have hck := hc S hS hSH
    have heval := congrFun hck (toOrderType a, toOrderType b)
    rw [← heval]
    dsimp only [c]
    rw [hSg]
    congr 1
    · funext r
      have hr_lt : ((toOrderType a).2.1 r).val < U.card := ((toOrderType a).2.1 r).isLt
      have harg : tFun ⟨((toOrderType a).2.1 r).val, by omega⟩ = ⟨(a r).val, by omega⟩ := by
        ext
        dsimp only [tFun]
        rw [dite_eq_left_of_eq_true (eq_true hr_lt)]
        exact congrArg Fin.val (orderEmbOfFin_toOrderType a r)
      change hEmb ⟨(a r).val, _⟩ = hEmb (tFun ⟨((toOrderType a).2.1 r).val, _⟩)
      rw [harg]
    · funext r
      have hr_lt : ((toOrderType b).2.1 r).val < V.card := ((toOrderType b).2.1 r).isLt
      have harg : tFun ⟨2 * ℓ - V.card + ((toOrderType b).2.1 r).val, by omega⟩ =
          ⟨m + 2 * ℓ + (b r).val, by omega⟩ := by
        ext
        dsimp only [tFun]
        rw [dite_eq_right_of_eq_false (eq_false (by omega)),
          dite_eq_right_of_eq_false (eq_false (by omega))]
        dsimp only
        have hsub : 2 * ℓ - V.card + ((toOrderType b).2.1 r).val - (2 * ℓ - V.card) =
            ((toOrderType b).2.1 r).val := by omega
        have hveq : (vEmb ⟨2 * ℓ - V.card + ((toOrderType b).2.1 r).val - (2 * ℓ - V.card),
            by omega⟩).val = (b r).val := by
          have := orderEmbOfFin_toOrderType b r
          have hfin : (⟨2 * ℓ - V.card + ((toOrderType b).2.1 r).val - (2 * ℓ - V.card),
              by omega⟩ : Fin V.card) = (toOrderType b).2.1 r := Fin.ext hsub
          rw [hfin]
          exact congrArg Fin.val this
        omega
      change hEmb ⟨m + 2 * ℓ + (b r).val, _⟩ =
        hEmb (tFun ⟨2 * ℓ - V.card + ((toOrderType b).2.1 r).val, _⟩)
      rw [harg]
  refine ⟨φ, ψ, ?_⟩
  intro a₁ a₂ b₁ b₂ ha hb
  rw [hval a₁ b₁, hval a₂ b₂, toOrderType_eq_of_sameOrderType ha,
    toOrderType_eq_of_sameOrderType hb]

/-- Specialization of Lemma 2.1 at `ℓ = 1` (standard 2-dimensional bipartite Ramsey): every
coloring `f : Fin N → Fin N → K` admits `φ ψ : Fin m ↪o Fin N` on which `f (φ i) (ψ j)` is
constant. -/
theorem bipartite_ramsey_one {K : Type*} [Finite K] (m : ℕ) {N : ℕ}
    (hN : bipartiteRamseyNumber K 1 m ≤ N) (f : Fin N → Fin N → K) :
    ∃ (k : K) (φ ψ : Fin m ↪o Fin N), ∀ i j : Fin m, f (φ i) (ψ j) = k := by
  obtain ⟨φ, ψ, h⟩ := bipartite_ramsey 1 m hN (fun a b => f (a 0) (b 0))
  by_cases hm : 0 < m
  · let i0 : Fin m := ⟨0, hm⟩
    refine ⟨f (φ i0) (ψ i0), φ, ψ, ?_⟩
    intro i j
    have hi : SameOrderType (fun _ : Fin 1 => i) (fun _ : Fin 1 => i0) := by
      intro s t; simp
    have hj : SameOrderType (fun _ : Fin 1 => j) (fun _ : Fin 1 => i0) := by
      intro s t; simp
    simpa [Function.comp] using h (fun _ => i) (fun _ => i0) (fun _ => j) (fun _ => i0) hi hj
  · have hm0 : m = 0 := by omega
    subst hm0
    have hK : Nonempty K := by
      by_cases hN0 : 0 < N
      · exact ⟨f ⟨0, hN0⟩ ⟨0, hN0⟩⟩
      · have hN0' : N = 0 := by omega
        subst hN0'
        have hprop := hypergraphRamseyProp_iff.2 hN
        let c : {t : Finset (Fin 0) // #t = 2 * 1} → (OrderType 1 × OrderType 1 → K) :=
          fun t => absurd t.property (by
            have h0 : #t.val = 0 := Nat.eq_zero_of_le_zero (by simpa using card_le_univ t.val)
            omega)
        obtain ⟨g, _, _, _⟩ := hprop c
        let ot1 : OrderType 1 := ⟨⟨1, by decide⟩, fun _ => ⟨0, by decide⟩,
          fun x => ⟨0, Subsingleton.elim _ _⟩⟩
        exact ⟨g (ot1, ot1)⟩
    exact ⟨Classical.arbitrary K, φ, ψ, fun i => Fin.elim0 i⟩

end BipartiteRamsey

section GravierDichotomy

/-- Quantitative Gravier threshold `2 ^ R_4(N + 1)` from Lemma 2.2. -/
noncomputable def gravierBound (N : ℕ) : ℕ :=
  2 ^ ramseyGraph 4 (N + 1)

private theorem gravier_step {α β : Type*} [DecidableEq α]
    (A : Finset α) (R : α → β → Prop)
    (hfib : ∀ a₁ ∈ A, ∀ a₂ ∈ A, (∀ b : β, R a₁ b ↔ R a₂ b) → a₁ = a₂)
    {B : Finset α} (hBA : B ⊆ A) (hB : 2 ≤ B.card) :
    ∃ (a : α) (b : β) (B' : Finset α),
      a ∈ B ∧ B' ⊆ B ∧ B.card ≤ 2 * B'.card ∧ ∀ x ∈ B', R x b ↔ ¬ R a b := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < B.card)
  have hsep : ∃ b : β, ¬ (R x b ↔ R y b) := by
    by_contra hall
    push Not at hall
    exact hxy (hfib x (hBA hx) y (hBA hy) hall)
  obtain ⟨b, hb⟩ := hsep
  let Bpos : Finset α := B.filter (fun z => R z b)
  let Bneg : Finset α := B.filter (fun z => ¬ R z b)
  have hsum : Bpos.card + Bneg.card = B.card := by
    have hdisj : Disjoint Bpos Bneg := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (mem_filter.1 hz2).2 (mem_filter.1 hz1).2
    have hunion : Bpos ∪ Bneg = B := by
      ext z
      simp only [Bpos, Bneg, mem_union, mem_filter]
      tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  have hpos_ne : Bpos.Nonempty := by
    by_cases hxb : R x b
    · exact ⟨x, mem_filter.2 ⟨hx, hxb⟩⟩
    · have hyb : R y b := by tauto
      exact ⟨y, mem_filter.2 ⟨hy, hyb⟩⟩
  have hneg_ne : Bneg.Nonempty := by
    by_cases hxb : R x b
    · have hyb : ¬ R y b := by tauto
      exact ⟨y, mem_filter.2 ⟨hy, hyb⟩⟩
    · exact ⟨x, mem_filter.2 ⟨hx, hxb⟩⟩
  by_cases hle : Bneg.card ≤ Bpos.card
  · obtain ⟨a, ha⟩ := hneg_ne
    have haB : a ∈ B := (mem_filter.1 ha).1
    have haR : ¬ R a b := (mem_filter.1 ha).2
    refine ⟨a, b, Bpos, haB, filter_subset _ B, by omega, ?_⟩
    intro z hz
    have hzR : R z b := (mem_filter.1 hz).2
    tauto
  · obtain ⟨a, ha⟩ := hpos_ne
    have haB : a ∈ B := (mem_filter.1 ha).1
    have haR : R a b := (mem_filter.1 ha).2
    refine ⟨a, b, Bneg, haB, filter_subset _ B, by omega, ?_⟩
    intro z hz
    have hzR : ¬ R z b := (mem_filter.1 hz).2
    tauto

private theorem gravier_extract {α β : Type*} [DecidableEq α]
    (A : Finset α) (R : α → β → Prop)
    (hfib : ∀ a₁ ∈ A, ∀ a₂ ∈ A, (∀ b : β, R a₁ b ↔ R a₂ b) → a₁ = a₂) :
    ∀ n : ℕ, ∀ B : Finset α, B ⊆ A → 2 ^ n ≤ B.card →
      ∃ (a : Fin n → α) (b : Fin n → β),
        (∀ r, a r ∈ B) ∧ ∀ r s : Fin n, r < s → (R (a s) (b r) ↔ ¬ R (a r) (b r)) := by
  intro n
  induction n with
  | zero =>
    intro B _ _
    exact ⟨Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
  | succ n ih =>
    intro B hBA hB
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    have hpow_succ : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
    have hB2 : 2 ≤ B.card := by omega
    obtain ⟨a₀, b₀, B', ha₀, hB'B, hcard', hstep'⟩ := gravier_step A R hfib hBA hB2
    have hB'card : 2 ^ n ≤ B'.card := by omega
    obtain ⟨a', b', ha', hrec⟩ := ih B' (hB'B.trans hBA) hB'card
    refine ⟨Fin.cons a₀ a', Fin.cons b₀ b', ?_, ?_⟩
    · intro r
      refine Fin.cases ?_ ?_ r
      · simpa using ha₀
      · intro r'
        simpa using hB'B (ha' r')
    · intro r s
      refine Fin.cases ?_ ?_ r
      · refine Fin.cases ?_ ?_ s
        · intro hrs; exact absurd hrs (lt_irrefl 0)
        · intro s' _
          simpa using hstep' (a' s') (ha' s')
      · intro r'
        refine Fin.cases ?_ ?_ s
        · intro hrs; exact absurd hrs (by simp)
        · intro s' hrs
          have hrs' : r' < s' := by simpa using hrs
          simpa using hrec r' s' hrs'

/-- **Lemma 2.2 (Quantitative Finite Gravier Dichotomy).**
Whenever `A` is a finite set of size at least `2 ^ R_4(N + 1)` whose fibers under `R : α → β → Prop`
are pairwise distinct, there exist `a : Fin N → α` in `A` and `b : Fin N → β` realizing one of
the four canonical patterns `=`, `≠`, `≤`, `>`. -/
theorem gravier_dichotomy {α β : Type*} [DecidableEq α] (N : ℕ)
    (A : Finset α) (R : α → β → Prop)
    (hcard : gravierBound N ≤ A.card)
    (hfib : ∀ a₁ ∈ A, ∀ a₂ ∈ A, (∀ b : β, R a₁ b ↔ R a₂ b) → a₁ = a₂) :
    ∃ (a : Fin N → α) (b : Fin N → β), (∀ i, a i ∈ A) ∧
      ((∀ i j : Fin N, R (a i) (b j) ↔ i = j) ∨
       (∀ i j : Fin N, R (a i) (b j) ↔ i ≠ j) ∨
       (∀ i j : Fin N, R (a i) (b j) ↔ i ≤ j) ∨
       (∀ i j : Fin N, R (a i) (b j) ↔ j < i)) := by
  classical
  let T : ℕ := ramseyGraph 4 (N + 1)
  obtain ⟨a, b, ha, hstep⟩ := gravier_extract A R hfib T A Subset.rfl hcard
  let χ : Fin T → Fin T → Fin 4 := fun r s =>
    ⟨(if R (a r) (b r) then 2 else 0) + (if R (a r) (b s) then 1 else 0), by split_ifs <;> omega⟩
  obtain ⟨k, e, he⟩ := ramseyGraph_ordered (le_refl T) χ
  let a' : Fin N → α := fun i => a (e i.castSucc)
  let b' : Fin N → β := fun j => b (e j.castSucc)
  have hdiag : ∀ i : Fin N, (if R (a' i) (b' i) then 2 else 0) +
      (if R (a' i) (b (e (Fin.last N))) then 1 else 0) = k.val := fun i =>
    congrArg Fin.val (he i.castSucc (Fin.last N) (Fin.castSucc_lt_last i))
  have hlt : ∀ i j : Fin N, i < j → (if R (a' i) (b' i) then 2 else 0) +
      (if R (a' i) (b' j) then 1 else 0) = k.val := fun i j hij =>
    congrArg Fin.val (he i.castSucc j.castSucc (by simpa using hij))
  have hgt : ∀ i j : Fin N, j < i → (R (a' i) (b' j) ↔ ¬ R (a' j) (b' j)) := fun i j hji =>
    hstep (e j.castSucc) (e i.castSucc) (e.strictMono (by simpa using hji))
  have hdiag_iff : ∀ i : Fin N, R (a' i) (b' i) ↔ 2 ≤ k.val := by
    intro i
    have h1 := hdiag i
    constructor
    · intro h; split_ifs at h1 <;> omega
    · intro h; by_contra h'; split_ifs at h1 <;> omega
  have hlt_iff : ∀ i j : Fin N, i < j → (R (a' i) (b' j) ↔ k.val % 2 = 1) := by
    intro i j hij
    have h1 := hlt i j hij
    constructor
    · intro h; split_ifs at h1 <;> omega
    · intro h; by_contra h'; split_ifs at h1 <;> omega
  have hgt_iff : ∀ i j : Fin N, j < i → (R (a' i) (b' j) ↔ ¬ 2 ≤ k.val) := by
    intro i j hji
    rw [hgt i j hji, hdiag_iff j]
  refine ⟨a', b', fun i => ha (e i.castSucc), ?_⟩
  have hcases : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by
    have := k.isLt; omega
  rcases hcases with hk0 | hk1 | hk2 | hk3
  · right; right; right
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hlt_iff i j hij, hk0]; exact ⟨by omega, fun h => absurd h (not_lt.mpr (le_of_lt hij))⟩
    · rw [hdiag_iff i, hk0]; exact ⟨by omega, fun h => absurd h (lt_irrefl i)⟩
    · rw [hgt_iff i j hji, hk0]; exact ⟨fun _ => hji, fun _ => by omega⟩
  · right; left
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hlt_iff i j hij, hk1]; exact ⟨fun _ => ne_of_lt hij, fun _ => by omega⟩
    · rw [hdiag_iff i, hk1]; exact ⟨by omega, fun h => absurd rfl h⟩
    · rw [hgt_iff i j hji, hk1]; exact ⟨fun _ => ne_of_gt hji, fun _ => by omega⟩
  · left
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hlt_iff i j hij, hk2]; exact ⟨by omega, fun h => absurd h (ne_of_lt hij)⟩
    · rw [hdiag_iff i, hk2]; exact ⟨fun _ => rfl, fun _ => by omega⟩
    · rw [hgt_iff i j hji, hk2]; exact ⟨by omega, fun h => absurd h (ne_of_gt hji)⟩
  · right; right; left
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hlt_iff i j hij, hk3]; exact ⟨fun _ => le_of_lt hij, fun _ => by omega⟩
    · rw [hdiag_iff i, hk3]; exact ⟨fun _ => le_rfl, fun _ => by omega⟩
    · rw [hgt_iff i j hji, hk3]; exact ⟨by omega, fun h => absurd h (not_le.mpr hji)⟩

end GravierDichotomy

end MS2601Conj16
