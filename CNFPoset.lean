module

public import Defs
public import Ramsey
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# CNFPoset: Single-Threshold Equality-Free 2-Level CNF Poset and Biclique Bounds

Formalization of Section 3 (single-threshold equality-free 2-level CNF poset and biclique bounds):
- Explicit finite constants `Params` (`L`, `M_neq`, `N₀`, `Q₀`, `K`, `M_max`, `L_θ`, `d`).
- Lemma 3.1 (`no_halfGraph_tuple`, `no_coMatching_tuple`, `no_triangular_discrepancy`).
- Equality-free 2-level positive CNF `thetaSet`, `k`-realizability `RealK`, family `SFamily`.
- Lemma 3.2 (`no_theta_offdiag_ladder`, `theta_chain_length_le`, `univ_mem_SFamily_of_realK`).
- Corollary 3.3 (`S_grav`, `gravier_matching_SFamily`).
- Lemma 3.4 (`family_lemma`: single-threshold biclique bound).
- Corollary 3.5 (`I_min_free`, `H_cov_free`, `E_res_free`, `E_res_offdiag_colorable`, `J_max_free`).
-/

open Finset

namespace MS2601Conj16

/-- `G` contains an induced irreflexive clique of order `c`: vertices `v : Fin c → V` such that
`G.Adj (v i) (v j) ↔ i ≠ j` for all `i, j : Fin c`. -/
def HasIrreflClique {V : Type*} (G : PRGraph V) (c : ℕ) : Prop :=
  ∃ v : Fin c → V, ∀ i j : Fin c, G.Adj (v i) (v j) ↔ i ≠ j

/-- Every reflexive graph excludes `K_1^irrefl`. -/
theorem not_hasIrreflClique_one_of_isReflexive {V : Type*} {G : PRGraph V}
    (h : G.IsReflexive) : ¬ HasIrreflClique G 1 := by
  rintro ⟨v, hv⟩
  exact (hv 0 0).mp (h (v 0)) rfl

/-- Monotonicity of `HasSemiInducedHalfGraph` in `t`. -/
theorem HasSemiInducedHalfGraph.mono {V : Type*} {G : PRGraph V} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : HasSemiInducedHalfGraph G t₂) : HasSemiInducedHalfGraph G t₁ := by
  rcases h with ⟨a, b, ha, hb, hdisj, hadj⟩
  refine ⟨a ∘ Fin.castLE hle, b ∘ Fin.castLE hle,
    ha.comp (Fin.castLE_injective hle), hb.comp (Fin.castLE_injective hle),
    fun i j => hdisj _ _, fun i j => ?_⟩
  exact (hadj (Fin.castLE hle i) (Fin.castLE hle j)).trans Iff.rfl

/-- Monotonicity of `HasSemiInducedCoMatching` in `t`. -/
theorem HasSemiInducedCoMatching.mono {V : Type*} {G : PRGraph V} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (h : HasSemiInducedCoMatching G t₂) : HasSemiInducedCoMatching G t₁ := by
  rcases h with ⟨a, b, ha, hb, hdisj, hadj⟩
  refine ⟨a ∘ Fin.castLE hle, b ∘ Fin.castLE hle,
    ha.comp (Fin.castLE_injective hle), hb.comp (Fin.castLE_injective hle),
    fun i j => hdisj _ _, fun i j => ?_⟩
  simpa [Fin.ext_iff] using hadj (Fin.castLE hle i) (Fin.castLE hle j)

/-- Explicit structural parameters `(t₀, c₀)` (`t₀, c₀ ≥ 1`) for a semi-ladder-free,
irreflexive-clique-free graph class. -/
structure Params where
  t₀ : ℕ
  c₀ : ℕ
  ht₀ : 1 ≤ t₀
  hc₀ : 1 ≤ c₀

namespace Params

variable (P : Params)

def L : ℕ := 3 * P.t₀ - 1
def M_neq : ℕ := 2 * P.t₀ + P.c₀ - 2
noncomputable def N₀ : ℕ := ramseyGraph 2 (max (P.L + 1) P.M_neq)
noncomputable def Q₀ : ℕ := ramseyGraph (P.L - 1) (P.L + 1) - 1
noncomputable def K : ℕ := P.Q₀ * (P.L - 1)
noncomputable def M_max : ℕ := (P.Q₀ - 1) * (P.L - 1)
noncomputable def L_θ : ℕ := ramseyGraph P.Q₀ (ramseyGraph (P.L - 1) (2 * P.L))
noncomputable def d : ℕ := P.L_θ - 1

/-- Parameter index type `Fin Q₀ × Fin (L - 1)` for `θ(y; z)`. -/
abbrev Idx : Type := Fin P.Q₀ × Fin (P.L - 1)

/-- Canonical equivalence `Fin K ≃ Fin Q₀ × Fin (L - 1)`. -/
noncomputable def idxEquiv : Fin P.K ≃ P.Idx :=
  finProdFinEquiv.symm

/-- `G` is `(H_{t₀}, M̄_{t₀}, K_{c₀}^irrefl)`-free. -/
def IsForbiddenFree {V : Type*} (G : PRGraph V) : Prop :=
  ¬ HasSemiInducedHalfGraph G P.t₀ ∧ ¬ HasSemiInducedCoMatching G P.t₀ ∧ ¬ HasIrreflClique G P.c₀

theorem two_le_L : 2 ≤ P.L := by
  have := P.ht₀; simp only [L]; omega

theorem one_le_M_neq : 1 ≤ P.M_neq := by
  have := P.ht₀; have := P.hc₀; simp only [M_neq]; omega

theorem max_le_N₀ : max (P.L + 1) P.M_neq ≤ P.N₀ :=
  le_ramseyGraph (by omega)

theorem L_add_one_le_N₀ : P.L + 1 ≤ P.N₀ :=
  (le_max_left _ _).trans P.max_le_N₀

theorem M_neq_le_N₀ : P.M_neq ≤ P.N₀ :=
  (le_max_right _ _).trans P.max_le_N₀

theorem two_le_Q₀ : 2 ≤ P.Q₀ := by
  have hL := P.two_le_L
  have h1 : P.L + 1 ≤ ramseyGraph (P.L - 1) (P.L + 1) := le_ramseyGraph (by omega)
  simp only [Q₀]; omega

theorem Q₀_add_one_eq : P.Q₀ + 1 = ramseyGraph (P.L - 1) (P.L + 1) := by
  have hL := P.two_le_L
  have h1 : P.L + 1 ≤ ramseyGraph (P.L - 1) (P.L + 1) := le_ramseyGraph (by omega)
  simp only [Q₀]; omega

theorem two_le_K : 2 ≤ P.K := by
  have hL := P.two_le_L; have hQ := P.two_le_Q₀
  simp only [K]
  calc 2 = 2 * 1 := by omega
    _ ≤ P.Q₀ * (P.L - 1) := Nat.mul_le_mul hQ (by omega)

theorem one_le_M_max : 1 ≤ P.M_max := by
  have hL := P.two_le_L; have hQ := P.two_le_Q₀
  simp only [M_max]
  calc 1 = 1 * 1 := by omega
    _ ≤ (P.Q₀ - 1) * (P.L - 1) := Nat.mul_le_mul (by omega) (by omega)

theorem two_mul_L_le_L_θ : 2 * P.L ≤ P.L_θ := by
  have hL := P.two_le_L; have hQ := P.two_le_Q₀
  have h1 : 2 * P.L ≤ ramseyGraph (P.L - 1) (2 * P.L) := le_ramseyGraph (by omega)
  have h2 : ramseyGraph (P.L - 1) (2 * P.L) ≤ P.L_θ := le_ramseyGraph (by omega)
  omega

theorem four_le_L_θ : 4 ≤ P.L_θ := by
  have := P.two_le_L; have := P.two_mul_L_le_L_θ; omega

theorem three_le_d : 3 ≤ P.d := by
  have := P.four_le_L_θ; simp only [d]; omega

theorem L_lt_L_θ : P.L < P.L_θ := by
  have := P.two_le_L; have := P.two_mul_L_le_L_θ; omega

/-- Equality-free 2-level positive CNF subset `θ(G; z) ⊆ Fin n`. -/
noncomputable def thetaSet {n : ℕ} (G : PRGraph (Fin n)) (z : P.Idx → Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun y => ∀ r : Fin P.Q₀, ∃ i : Fin (P.L - 1), G.Adj (z (r, i)) y)

@[simp]
theorem mem_thetaSet {n : ℕ} (G : PRGraph (Fin n)) (z : P.Idx → Fin n) (y : Fin n) :
    y ∈ P.thetaSet G z ↔ ∀ r : Fin P.Q₀, ∃ i : Fin (P.L - 1), G.Adj (z (r, i)) y := by
  classical
  simp [thetaSet]

/-- Closed/open neighborhood of `u` in `G` as a `Finset`. -/
noncomputable def nbrs {n : ℕ} (G : PRGraph (Fin n)) (u : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun w => G.Adj u w)

@[simp]
theorem mem_nbrs {n : ℕ} (G : PRGraph (Fin n)) (u w : Fin n) :
    w ∈ nbrs G u ↔ G.Adj u w := by
  classical
  simp [nbrs]

/-- `k`-realizability `Real_k(X)` in `G`: `X` is nonempty, and for every `Y` with
`1 ≤ |Y| ≤ k`, at least `k` vertices of `G` match `X` on `Y`. -/
def RealK {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) (X : Finset (Fin n)) : Prop :=
  X.Nonempty ∧
    ∀ Y : Finset (Fin n), 1 ≤ Y.card → Y.card ≤ k →
      k ≤ (by classical exact (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X)).card)

theorem RealK.mono {n : ℕ} {G : PRGraph (Fin n)} {k k' : ℕ} {X : Finset (Fin n)}
    (hk : k' ≤ k) (h : RealK G k X) : RealK G k' X := by
  refine ⟨h.1, fun Y hY1 hYk' => le_trans hk (h.2 Y hY1 (hYk'.trans hk))⟩

/-- The `k`-realizable `θ`-definable family `S^(k)(G)`. -/
def SFamily {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) : Set (Finset (Fin n)) :=
  {X | RealK G k X ∧ ∃ z : P.Idx → Fin n, P.thetaSet G z = X}

theorem SFamily.mono {n : ℕ} {G : PRGraph (Fin n)} {k k' : ℕ} (hk : k' ≤ k) :
    P.SFamily G k ⊆ P.SFamily G k' :=
  fun _ h => ⟨h.1.mono hk, h.2⟩

/-! ## Lemma 3.1: Arbitrary-Tuple Ladder, Non-Equality, and Triangular Discrepancy Bounds -/

/-- Greedy independent set extraction in a finite graph of maximum degree at most `Δ`:
every `J` admits an `R`-independent subset `I ⊆ J` with `|J| ≤ (Δ + 1) * |I|`. -/
private theorem exists_indep_of_maxDeg_le {α : Type*} [DecidableEq α]
    (J : Finset α) (R : α → α → Prop) [DecidableRel R] (Δ : ℕ)
    (hsym : ∀ x y, R x y → R y x) (hirr : ∀ x, ¬ R x x)
    (hdeg : ∀ x ∈ J, (J.filter (fun y => R x y)).card ≤ Δ) :
    ∃ I ⊆ J, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) ∧ J.card ≤ (Δ + 1) * I.card := by
  induction hn : J.card using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    by_cases hJ : J = ∅
    · subst hJ
      simp only [card_empty] at hn
      subst hn
      exact ⟨∅, Subset.rfl, by simp, by simp⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hJ
      let J' : Finset α := (J.erase x).filter (fun y => ¬ R x y)
      have hJ'sub : J' ⊆ J := fun y hy => mem_of_mem_erase (mem_filter.mp hy).1
      have hxJ' : x ∉ J' := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      have hJ'lt : J'.card < n := by
        rw [← hn]
        calc J'.card ≤ (J.erase x).card := card_le_card (filter_subset _ _)
          _ < J.card := card_erase_lt_of_mem hx
      have hdeg' : ∀ u ∈ J', (J'.filter (fun y => R u y)).card ≤ Δ := by
        intro u hu
        calc (J'.filter (fun y => R u y)).card
            ≤ (J.filter (fun y => R u y)).card := card_le_card (filter_subset_filter _ hJ'sub)
          _ ≤ Δ := hdeg u (hJ'sub hu)
      obtain ⟨I', hI'sub, hI'ind, hI'card⟩ := ih J'.card hJ'lt J' hdeg' rfl
      refine ⟨insert x I', insert_subset_iff.mpr ⟨hx, hI'sub.trans hJ'sub⟩, ?_, ?_⟩
      · intro a ha b hb
        rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
        · rw [ha', hb']; exact hirr x
        · rw [ha']; exact (mem_filter.mp (hI'sub hb')).2
        · rw [hb']; intro hba
          exact (mem_filter.mp (hI'sub ha')).2 (hsym _ _ hba)
        · exact hI'ind a ha' b hb'
      · have hxI' : x ∉ I' := fun h => hxJ' (hI'sub h)
        have hcover : J ⊆ insert x (J' ∪ J.filter (fun y => R x y)) := by
          intro y hy
          by_cases hyx : y = x
          · exact mem_insert.mpr (Or.inl hyx)
          · apply mem_insert_of_mem
            by_cases hxy : R x y
            · exact mem_union_right _ (mem_filter.mpr ⟨hy, hxy⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hy⟩, hxy⟩)
        have hJle : J.card ≤ 1 + J'.card + (J.filter (fun y => R x y)).card := by
          calc J.card ≤ (insert x (J' ∪ J.filter (fun y => R x y))).card := card_le_card hcover
            _ ≤ (J' ∪ J.filter (fun y => R x y)).card + 1 := card_insert_le _ _
            _ ≤ J'.card + (J.filter (fun y => R x y)).card + 1 := by
                have := card_union_le J' (J.filter (fun y => R x y)); omega
            _ = 1 + J'.card + (J.filter (fun y => R x y)).card := by omega
        have hdx := hdeg x hx
        rw [← hn, card_insert_of_notMem hxI', Nat.mul_add, Nat.mul_one]
        omega

/-- **Lemma 3.1(1):** No arbitrary `L`-tuple forms a half-graph pattern. -/
theorem no_halfGraph_tuple {V : Type*} {G : PRGraph V} (hG : P.IsForbiddenFree G)
    (a b : Fin P.L → V) : ¬ (∀ i j : Fin P.L, G.Adj (a i) (b j) ↔ i ≤ j) := by
  classical
  intro h
  have ha : Function.Injective a := by
    intro i i' hii'
    apply le_antisymm
    · exact (h i i').mp (hii' ▸ (h i' i').mpr le_rfl)
    · exact (h i' i).mp (hii' ▸ (h i i).mpr le_rfl)
  have hb : Function.Injective b := by
    intro j j' hjj'
    apply le_antisymm
    · exact (h j j').mp (hjj' ▸ (h j j).mpr le_rfl)
    · exact (h j' j).mp (hjj' ▸ (h j' j').mpr le_rfl)
  have hdiag_uniq : ∀ i i' : Fin P.L, a i = b i → a i' = b i' → i = i' := by
    intro i i' hi hi'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hadj : G.Adj (a i) (b i') := (h i i').mpr (le_of_lt hlt)
      rw [hi, ← hi'] at hadj
      have hle : i' ≤ i := (h i' i).mp (G.symm hadj)
      exact not_lt_of_ge hle hlt
    · have hadj : G.Adj (a i') (b i) := (h i' i).mpr (le_of_lt hgt)
      rw [hi', ← hi] at hadj
      have hle : i ≤ i' := (h i i').mp (G.symm hadj)
      exact not_lt_of_ge hle hgt
  let I_eq : Finset (Fin P.L) := Finset.univ.filter (fun i => a i = b i)
  let J : Finset (Fin P.L) := Finset.univ.filter (fun i => a i ≠ b i)
  have hIeq : I_eq.card ≤ 1 := Finset.card_le_one.mpr fun i hi i' hi' =>
    hdiag_uniq i i' (mem_filter.mp hi).2 (mem_filter.mp hi').2
  have hJcard : 3 * P.t₀ - 2 ≤ J.card := by
    have hdisj : Disjoint J I_eq := disjoint_left.mpr fun i hi1 hi2 =>
      (mem_filter.mp hi1).2 (mem_filter.mp hi2).2
    have hunion : J ∪ I_eq = Finset.univ := by
      ext i; simp only [J, I_eq, mem_union, mem_filter, mem_univ, true_and]; tauto
    have hsum : J.card + I_eq.card = P.L := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have hL : P.L = 3 * P.t₀ - 1 := rfl
    have ht₀ := P.ht₀
    omega
  let R : Fin P.L → Fin P.L → Prop := fun i j => i ≠ j ∧ (a i = b j ∨ a j = b i)
  have hdeg : ∀ i ∈ J, (J.filter (fun j => R i j)).card ≤ 2 := by
    intro i _
    have hsub : J.filter (fun j => R i j) ⊆
        Finset.univ.filter (fun j => a i = b j) ∪ Finset.univ.filter (fun j => a j = b i) := by
      intro j hj
      rcases (mem_filter.mp hj).2.2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ j, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ j, h2⟩)
    have h1 : (Finset.univ.filter (fun j => a i = b j)).card ≤ 1 :=
      Finset.card_le_one.mpr fun j hj j' hj' => hb ((mem_filter.mp hj).2.symm.trans (mem_filter.mp hj').2)
    have h2 : (Finset.univ.filter (fun j => a j = b i)).card ≤ 1 :=
      Finset.card_le_one.mpr fun j hj j' hj' => ha ((mem_filter.mp hj).2.trans (mem_filter.mp hj').2.symm)
    calc (J.filter (fun j => R i j)).card
        ≤ (Finset.univ.filter (fun j => a i = b j) ∪ Finset.univ.filter (fun j => a j = b i)).card :=
          card_le_card hsub
      _ ≤ (Finset.univ.filter (fun j => a i = b j)).card +
          (Finset.univ.filter (fun j => a j = b i)).card := card_union_le _ _
      _ ≤ 2 := by omega
  obtain ⟨I, hIJ, hIind, hIcard⟩ := exists_indep_of_maxDeg_le J R 2
    (fun _ _ ⟨hne, hor⟩ => ⟨hne.symm, hor.symm⟩) (fun _ ⟨hne, _⟩ => hne rfl) hdeg
  have htle : P.t₀ ≤ I.card := by
    have ht₀ := P.ht₀
    omega
  let e : Fin P.t₀ ↪o Fin P.L :=
    (Fin.castLEOrderEmb htle).trans (I.orderEmbOfFin rfl)
  have he_mem : ∀ p : Fin P.t₀, e p ∈ I := fun p => Finset.orderEmbOfFin_mem I rfl _
  apply hG.1
  refine ⟨a ∘ e, b ∘ e, ha.comp e.injective, hb.comp e.injective, ?_, ?_⟩
  · intro p q hpq
    dsimp only [Function.comp_apply] at hpq
    by_cases hpeq : e p = e q
    · exact (mem_filter.mp (hIJ (he_mem q))).2 (hpeq ▸ hpq)
    · exact hIind (e p) (he_mem p) (e q) (he_mem q) ⟨hpeq, Or.inl hpq⟩
  · intro p q
    exact (h (e p) (e q)).trans e.le_iff_le

/-- **Lemma 3.1(2):** No arbitrary `M_neq`-tuple forms a co-matching pattern. -/
theorem no_coMatching_tuple {V : Type*} {G : PRGraph V} (hG : P.IsForbiddenFree G)
    (u v : Fin P.M_neq → V) : ¬ (∀ i j : Fin P.M_neq, G.Adj (u i) (v j) ↔ i ≠ j) := by
  classical
  intro h
  have hu : Function.Injective u := by
    intro i i' hii'
    by_contra hne
    have : G.Adj (u i') (v i') := hii' ▸ (h i i').mpr hne
    exact (h i' i').mp this rfl
  have hv : Function.Injective v := by
    intro j j' hjj'
    by_contra hne
    have : G.Adj (u j') (v j') := hjj' ▸ (h j' j).mpr (Ne.symm hne)
    exact (h j' j').mp this rfl
  let I_eq : Finset (Fin P.M_neq) := Finset.univ.filter (fun i => u i = v i)
  let J : Finset (Fin P.M_neq) := Finset.univ.filter (fun i => u i ≠ v i)
  have hIeq : I_eq.card ≤ P.c₀ - 1 := by
    by_contra hgt
    have hc : P.c₀ ≤ I_eq.card := by have := P.hc₀; omega
    let e : Fin P.c₀ ↪o Fin P.M_neq :=
      (Fin.castLEOrderEmb hc).trans (I_eq.orderEmbOfFin rfl)
    apply hG.2.2
    refine ⟨u ∘ e, fun p q => ?_⟩
    have heq : u (e q) = v (e q) := (mem_filter.mp (Finset.orderEmbOfFin_mem I_eq rfl _)).2
    change G.Adj (u (e p)) (u (e q)) ↔ p ≠ q
    rw [heq, h (e p) (e q)]
    exact e.injective.ne_iff
  have hJcard : 2 * P.t₀ - 1 ≤ J.card := by
    have hdisj : Disjoint J I_eq := disjoint_left.mpr fun i hi1 hi2 =>
      (mem_filter.mp hi1).2 (mem_filter.mp hi2).2
    have hunion : J ∪ I_eq = Finset.univ := by
      ext i; simp only [J, I_eq, mem_union, mem_filter, mem_univ, true_and]; tauto
    have hsum : J.card + I_eq.card = P.M_neq := by
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    have hM : P.M_neq = 2 * P.t₀ + P.c₀ - 2 := rfl
    have ht₀ := P.ht₀; have hc₀ := P.hc₀
    omega
  let R : Fin P.M_neq → Fin P.M_neq → Prop := fun i j => i ≠ j ∧ (u i = v j ∨ u j = v i)
  have hdeg : ∀ i ∈ J, (J.filter (fun j => R i j)).card ≤ 1 := by
    intro i _
    refine Finset.card_le_one.mpr fun j hj k hk => ?_
    by_contra hjk
    rcases (mem_filter.mp hj).2.2 with hj1 | hj2 <;> rcases (mem_filter.mp hk).2.2 with hk1 | hk2
    · exact hjk (hv (hj1.symm.trans hk1))
    · have hadj : G.Adj (u k) (v j) := (h k j).mpr (Ne.symm hjk)
      rw [hk2, ← hj1] at hadj
      exact (h i i).mp (G.symm hadj) rfl
    · have hadj : G.Adj (u j) (v k) := (h j k).mpr hjk
      rw [hj2, ← hk1] at hadj
      exact (h i i).mp (G.symm hadj) rfl
    · exact hjk (hu (hj2.trans hk2.symm))
  obtain ⟨I, hIJ, hIind, hIcard⟩ := exists_indep_of_maxDeg_le J R 1
    (fun _ _ ⟨hne, hor⟩ => ⟨hne.symm, hor.symm⟩) (fun _ ⟨hne, _⟩ => hne rfl) hdeg
  have htle : P.t₀ ≤ I.card := by
    have ht₀ := P.ht₀
    omega
  let e : Fin P.t₀ ↪o Fin P.M_neq :=
    (Fin.castLEOrderEmb htle).trans (I.orderEmbOfFin rfl)
  have he_mem : ∀ p : Fin P.t₀, e p ∈ I := fun p => Finset.orderEmbOfFin_mem I rfl _
  apply hG.2.1
  refine ⟨u ∘ e, v ∘ e, hu.comp e.injective, hv.comp e.injective, ?_, ?_⟩
  · intro p q hpq
    dsimp only [Function.comp_apply] at hpq
    by_cases hpeq : e p = e q
    · exact (mem_filter.mp (hIJ (he_mem q))).2 (hpeq ▸ hpq)
    · exact hIind (e p) (he_mem p) (e q) (he_mem q) ⟨hpeq, Or.inl hpq⟩
  · intro p q
    exact (h (e p) (e q)).trans e.injective.ne_iff

/-- **Lemma 3.1(3):** No `N₀`-tuple forms a triangular discrepancy pattern. -/
theorem no_triangular_discrepancy {V : Type*} {G : PRGraph V} (hG : P.IsForbiddenFree G)
    (u v : Fin P.N₀ → V) :
    ¬ ((∀ i : Fin P.N₀, ¬ G.Adj (u i) (v i)) ∧
       (∀ i j : Fin P.N₀, i < j → G.Adj (u j) (v i))) := by
  classical
  rintro ⟨hdiag, hlow⟩
  let m : ℕ := max (P.L + 1) P.M_neq
  let χ : Fin P.N₀ → Fin P.N₀ → Fin 2 := fun i j => if G.Adj (u i) (v j) then 1 else 0
  obtain ⟨c, e, he⟩ := ramseyGraph_ordered (C := 2) (M := m) (N := P.N₀) (le_refl P.N₀) χ
  rcases c with ⟨cval, hcval⟩
  have hcases : cval = 0 ∨ cval = 1 := by omega
  rcases hcases with rfl | rfl
  · -- Color 0: `¬ G.Adj (u (e r)) (v (e s))` for all `r < s`.
    let e' : Fin (P.L + 1) ↪o Fin P.N₀ :=
      (Fin.castLEOrderEmb (le_max_left (P.L + 1) P.M_neq)).trans e
    have h0 : ∀ r s : Fin (P.L + 1), r < s → ¬ G.Adj (u (e' r)) (v (e' s)) := by
      intro r s hrs hadj
      have hχ := he (Fin.castLEOrderEmb (le_max_left (P.L + 1) P.M_neq) r)
        (Fin.castLEOrderEmb (le_max_left (P.L + 1) P.M_neq) s)
        ((Fin.castLEOrderEmb _).lt_iff_lt.mpr hrs)
      have hadj' : G.Adj (u (e (Fin.castLEOrderEmb (le_max_left (P.L + 1) P.M_neq) r)))
          (v (e (Fin.castLEOrderEmb (le_max_left (P.L + 1) P.M_neq) s))) := hadj
      simp only [χ, hadj', ↓reduceIte] at hχ
      have hval := congrArg Fin.val hχ
      simp at hval
    apply P.no_halfGraph_tuple hG (fun p : Fin P.L => v (e' p.castSucc))
      (fun q : Fin P.L => u (e' q.succ))
    intro p q
    constructor
    · intro hadj
      by_contra hnotle
      have hqp : q < p := lt_of_not_ge hnotle
      have hle : q.succ ≤ p.castSucc := by
        change q.val + 1 ≤ p.val
        have : q.val < p.val := hqp
        omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact h0 q.succ p.castSucc hlt (G.symm hadj)
      · have hadj' := G.symm hadj
        rw [heq] at hadj'
        exact hdiag (e' p.castSucc) hadj'
    · intro hpq
      have hlt : p.castSucc < q.succ := by
        change p.val < q.val + 1
        have : p.val ≤ q.val := hpq
        omega
      exact G.symm (hlow (e' p.castSucc) (e' q.succ) (e'.lt_iff_lt.mpr hlt))
  · -- Color 1: `G.Adj (u (e r)) (v (e s))` for all `r < s`.
    let e' : Fin P.M_neq ↪o Fin P.N₀ :=
      (Fin.castLEOrderEmb (le_max_right (P.L + 1) P.M_neq)).trans e
    have h1 : ∀ r s : Fin P.M_neq, r < s → G.Adj (u (e' r)) (v (e' s)) := by
      intro r s hrs
      have hχ := he (Fin.castLEOrderEmb (le_max_right (P.L + 1) P.M_neq) r)
        (Fin.castLEOrderEmb (le_max_right (P.L + 1) P.M_neq) s)
        ((Fin.castLEOrderEmb _).lt_iff_lt.mpr hrs)
      by_contra hnot
      have hnot' : ¬ G.Adj (u (e (Fin.castLEOrderEmb (le_max_right (P.L + 1) P.M_neq) r)))
          (v (e (Fin.castLEOrderEmb (le_max_right (P.L + 1) P.M_neq) s))) := hnot
      simp only [χ, hnot', ↓reduceIte] at hχ
      have hval := congrArg Fin.val hχ
      simp at hval
    apply P.no_coMatching_tuple hG (fun r => u (e' r)) (fun s => v (e' s))
    intro r s
    constructor
    · intro hadj hrseq
      exact hdiag (e' r) (hrseq ▸ hadj)
    · intro hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact h1 r s hlt
      · exact hlow (e' s) (e' r) (e'.lt_iff_lt.mpr hgt)

/-! ## Lemma 3.2 & Corollary 3.3: Off-Diagonal Ladder Index, Chain Height, Universal Set, and Gravier -/

/-- **Lemma 3.2(1) (Off-Diagonal Ladder Index):** No `L_θ`-sequence of `θ`-parameters and vertices
realizes the strict upper/lower off-diagonal pattern (regardless of diagonal). -/
theorem no_theta_offdiag_ladder {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    (z : Fin P.L_θ → P.Idx → Fin n) (y : Fin P.L_θ → Fin n) :
    ¬ ((∀ i j : Fin P.L_θ, i < j → y j ∈ P.thetaSet G (z i)) ∧
       (∀ i j : Fin P.L_θ, j < i → y j ∉ P.thetaSet G (z i))) := by
  classical
  rintro ⟨hlt, hgt⟩
  have hQ : 0 < P.Q₀ := by have := P.two_le_Q₀; omega
  have hL1 : 0 < P.L - 1 := by have := P.two_le_L; omega
  let M : ℕ := ramseyGraph (P.L - 1) (2 * P.L)
  have hfail : ∀ j i : Fin P.L_θ, j < i →
      ∃ r : Fin P.Q₀, ∀ s : Fin (P.L - 1), ¬ G.Adj (z i (r, s)) (y j) := by
    intro j i hji
    have hnot := hgt i j hji
    rw [P.mem_thetaSet] at hnot
    push Not at hnot
    exact hnot
  let χ₁ : Fin P.L_θ → Fin P.L_θ → Fin P.Q₀ := fun j i =>
    if h : j < i then Classical.choose (hfail j i h) else ⟨0, hQ⟩
  obtain ⟨rStar, e₁, he₁⟩ :=
    ramseyGraph_ordered (C := P.Q₀) (M := M) (N := P.L_θ) (le_refl P.L_θ) χ₁
  have hfail_r : ∀ u w : Fin M, u < w →
      ∀ s : Fin (P.L - 1), ¬ G.Adj (z (e₁ w) (rStar, s)) (y (e₁ u)) := by
    intro u w huw
    have hlt' : e₁ u < e₁ w := e₁.lt_iff_lt.mpr huw
    have hcol : χ₁ (e₁ u) (e₁ w) = rStar := he₁ u w huw
    simp only [χ₁, hlt', ↓reduceDIte] at hcol
    rw [← hcol]
    exact Classical.choose_spec (hfail (e₁ u) (e₁ w) hlt')
  have hsucc_r : ∀ u w : Fin M, u < w →
      ∃ s : Fin (P.L - 1), G.Adj (z (e₁ u) (rStar, s)) (y (e₁ w)) := by
    intro u w huw
    have hmem := hlt (e₁ u) (e₁ w) (e₁.lt_iff_lt.mpr huw)
    rw [P.mem_thetaSet] at hmem
    exact hmem rStar
  let χ₂ : Fin M → Fin M → Fin (P.L - 1) := fun u w =>
    if h : u < w then Classical.choose (hsucc_r u w h) else ⟨0, hL1⟩
  obtain ⟨sStar, e₂, he₂⟩ :=
    ramseyGraph_ordered (C := P.L - 1) (M := 2 * P.L) (N := M) (le_refl M) χ₂
  have hadj_up : ∀ a b : Fin (2 * P.L), a < b →
      G.Adj (z (e₁ (e₂ a)) (rStar, sStar)) (y (e₁ (e₂ b))) := by
    intro a b hab
    have huw : e₂ a < e₂ b := e₂.lt_iff_lt.mpr hab
    have hcol : χ₂ (e₂ a) (e₂ b) = sStar := he₂ a b hab
    simp only [χ₂, huw, ↓reduceDIte] at hcol
    rw [← hcol]
    exact Classical.choose_spec (hsucc_r (e₂ a) (e₂ b) huw)
  have hnotadj_dn : ∀ a b : Fin (2 * P.L), a < b →
      ¬ G.Adj (z (e₁ (e₂ b)) (rStar, sStar)) (y (e₁ (e₂ a))) :=
    fun a b hab => hfail_r (e₂ a) (e₂ b) (e₂.lt_iff_lt.mpr hab) sStar
  apply P.no_halfGraph_tuple hG
    (fun p : Fin P.L => z (e₁ (e₂ ⟨2 * p.val, by omega⟩)) (rStar, sStar))
    (fun q : Fin P.L => y (e₁ (e₂ ⟨2 * q.val + 1, by omega⟩)))
  intro p q
  constructor
  · intro hadj
    by_contra hnotle
    have hlt' : (⟨2 * q.val + 1, by omega⟩ : Fin (2 * P.L)) < ⟨2 * p.val, by omega⟩ := by
      show 2 * q.val + 1 < 2 * p.val
      have : q.val < p.val := lt_of_not_ge hnotle
      omega
    exact hnotadj_dn _ _ hlt' hadj
  · intro hpq
    have hlt' : (⟨2 * p.val, by omega⟩ : Fin (2 * P.L)) < ⟨2 * q.val + 1, by omega⟩ := by
      show 2 * p.val < 2 * q.val + 1
      have : p.val ≤ q.val := hpq
      omega
    exact hadj_up _ _ hlt'

/-- Swapped direction of Lemma 3.2(1). -/
theorem no_theta_offdiag_ladder_swapped {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    (z : Fin P.L_θ → P.Idx → Fin n) (y : Fin P.L_θ → Fin n) :
    ¬ ((∀ i j : Fin P.L_θ, j < i → y j ∈ P.thetaSet G (z i)) ∧
       (∀ i j : Fin P.L_θ, i < j → y j ∉ P.thetaSet G (z i))) := by
  rintro ⟨hgt, hlt⟩
  apply P.no_theta_offdiag_ladder hG (fun i => z i.rev) (fun j => y j.rev)
  refine ⟨fun i j hij => hgt i.rev j.rev (Fin.rev_lt_rev.mpr hij),
    fun i j hji => hlt i.rev j.rev (Fin.rev_lt_rev.mpr hji)⟩

/-- **Lemma 3.2(1) (Chain Height Bound):** Every strict inclusion chain of nonempty `θ`-definable
subsets of `Fin n` has length at most `d = L_θ - 1`. -/
theorem theta_chain_length_le {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {h : ℕ} (X : Fin h → Finset (Fin n))
    (hne : ∀ i, (X i).Nonempty)
    (htheta : ∀ i, ∃ z : P.Idx → Fin n, P.thetaSet G z = X i)
    (hstrict : ∀ i j : Fin h, i < j → X i ⊂ X j) :
    h ≤ P.d := by
  classical
  by_contra hnotle
  have hLle : P.L_θ ≤ h := by
    have := P.four_le_L_θ
    simp only [d] at hnotle
    omega
  let f : Fin P.L_θ ↪o Fin h := Fin.castLEOrderEmb hLle
  let z : Fin P.L_θ → P.Idx → Fin n := fun i => Classical.choose (htheta (f i))
  have hz : ∀ i : Fin P.L_θ, P.thetaSet G (z i) = X (f i) :=
    fun i => Classical.choose_spec (htheta (f i))
  have hex_diff : ∀ i : Fin P.L_θ, 0 < i.val →
      ∃ y : Fin n, y ∈ X (f i) ∧ y ∉ X (f ⟨i.val - 1, by omega⟩) := by
    intro i hi
    have hlt : (⟨i.val - 1, by omega⟩ : Fin P.L_θ) < i := by
      show i.val - 1 < i.val; omega
    obtain ⟨y, hy1, hy2⟩ := Finset.exists_of_ssubset (hstrict _ _ (f.lt_iff_lt.mpr hlt))
    exact ⟨y, hy1, hy2⟩
  let y : Fin P.L_θ → Fin n := fun i =>
    if hi : 0 < i.val then Classical.choose (hex_diff i hi)
    else Classical.choose (hne (f i))
  have hy_mem : ∀ i : Fin P.L_θ, y i ∈ X (f i) := by
    intro i
    by_cases hi : 0 < i.val
    · simp only [y, hi, ↓reduceDIte]
      exact (Classical.choose_spec (hex_diff i hi)).1
    · simp only [y, hi, ↓reduceDIte]
      exact Classical.choose_spec (hne (f i))
  have hy_notmem : ∀ i : Fin P.L_θ, (hi : 0 < i.val) → y i ∉ X (f ⟨i.val - 1, by omega⟩) := by
    intro i hi
    simp only [y, hi, ↓reduceDIte]
    exact (Classical.choose_spec (hex_diff i hi)).2
  apply P.no_theta_offdiag_ladder_swapped hG z y
  constructor
  · intro i j hji
    rw [hz i]
    exact (hstrict _ _ (f.lt_iff_lt.mpr hji)).subset (hy_mem j)
  · intro i j hij
    rw [hz i]
    have hjpos : 0 < j.val := by
      have : i.val < j.val := hij; omega
    have hle : i ≤ ⟨j.val - 1, by omega⟩ := by
      show i.val ≤ j.val - 1
      have : i.val < j.val := hij; omega
    intro hmem
    apply hy_notmem j hjpos
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (hstrict _ _ (f.lt_iff_lt.mpr hlt)).subset hmem
    · exact heq ▸ hmem

/-- **Lemma 3.2(2) (Universal-Set Representability):** If `k ≥ L` and `RealK G k univ` holds,
then `univ ∈ SFamily G k`. -/
theorem univ_mem_SFamily_of_realK {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {k : ℕ} (hk : P.L ≤ k) (hreal : RealK G k Finset.univ) :
    Finset.univ ∈ P.SFamily G k := by
  classical
  refine ⟨hreal, ?_⟩
  have hstep : ∀ j : ℕ, j ≤ P.L →
      (∃ p : ℕ, 1 ≤ p ∧ p ≤ P.L - 1 ∧
        ∃ a : Fin p → Fin n, ∀ y : Fin n, ∃ i : Fin p, G.Adj (a i) y) ∨
      (∃ a b : Fin j → Fin n, ∀ p q : Fin j, G.Adj (a p) (b q) ↔ q ≤ p) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Or.inr ⟨Fin.elim0, Fin.elim0, fun p => p.elim0⟩
    | succ j ih =>
      intro hjle
      rcases ih (by omega) with hcov | ⟨a, b, hab⟩
      · exact Or.inl hcov
      · by_cases hall : ∀ y : Fin n, ∃ i : Fin j, G.Adj (a i) y
        · rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · obtain ⟨y, _⟩ := hreal.1
            obtain ⟨i, _⟩ := hall y
            exact i.elim0
          · exact Or.inl ⟨j, hjpos, by omega, a, hall⟩
        · push Not at hall
          obtain ⟨b_new, hb_new⟩ := hall
          let b' : Fin (j + 1) → Fin n := Fin.snoc b b_new
          let Y : Finset (Fin n) := Finset.univ.image b'
          have hY1 : 1 ≤ Y.card := Finset.card_pos.mpr
            ⟨b_new, Finset.mem_image.mpr ⟨Fin.last j, mem_univ _, Fin.snoc_last _ _⟩⟩
          have hYk : Y.card ≤ k := by
            calc Y.card ≤ (Finset.univ : Finset (Fin (j + 1))).card := card_image_le
              _ = j + 1 := by simp
              _ ≤ k := by omega
          have hcard := hreal.2 Y hY1 hYk
          have hpos : 0 < (Finset.univ.filter (fun u : Fin n =>
              ∀ y ∈ Y, G.Adj u y ↔ y ∈ (Finset.univ : Finset (Fin n)))).card := by
            have := P.two_le_L; omega
          obtain ⟨a_new, ha_new⟩ := Finset.card_pos.mp hpos
          have ha_adj : ∀ q : Fin (j + 1), G.Adj a_new (b' q) := by
            intro q
            exact ((mem_filter.mp ha_new).2 (b' q) (mem_image_of_mem _ (mem_univ q))).mpr (mem_univ _)
          let a' : Fin (j + 1) → Fin n := Fin.snoc a a_new
          refine Or.inr ⟨a', b', fun p q => ?_⟩
          refine Fin.lastCases ?_ (fun p₀ => ?_) p
          · simp only [a', Fin.snoc_last]
            exact ⟨fun _ => Fin.le_last q, fun _ => ha_adj q⟩
          · refine Fin.lastCases ?_ (fun q₀ => ?_) q
            · simp only [a', b', Fin.snoc_castSucc, Fin.snoc_last]
              exact ⟨fun h => absurd h (hb_new p₀), fun h => absurd h (not_le_of_gt (Fin.castSucc_lt_last p₀))⟩
            · simp only [a', b', Fin.snoc_castSucc]
              exact (hab p₀ q₀).trans (by simp)
  rcases hstep P.L le_rfl with ⟨p, hp1, hpL, a, ha⟩ | ⟨a, b, hab⟩
  · let z : P.Idx → Fin n := fun ⟨_, i⟩ => a ⟨min i.val (p - 1), by omega⟩
    refine ⟨z, Finset.ext fun y => ?_⟩
    simp only [P.mem_thetaSet, mem_univ, iff_true]
    intro r
    obtain ⟨i₀, hi₀⟩ := ha y
    refine ⟨⟨i₀.val, by omega⟩, ?_⟩
    have hmin : min i₀.val (p - 1) = i₀.val := Nat.min_eq_left (by omega)
    simpa [z, hmin] using hi₀
  · exfalso
    apply P.no_halfGraph_tuple hG (fun p => a p.rev) (fun q => b q.rev)
    intro p q
    exact (hab p.rev q.rev).trans Fin.rev_le_rev

/-- Threshold `S_grav(N)` for Corollary 3.3. -/
noncomputable def S_grav (N : ℕ) : ℕ :=
  gravierBound (max (max N P.L_θ) P.M_neq)

/-- **Corollary 3.3 (1D Gravier Matching Extraction).** -/
theorem gravier_matching_SFamily {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {k N : ℕ} (hk : P.M_neq ≤ k)
    (F : Finset (Finset (Fin n))) (hF : ∀ X ∈ F, X ∈ P.SFamily G k)
    (hcard : P.S_grav N ≤ F.card) :
    ∃ (X : Fin N → Finset (Fin n)) (x : Fin N → Fin n),
      (∀ i, X i ∈ F) ∧ ∀ i j : Fin N, x j ∈ X i ↔ i = j := by
  classical
  let M : ℕ := max (max N P.L_θ) P.M_neq
  obtain ⟨A, x, hAF, hpat⟩ := gravier_dichotomy M F (fun X y => y ∈ X) hcard
    (fun X₁ _ X₂ _ hiff => Finset.ext hiff)
  rcases hpat with heq | hneq | hle | hgt
  · let f : Fin N ↪o Fin M :=
      Fin.castLEOrderEmb (le_trans (le_max_left N P.L_θ) (le_max_left _ P.M_neq))
    refine ⟨A ∘ f, x ∘ f, fun i => hAF (f i), fun i j => ?_⟩
    exact (heq (f i) (f j)).trans f.injective.eq_iff
  · exfalso
    let f : Fin P.M_neq ↪o Fin M := Fin.castLEOrderEmb (le_max_right _ _)
    let Y : Finset (Fin n) := Finset.univ.image (x ∘ f)
    have hY1 : 1 ≤ Y.card := by
      have hM := P.one_le_M_neq
      exact Finset.card_pos.mpr ⟨x (f ⟨0, hM⟩), mem_image_of_mem _ (mem_univ _)⟩
    have hYk : Y.card ≤ k := by
      calc Y.card ≤ (Finset.univ : Finset (Fin P.M_neq)).card := card_image_le
        _ = P.M_neq := by simp
        _ ≤ k := hk
    have hex_u : ∀ i : Fin P.M_neq, ∃ u : Fin n, ∀ y ∈ Y, G.Adj u y ↔ y ∈ A (f i) := by
      intro i
      have hreal := (hF (A (f i)) (hAF (f i))).1
      have hc := hreal.2 Y hY1 hYk
      have hpos : 0 < (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ A (f i))).card := by
        have := P.one_le_M_neq; omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      exact ⟨u, (mem_filter.mp hu).2⟩
    let u : Fin P.M_neq → Fin n := fun i => Classical.choose (hex_u i)
    apply P.no_coMatching_tuple hG u (x ∘ f)
    intro i j
    have hspec := Classical.choose_spec (hex_u i) (x (f j)) (mem_image_of_mem _ (mem_univ j))
    exact hspec.trans ((hneq (f i) (f j)).trans f.injective.ne_iff)
  · exfalso
    let f : Fin P.L_θ ↪o Fin M :=
      Fin.castLEOrderEmb (le_trans (le_max_right N P.L_θ) (le_max_left _ P.M_neq))
    let z : Fin P.L_θ → P.Idx → Fin n := fun i => Classical.choose (hF (A (f i)) (hAF (f i))).2
    have hz : ∀ i : Fin P.L_θ, P.thetaSet G (z i) = A (f i) :=
      fun i => Classical.choose_spec (hF (A (f i)) (hAF (f i))).2
    apply P.no_theta_offdiag_ladder hG z (x ∘ f)
    constructor
    · intro i j hij
      rw [hz i]
      exact (hle (f i) (f j)).mpr (le_of_lt (f.lt_iff_lt.mpr hij))
    · intro i j hji
      rw [hz i]
      intro hmem
      exact not_lt_of_ge ((hle (f i) (f j)).mp hmem) (f.lt_iff_lt.mpr hji)
  · exfalso
    let f : Fin P.L_θ ↪o Fin M :=
      Fin.castLEOrderEmb (le_trans (le_max_right N P.L_θ) (le_max_left _ P.M_neq))
    let z : Fin P.L_θ → P.Idx → Fin n := fun i => Classical.choose (hF (A (f i)) (hAF (f i))).2
    have hz : ∀ i : Fin P.L_θ, P.thetaSet G (z i) = A (f i) :=
      fun i => Classical.choose_spec (hF (A (f i)) (hAF (f i))).2
    apply P.no_theta_offdiag_ladder_swapped hG z (x ∘ f)
    constructor
    · intro i j hji
      rw [hz i]
      exact (hgt (f i) (f j)).mpr (f.lt_iff_lt.mpr hji)
    · intro i j hij
      rw [hz i]
      intro hmem
      exact lt_asymm (f.lt_iff_lt.mpr hij) ((hgt (f i) (f j)).mp hmem)

/-! ## Lemma 3.4: Family Lemma (Single-Threshold Biclique Bound) -/

/-- Valid state of potential `pot` in the downward induction of Lemma 3.4. -/
private structure FamilyState {n : ℕ} (P : Params) (G : PRGraph (Fin n)) (k : ℕ)
    (F : Fin (k ^ (P.M_max + 1)) → Finset (Fin n)) (pot : ℕ) where
  I : Finset (Fin (k ^ (P.M_max + 1)))
  r : ℕ
  p : ℕ → ℕ
  a : ℕ → ℕ → Fin n
  b : ℕ → ℕ → Fin n
  c : ℕ → Fin n
  hr : r ≤ P.Q₀ - 1
  hp_lo : ∀ s < r, 1 ≤ p s
  hp_hi : ∀ s < r, p s ≤ P.L - 1
  hpot : (Finset.range r).sum p = pot
  hI : k ^ (P.M_max + 1 - pot) ≤ I.card
  hb_mem : ∀ s < r, ∀ j < p s, ∀ m ∈ I, b s j ∈ F m
  hc_notmem : ∀ t < r, ∀ m ∈ I, c t ∉ F m
  hab : ∀ s < r, ∀ i < p s, ∀ j < p s, G.Adj (a s i) (b s j) ↔ j ≤ i
  hc_clause : ∀ s < r, ∀ t < r, (∃ i < p s, G.Adj (a s i) (c t)) ↔ s < t

/-- Pointwise monotonicity of finite `ℕ`-valued sums (avoids extra order-bigop imports). -/
private theorem nat_sum_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ)
    (h : ∀ x ∈ s, f x ≤ g x) : s.sum f ≤ s.sum g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Nat.add_le_add (h a (mem_insert_self a t))
      (ih fun x hx => h x (mem_insert_of_mem hx))

/-- The potential of any `FamilyState` is at most `M_max`. -/
private theorem FamilyState.pot_le {n : ℕ} {P : Params} {G : PRGraph (Fin n)} {k : ℕ}
    {F : Fin (k ^ (P.M_max + 1)) → Finset (Fin n)} {pot : ℕ}
    (st : FamilyState P G k F pot) : pot ≤ P.M_max := by
  have h1 : (Finset.range st.r).sum st.p ≤ (Finset.range st.r).sum (fun _ => P.L - 1) :=
    nat_sum_le_sum _ _ _ fun s hs => st.hp_hi s (Finset.mem_range.mp hs)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  rw [st.hpot] at h1
  calc pot ≤ st.r * (P.L - 1) := h1
    _ ≤ (P.Q₀ - 1) * (P.L - 1) := Nat.mul_le_mul_right _ st.hr

/-- The CNF intersection set `X` associated to a `FamilyState`. -/
private noncomputable def FamilyState.Xset {n : ℕ} {P : Params} {G : PRGraph (Fin n)} {k : ℕ}
    {F : Fin (k ^ (P.M_max + 1)) → Finset (Fin n)} {pot : ℕ}
    (st : FamilyState P G k F pot) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun y => ∀ s < st.r, ∃ i < st.p s, G.Adj (st.a s i) y)

private theorem FamilyState.mem_Xset {n : ℕ} {P : Params} {G : PRGraph (Fin n)} {k : ℕ}
    {F : Fin (k ^ (P.M_max + 1)) → Finset (Fin n)} {pot : ℕ}
    (st : FamilyState P G k F pot) (y : Fin n) :
    y ∈ st.Xset ↔ ∀ s < st.r, ∃ i < st.p s, G.Adj (st.a s i) y := by
  classical
  simp [FamilyState.Xset]

/-- Whenever `1 ≤ st.r`, the intersection `st.Xset` is `θ`-definable by padding clauses. -/
private theorem FamilyState.exists_theta_of_pos {n : ℕ} {P : Params} {G : PRGraph (Fin n)} {k : ℕ}
    {F : Fin (k ^ (P.M_max + 1)) → Finset (Fin n)} {pot : ℕ}
    (st : FamilyState P G k F pot) (hrpos : 1 ≤ st.r) :
    ∃ z : P.Idx → Fin n, P.thetaSet G z = st.Xset := by
  let z : P.Idx → Fin n := fun ⟨q, idx⟩ =>
    let s := if q.val < st.r then q.val else 0
    st.a s (min idx.val (st.p s - 1))
  refine ⟨z, Finset.ext fun y => ?_⟩
  rw [P.mem_thetaSet, st.mem_Xset]
  constructor
  · intro hy s hs
    have hsQ : s < P.Q₀ := by have := st.hr; have := P.two_le_Q₀; omega
    obtain ⟨idx, hidx⟩ := hy ⟨s, hsQ⟩
    have hlo := st.hp_lo s hs
    refine ⟨min idx.val (st.p s - 1), by omega, ?_⟩
    simpa [z, hs] using hidx
  · intro hy q
    by_cases hq : q.val < st.r
    · obtain ⟨i, hi, hadj⟩ := hy q.val hq
      have hhi := st.hp_hi q.val hq
      refine ⟨⟨i, by omega⟩, ?_⟩
      have hmin : min i (st.p q.val - 1) = i := Nat.min_eq_left (by omega)
      simpa [z, hq, hmin] using hadj
    · obtain ⟨i, hi, hadj⟩ := hy 0 hrpos
      have hhi := st.hp_hi 0 hrpos
      refine ⟨⟨i, by omega⟩, ?_⟩
      have hmin : min i (st.p 0 - 1) = i := Nat.min_eq_left (by omega)
      simpa [z, hq, hmin] using hadj

/-- **Lemma 3.4 (Family Lemma: Single-Threshold Biclique Bound).** -/
theorem family_lemma {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (F : Fin (k ^ (P.M_max + 1)) → Finset (Fin n))
    (W : Finset (Fin n)) (hWne : W.Nonempty) (hWsub : ∀ m, W ⊆ F m)
    (hA : ∀ m (Y : Finset (Fin n)), 1 ≤ Y.card → Y.card ≤ k →
      ∃ a : Fin n, ∀ y ∈ Y, G.Adj a y ↔ y ∈ F m)
    (hB : ∀ X : Finset (Fin n), X ∈ P.SFamily G k → W ⊆ X →
      ∀ m₁ m₂, X ⊆ F m₁ → X ⊆ F m₂ → m₁ = m₂)
    (hC : ∀ (Y Z : Finset (Fin n)), 1 ≤ Y.card → Y.card ≤ k → Z ⊆ Y →
      (by classical exact (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ Z)).card) < k →
      (by classical exact (Finset.univ.filter (fun m => ∀ y ∈ Y, y ∈ F m ↔ y ∈ Z)).card) < k) :
    False := by
  classical
  obtain ⟨w₀, hw₀⟩ := hWne
  have hk_ge_L : P.L ≤ k := by have := P.two_le_Q₀; have := P.two_le_L; omega
  have hk_pos : 1 ≤ k := by have := P.two_le_L; omega
  -- Downward induction on `pot` via `rem = P.M_max + 1 - pot`.
  have hmain : ∀ rem pot : ℕ, pot + rem = P.M_max + 1 →
      FamilyState P G k F pot → False := by
    intro rem
    induction rem with
    | zero =>
      intro pot hsum st
      have hle := st.pot_le
      omega
    | succ rem ih =>
      intro pot hsum st
      have hpot_le : pot ≤ P.M_max := st.pot_le
      have hih : FamilyState P G k F (pot + 1) → False := ih (pot + 1) (by omega)
      let B' : ℕ := k ^ (P.M_max + 1 - (pot + 1))
      have hB'_pos : 1 ≤ B' := Nat.one_le_pow _ _ hk_pos
      have hkB'_le : k * B' ≤ st.I.card := by
        have hexp : P.M_max + 1 - pot = (P.M_max + 1 - (pot + 1)) + 1 := by omega
        have hI := st.hI
        rw [hexp, pow_succ'] at hI
        exact hI
      -- Helper 1: `Expand(s, b_new)`
      have expand : ∀ (I_new : Finset (Fin (k ^ (P.M_max + 1)))),
          I_new ⊆ st.I → B' ≤ I_new.card →
          ∀ s < st.r, ∀ b_new : Fin n,
          (∀ m ∈ I_new, b_new ∈ F m) →
          (∀ i < st.p s, ¬ G.Adj (st.a s i) b_new) → False := by
        intro I_new hIsub hIcard s hs b_new hb_new hnotadj
        obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < I_new.card)
        have hm₀_st : m₀ ∈ st.I := hIsub hm₀
        let Y : Finset (Fin n) :=
          ((Finset.range (st.p s)).image (st.b s)) ∪ {b_new} ∪ ((Finset.range (s + 1)).image st.c)
        have hY1 : 1 ≤ Y.card := Finset.card_pos.mpr
          ⟨b_new, mem_union_left _ (mem_union_right _ (mem_singleton_self b_new))⟩
        have hYk : Y.card ≤ k := by
          have h1 : (((Finset.range (st.p s)).image (st.b s)) ∪ {b_new}).card ≤ st.p s + 1 := by
            calc (((Finset.range (st.p s)).image (st.b s)) ∪ {b_new}).card
                ≤ ((Finset.range (st.p s)).image (st.b s)).card + ({b_new} : Finset _).card :=
                  card_union_le _ _
              _ ≤ (Finset.range (st.p s)).card + 1 := by
                  have := card_image_le (s := Finset.range (st.p s)) (f := st.b s); simp at this ⊢; omega
              _ = st.p s + 1 := by simp
          have h2 : ((Finset.range (s + 1)).image st.c).card ≤ s + 1 := by
            calc ((Finset.range (s + 1)).image st.c).card
                ≤ (Finset.range (s + 1)).card := card_image_le
              _ = s + 1 := by simp
          have hp_hi := st.hp_hi s hs
          have hr := st.hr
          calc Y.card ≤ (((Finset.range (st.p s)).image (st.b s)) ∪ {b_new}).card +
                ((Finset.range (s + 1)).image st.c).card := card_union_le _ _
            _ ≤ st.p s + 1 + (s + 1) := by omega
            _ ≤ k := by have := P.two_le_Q₀; have := P.two_le_L; omega
        obtain ⟨a_new, ha_new⟩ := hA m₀ Y hY1 hYk
        have ha_b : ∀ j < st.p s, G.Adj a_new (st.b s j) := by
          intro j hj
          have hmemY : st.b s j ∈ Y :=
            mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩))
          exact (ha_new _ hmemY).mpr (st.hb_mem s hs j hj m₀ hm₀_st)
        have ha_bnew : G.Adj a_new b_new :=
          (ha_new b_new (mem_union_left _ (mem_union_right _ (mem_singleton_self _)))).mpr
            (hb_new m₀ hm₀)
        have ha_c : ∀ t ≤ s, ¬ G.Adj a_new (st.c t) := by
          intro t hts
          have hmemY : st.c t ∈ Y :=
            mem_union_right _ (mem_image.mpr ⟨t, mem_range.mpr (by omega), rfl⟩)
          rw [ha_new _ hmemY]
          exact st.hc_notmem t (by omega) m₀ hm₀_st
        let a' : ℕ → ℕ → Fin n := fun s' i => if s' = s ∧ i = st.p s then a_new else st.a s' i
        let b' : ℕ → ℕ → Fin n := fun s' j => if s' = s ∧ j = st.p s then b_new else st.b s' j
        have hab_s : ∀ i < st.p s + 1, ∀ j < st.p s + 1, G.Adj (a' s i) (b' s j) ↔ j ≤ i := by
          intro i hi j hj
          by_cases hip : i = st.p s
          · subst hip
            by_cases hjp : j = st.p s
            · subst hjp
              simp only [a', b', true_and, ↓reduceIte, le_rfl, iff_true]
              exact ha_bnew
            · have hjlt : j < st.p s := by omega
              simp only [a', b', true_and, hjp, ↓reduceIte]
              exact ⟨fun _ => by omega, fun _ => ha_b j hjlt⟩
          · have hilt : i < st.p s := by omega
            by_cases hjp : j = st.p s
            · subst hjp
              simp only [a', b', true_and, hip, ↓reduceIte]
              exact ⟨fun hadj => absurd hadj (hnotadj i hilt), fun hle => by omega⟩
            · have hjlt : j < st.p s := by omega
              simp only [a', b', true_and, hip, hjp, ↓reduceIte]
              exact st.hab s hs i hilt j hjlt
        by_cases hp_max : st.p s = P.L - 1
        · -- Contradict Lemma 3.1(1)
          have hL : st.p s + 1 = P.L := by have := P.two_le_L; omega
          apply P.no_halfGraph_tuple hG
            (fun i : Fin P.L => a' s i.rev.val) (fun j : Fin P.L => b' s j.rev.val)
          intro i j
          exact (hab_s i.rev.val (by omega) j.rev.val (by omega)).trans Fin.rev_le_rev
        · -- Valid state of potential `pot + 1`
          have hp_lt : st.p s < P.L - 1 := by have := st.hp_hi s hs; omega
          let p' : ℕ → ℕ := Function.update st.p s (st.p s + 1)
          have hp'_sum : (Finset.range st.r).sum p' = pot + 1 := by
            have hs_mem : s ∈ Finset.range st.r := mem_range.mpr hs
            have h1 := Finset.sum_update_of_mem hs_mem st.p (st.p s + 1)
            have h2 := Finset.add_sum_erase (Finset.range st.r) st.p hs_mem
            rw [Finset.sdiff_singleton_eq_erase] at h1
            have hpot_eq : (∑ x ∈ Finset.range st.r, st.p x) = pot := st.hpot
            show (∑ x ∈ Finset.range st.r, Function.update st.p s (st.p s + 1) x) = pot + 1
            rw [h1]
            omega
          refine hih ⟨I_new, st.r, p', a', b', st.c, st.hr, ?_, ?_, hp'_sum, hIcard, ?_, ?_, ?_, ?_⟩
          · intro s' hs'
            by_cases hss' : s' = s
            · subst hss'; simp only [p', Function.update_self]; omega
            · simp only [p', Function.update_of_ne hss']; exact st.hp_lo s' hs'
          · intro s' hs'
            by_cases hss' : s' = s
            · subst hss'; simp only [p', Function.update_self]; omega
            · simp only [p', Function.update_of_ne hss']; exact st.hp_hi s' hs'
          · intro s' hs' j hj m hm
            by_cases hss' : s' = s
            · subst hss'
              simp only [p', Function.update_self] at hj
              by_cases hjp : j = st.p s'
              · subst hjp; simp only [b', true_and, ↓reduceIte]; exact hb_new m hm
              · simp only [b', true_and, hjp, ↓reduceIte]
                exact st.hb_mem s' hs' j (by omega) m (hIsub hm)
            · simp only [p', Function.update_of_ne hss'] at hj
              simp only [b', hss', false_and, ↓reduceIte]
              exact st.hb_mem s' hs' j hj m (hIsub hm)
          · intro t ht m hm
            exact st.hc_notmem t ht m (hIsub hm)
          · intro s' hs' i hi j hj
            by_cases hss' : s' = s
            · subst hss'
              simp only [p', Function.update_self] at hi hj
              exact hab_s i hi j hj
            · simp only [p', Function.update_of_ne hss'] at hi hj
              simp only [a', b', hss', false_and, ↓reduceIte]
              exact st.hab s' hs' i hi j hj
          · intro s' hs' t ht
            by_cases hss' : s' = s
            · subst hss'
              simp only [p', Function.update_self]
              constructor
              · rintro ⟨i, hi, hadj⟩
                by_cases hip : i = st.p s'
                · subst hip
                  simp only [a', true_and, ↓reduceIte] at hadj
                  by_contra hnotlt
                  exact ha_c t (by omega) hadj
                · simp only [a', true_and, hip, ↓reduceIte] at hadj
                  exact (st.hc_clause s' hs' t ht).mp ⟨i, by omega, hadj⟩
              · intro hlt
                obtain ⟨i, hi, hadj⟩ := (st.hc_clause s' hs' t ht).mpr hlt
                refine ⟨i, by omega, ?_⟩
                have hip : i ≠ st.p s' := by omega
                simp only [a', true_and, hip, ↓reduceIte]
                exact hadj
            · simp only [p', Function.update_of_ne hss']
              simp only [a', hss', false_and, ↓reduceIte]
              exact st.hc_clause s' hs' t ht
      -- Helper 2: `AddClause(c_new)`
      have addClause : ∀ (I_new : Finset (Fin (k ^ (P.M_max + 1)))),
          I_new ⊆ st.I → B' ≤ I_new.card →
          w₀ ∈ st.Xset →
          ∀ c_new : Fin n, c_new ∈ st.Xset →
          (∀ m ∈ I_new, c_new ∉ F m) → False := by
        intro I_new hIsub hIcard hw₀X c_new hc_X hc_notmem
        obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (by omega : 0 < I_new.card)
        have hm₀_st : m₀ ∈ st.I := hIsub hm₀
        let Y : Finset (Fin n) := {w₀} ∪ ((Finset.range st.r).image st.c) ∪ {c_new}
        have hY1 : 1 ≤ Y.card := Finset.card_pos.mpr
          ⟨w₀, mem_union_left _ (mem_union_left _ (mem_singleton_self w₀))⟩
        have hYk : Y.card ≤ k := by
          have h1 : ((Finset.range st.r).image st.c).card ≤ st.r := by
            calc ((Finset.range st.r).image st.c).card ≤ (Finset.range st.r).card := card_image_le
              _ = st.r := by simp
          have h2 : (({w₀} : Finset (Fin n)) ∪ (Finset.range st.r).image st.c).card ≤ 1 + st.r := by
            have hu := card_union_le ({w₀} : Finset (Fin n)) ((Finset.range st.r).image st.c)
            rw [card_singleton] at hu
            omega
          have h3 := card_union_le (({w₀} : Finset (Fin n)) ∪ (Finset.range st.r).image st.c) ({c_new} : Finset (Fin n))
          rw [card_singleton] at h3
          have hr := st.hr; have hQ := P.two_le_Q₀; have hL := P.two_le_L
          change (({w₀} ∪ (Finset.range st.r).image st.c) ∪ {c_new}).card ≤ k
          omega
        obtain ⟨a_new, ha_new⟩ := hA m₀ Y hY1 hYk
        have ha_w₀ : G.Adj a_new w₀ :=
          (ha_new w₀ (mem_union_left _ (mem_union_left _ (mem_singleton_self _)))).mpr (hWsub m₀ hw₀)
        have ha_c : ∀ t < st.r, ¬ G.Adj a_new (st.c t) := by
          intro t ht
          have hmemY : st.c t ∈ Y :=
            mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩))
          rw [ha_new _ hmemY]
          exact st.hc_notmem t ht m₀ hm₀_st
        have ha_cnew : ¬ G.Adj a_new c_new := by
          rw [ha_new c_new (mem_union_right _ (mem_singleton_self _))]
          exact hc_notmem m₀ hm₀
        let p' : ℕ → ℕ := Function.update st.p st.r 1
        let a' : ℕ → ℕ → Fin n := fun s i => if s = st.r then a_new else st.a s i
        let b' : ℕ → ℕ → Fin n := fun s j => if s = st.r then w₀ else st.b s j
        let c' : ℕ → Fin n := Function.update st.c st.r c_new
        have hc_clause' : ∀ s < st.r + 1, ∀ t < st.r + 1,
            (∃ i < p' s, G.Adj (a' s i) (c' t)) ↔ s < t := by
          intro s hs t ht
          by_cases hsr : s = st.r
          · subst hsr
            simp only [p', a', Function.update_self, ↓reduceIte]
            constructor
            · rintro ⟨i, hi, hadj⟩
              have hi0 : i = 0 := by omega
              subst hi0
              by_cases htr : t = st.r
              · subst htr
                simp only [c', Function.update_self] at hadj
                exact absurd hadj ha_cnew
              · simp only [c', Function.update_of_ne htr] at hadj
                exact absurd hadj (ha_c t (by omega))
            · intro hlt; omega
          · have hslt : s < st.r := by omega
            simp only [p', a', Function.update_of_ne hsr, hsr, ↓reduceIte]
            by_cases htr : t = st.r
            · subst htr
              simp only [c', Function.update_self]
              exact ⟨fun _ => hslt, fun _ => (st.mem_Xset c_new).mp hc_X s hslt⟩
            · simp only [c', Function.update_of_ne htr]
              exact st.hc_clause s hslt t (by omega)
        by_cases hr_max : st.r = P.Q₀ - 1
        · -- `st.r + 1 = P.Q₀`: contradict Lemma 3.1(1) via Ramsey on `Q₀ + 1 = R_{L-1}(L + 1)`
          have hrQ : st.r + 1 = P.Q₀ := by have := P.two_le_Q₀; omega
          have hL1 : 0 < P.L - 1 := by have := P.two_le_L; omega
          let c'' : Fin (P.Q₀ + 1) → Fin n := fun t => if t.val < P.Q₀ then c' t.val else w₀
          have hex_i : ∀ s t : Fin (P.Q₀ + 1), s < t →
              ∃ i < p' s.val, i < P.L - 1 ∧ G.Adj (a' s.val i) (c'' t) := by
            intro s t hst
            have hsQ : s.val < st.r + 1 := by
              have : s.val < t.val := hst; omega
            have hp_le : p' s.val ≤ P.L - 1 := by
              by_cases hsr : s.val = st.r
              · rw [hsr]; simp only [p', Function.update_self]; have := P.two_le_L; omega
              · simp only [p', Function.update_of_ne hsr]; exact st.hp_hi s.val (by omega)
            by_cases htQ : t.val < P.Q₀
            · obtain ⟨i, hi, hadj⟩ := (hc_clause' s.val hsQ t.val (by omega)).mpr hst
              exact ⟨i, hi, by omega, by simpa [c'', htQ] using hadj⟩
            · by_cases hsr : s.val = st.r
              · refine ⟨0, ?_, hL1, ?_⟩
                · rw [hsr]; simp only [p', Function.update_self]; omega
                · simp only [a', c'', hsr, htQ, ↓reduceIte]; exact ha_w₀
              · obtain ⟨i, hi, hadj⟩ := (st.mem_Xset w₀).mp hw₀X s.val (by omega)
                refine ⟨i, ?_, ?_, ?_⟩
                · simp only [p', Function.update_of_ne hsr]; exact hi
                · have := st.hp_hi s.val (by omega); omega
                · simp only [a', c'', hsr, htQ, ↓reduceIte]; exact hadj
          let χ : Fin (P.Q₀ + 1) → Fin (P.Q₀ + 1) → Fin (P.L - 1) := fun s t =>
            if h : s < t then ⟨Classical.choose (hex_i s t h),
              (Classical.choose_spec (hex_i s t h)).2.1⟩
            else ⟨0, hL1⟩
          obtain ⟨iStar, e, he⟩ := ramseyGraph_ordered (C := P.L - 1) (M := P.L + 1)
            (N := P.Q₀ + 1) (le_of_eq P.Q₀_add_one_eq.symm) χ
          have hup : ∀ q l : Fin P.L, q ≤ l →
              iStar.val < p' (e q.castSucc).val ∧
              G.Adj (a' (e q.castSucc).val iStar.val) (c'' (e l.succ)) := by
            intro q l hql
            have hlt_ql : q.castSucc < l.succ := by
              show q.val < l.val + 1; have : q.val ≤ l.val := hql; omega
            have hlt_e : e q.castSucc < e l.succ := e.lt_iff_lt.mpr hlt_ql
            have hcol := he q.castSucc l.succ hlt_ql
            simp only [χ, hlt_e, ↓reduceDIte] at hcol
            have hspec := Classical.choose_spec (hex_i (e q.castSucc) (e l.succ) hlt_e)
            have hval : Classical.choose (hex_i (e q.castSucc) (e l.succ) hlt_e) = iStar.val :=
              congrArg Fin.val hcol
            rw [hval] at hspec
            exact ⟨hspec.1, hspec.2.2⟩
          apply P.no_halfGraph_tuple hG
            (fun q : Fin P.L => a' (e q.castSucc).val iStar.val)
            (fun l : Fin P.L => c'' (e l.succ))
          intro q l
          constructor
          · intro hadj
            by_contra hnotle
            have hlt_lq : l < q := lt_of_not_ge hnotle
            have hle_e : e l.succ ≤ e q.castSucc := e.le_iff_le.mpr (by
              show l.val + 1 ≤ q.val; have : l.val < q.val := hlt_lq; omega)
            have hqQ : (e q.castSucc).val < P.Q₀ := by
              have h1 : e q.castSucc < e (Fin.last P.L) := e.lt_iff_lt.mpr (Fin.castSucc_lt_last q)
              have h2 : (e (Fin.last P.L)).val < P.Q₀ + 1 := (e (Fin.last P.L)).isLt
              have h3 : (e q.castSucc).val < (e (Fin.last P.L)).val := h1
              omega
            have hlQ : (e l.succ).val < P.Q₀ := by
              have : (e l.succ).val ≤ (e q.castSucc).val := hle_e; omega
            have hi_lt : iStar.val < p' (e q.castSucc).val := (hup q q le_rfl).1
            have hhadj' : G.Adj (a' (e q.castSucc).val iStar.val) (c' (e l.succ).val) := by
              simpa [c'', hlQ] using hadj
            have hlt' := (hc_clause' (e q.castSucc).val (by omega) (e l.succ).val (by omega)).mp
              ⟨iStar.val, hi_lt, hhadj'⟩
            have : (e l.succ).val ≤ (e q.castSucc).val := hle_e
            omega
          · intro hql
            exact (hup q l hql).2
        · -- `st.r + 1 ≤ P.Q₀ - 1`: valid state of potential `pot + 1`
          have hr' : st.r + 1 ≤ P.Q₀ - 1 := by have := st.hr; omega
          have hp'_sum : (Finset.range (st.r + 1)).sum p' = pot + 1 := by
            rw [Finset.sum_range_succ]
            have h1 : (Finset.range st.r).sum p' = (Finset.range st.r).sum st.p := by
              refine Finset.sum_congr rfl fun s hs => ?_
              have hne : s ≠ st.r := by have := mem_range.mp hs; omega
              simp only [p', Function.update_of_ne hne]
            rw [h1, st.hpot]
            simp only [Function.update_self]
          refine hih ⟨I_new, st.r + 1, p', a', b', c', hr', ?_, ?_, hp'_sum, hIcard, ?_, ?_, ?_, hc_clause'⟩
          · intro s hs
            by_cases hsr : s = st.r
            · subst hsr; simp only [p', Function.update_self]; omega
            · simp only [p', Function.update_of_ne hsr]; exact st.hp_lo s (by omega)
          · intro s hs
            by_cases hsr : s = st.r
            · subst hsr; simp only [p', Function.update_self]; have := P.two_le_L; omega
            · simp only [p', Function.update_of_ne hsr]; exact st.hp_hi s (by omega)
          · intro s hs j hj m hm
            by_cases hsr : s = st.r
            · subst hsr; simp only [b', ↓reduceIte]; exact hWsub m hw₀
            · simp only [p', Function.update_of_ne hsr] at hj
              simp only [b', hsr, ↓reduceIte]
              exact st.hb_mem s (by omega) j hj m (hIsub hm)
          · intro t ht m hm
            by_cases htr : t = st.r
            · subst htr; simp only [c', Function.update_self]; exact hc_notmem m hm
            · simp only [c', Function.update_of_ne htr]; exact st.hc_notmem t (by omega) m (hIsub hm)
          · intro s hs i hi j hj
            by_cases hsr : s = st.r
            · subst hsr
              simp only [p', Function.update_self] at hi hj
              simp only [a', b', ↓reduceIte]
              exact ⟨fun _ => by omega, fun _ => ha_w₀⟩
            · simp only [p', Function.update_of_ne hsr] at hi hj
              simp only [a', b', hsr, ↓reduceIte]
              exact st.hab s (by omega) i hi j hj
      -- Branch on `st.Xset`:
      by_cases hWX : W ⊆ st.Xset
      · have hw₀X : w₀ ∈ st.Xset := hWX hw₀
        by_cases hXS : st.Xset ∈ P.SFamily G k
        · -- Branch 3: `W ⊆ X` and `X ∈ S^(k)(G)`
          let I_sub := st.I.filter (fun m => st.Xset ⊆ F m)
          let I₀ := st.I.filter (fun m => ¬ (st.Xset ⊆ F m))
          have hIsub_le : I_sub.card ≤ 1 := Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ =>
            hB st.Xset hXS hWX m₁ m₂ (mem_filter.mp hm₁).2 (mem_filter.mp hm₂).2
          have hI₀_card : P.N₀ * B' ≤ I₀.card := by
            have hdisj : Disjoint I₀ I_sub := disjoint_left.mpr fun m hm1 hm2 =>
              (mem_filter.mp hm1).2 (mem_filter.mp hm2).2
            have hunion : I₀ ∪ I_sub = st.I := by
              ext m; simp only [I₀, I_sub, mem_union, mem_filter]; tauto
            have hsumI : I₀.card + I_sub.card = st.I.card := by
              rw [← card_union_of_disjoint hdisj, hunion]
            have hmul : (P.N₀ + 1) * B' ≤ k * B' := Nat.mul_le_mul_right B' hk2
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          have hiter : ∀ j : ℕ, j ≤ P.N₀ →
              ∃ (I_j : Finset (Fin (k ^ (P.M_max + 1))))
                (m : Fin j → Fin (k ^ (P.M_max + 1)))
                (v : Fin j → Fin n),
                I_j ⊆ I₀ ∧ (P.N₀ - j) * B' ≤ I_j.card ∧
                (∀ i : Fin j, v i ∈ st.Xset ∧ v i ∉ F (m i)) ∧
                (∀ i₁ i₂ : Fin j, i₁ < i₂ → v i₁ ∈ F (m i₂)) ∧
                (∀ i : Fin j, ∀ m' ∈ I_j, v i ∈ F m') := by
            intro j
            induction j with
            | zero =>
              intro _
              exact ⟨I₀, Fin.elim0, Fin.elim0, Subset.rfl, by simpa using hI₀_card,
                fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
            | succ j ihj =>
              intro hjle
              obtain ⟨I_j, m, v, hI_j_sub, hI_j_card, hv_diag, hv_low, hv_rem⟩ := ihj (by omega)
              have hIj_pos : 0 < I_j.card := by
                have h1 : 1 * B' ≤ (P.N₀ - j) * B' := Nat.mul_le_mul_right B' (by omega)
                omega
              obtain ⟨m_new, hm_new⟩ := Finset.card_pos.mp hIj_pos
              have hm_new_I₀ : m_new ∈ I₀ := hI_j_sub hm_new
              have hnot_sub : ¬ (st.Xset ⊆ F m_new) := (mem_filter.mp hm_new_I₀).2
              rw [Finset.not_subset] at hnot_sub
              obtain ⟨v_new, hv_new_X, hv_new_notF⟩ := hnot_sub
              let I_bad := (I_j.erase m_new).filter (fun m' => v_new ∉ F m')
              let I_next := (I_j.erase m_new).filter (fun m' => v_new ∈ F m')
              by_cases hbad : B' ≤ I_bad.card
              · exfalso
                refine addClause I_bad ?_ hbad hw₀X v_new hv_new_X
                  (fun m' hm' => (mem_filter.mp hm').2)
                intro m' hm'
                exact (mem_filter.mp (hI_j_sub (mem_of_mem_erase (mem_filter.mp hm').1))).1
              · have hnext_card : (P.N₀ - (j + 1)) * B' ≤ I_next.card := by
                  have hdisj : Disjoint I_next I_bad := disjoint_left.mpr fun m' hm1 hm2 =>
                    (mem_filter.mp hm2).2 (mem_filter.mp hm1).2
                  have hunion : I_next ∪ I_bad = I_j.erase m_new := by
                    ext m'; simp only [I_next, I_bad, mem_union, mem_filter]; tauto
                  have hsum_er : I_next.card + I_bad.card = (I_j.erase m_new).card := by
                    rw [← card_union_of_disjoint hdisj, hunion]
                  have her : (I_j.erase m_new).card + 1 = I_j.card := card_erase_add_one hm_new
                  have hsub : (P.N₀ - (j + 1)) * B' + B' = (P.N₀ - j) * B' := by
                    have h1 : P.N₀ - j = (P.N₀ - (j + 1)) + 1 := by omega
                    rw [h1, Nat.add_mul, Nat.one_mul]
                  omega
                refine ⟨I_next, Fin.snoc m m_new, Fin.snoc v v_new, ?_, hnext_card, ?_, ?_, ?_⟩
                · intro m' hm'; exact hI_j_sub (mem_of_mem_erase (mem_filter.mp hm').1)
                · intro i
                  refine Fin.lastCases ?_ (fun i₀ => ?_) i
                  · simpa using ⟨hv_new_X, hv_new_notF⟩
                  · simpa using hv_diag i₀
                · intro i₁ i₂
                  refine Fin.lastCases ?_ (fun i₂₀ => ?_) i₂
                  · refine Fin.lastCases ?_ (fun i₁₀ => ?_) i₁
                    · intro hlt; exact absurd hlt (lt_irrefl _)
                    · intro _; simpa using hv_rem i₁₀ m_new hm_new
                  · refine Fin.lastCases ?_ (fun i₁₀ => ?_) i₁
                    · intro hlt; exact absurd hlt (not_lt_of_ge (Fin.le_last _))
                    · intro hlt
                      simp only [Fin.snoc_castSucc]
                      exact hv_low i₁₀ i₂₀ (by simpa using hlt)
                · intro i m' hm'
                  refine Fin.lastCases ?_ (fun i₀ => ?_) i
                  · simpa using (mem_filter.mp hm').2
                  · simp only [Fin.snoc_castSucc]
                    exact hv_rem i₀ m' (mem_of_mem_erase (mem_filter.mp hm').1)
          obtain ⟨_, m, v, _, _, hv_diag, hv_low, _⟩ := hiter P.N₀ le_rfl
          let Y : Finset (Fin n) := Finset.univ.image v
          have hN₀_pos : 0 < P.N₀ := by have := P.L_add_one_le_N₀; have := P.two_le_L; omega
          have hY1 : 1 ≤ Y.card := Finset.card_pos.mpr
            ⟨v ⟨0, hN₀_pos⟩, mem_image_of_mem _ (mem_univ _)⟩
          have hYk : Y.card ≤ k := by
            calc Y.card ≤ (Finset.univ : Finset (Fin P.N₀)).card := card_image_le
              _ = P.N₀ := by simp
              _ ≤ k := by omega
          have hex_u : ∀ i : Fin P.N₀, ∃ u : Fin n, ∀ y ∈ Y, G.Adj u y ↔ y ∈ F (m i) :=
            fun i => hA (m i) Y hY1 hYk
          let u : Fin P.N₀ → Fin n := fun i => Classical.choose (hex_u i)
          apply P.no_triangular_discrepancy hG u v
          constructor
          · intro i
            rw [Classical.choose_spec (hex_u i) (v i) (mem_image_of_mem _ (mem_univ i))]
            exact (hv_diag i).2
          · intro i j hij
            rw [Classical.choose_spec (hex_u j) (v i) (mem_image_of_mem _ (mem_univ i))]
            exact hv_low i j hij
        · -- Branch 2: `W ⊆ X` and `X ∉ S^(k)(G)`
          have hnotReal : ¬ RealK G k st.Xset := by
            intro hreal
            apply hXS
            rcases Nat.eq_zero_or_pos st.r with hr0 | hrpos
            · have hXuniv : st.Xset = Finset.univ := by
                ext y; simp [st.mem_Xset, hr0]
              rw [hXuniv] at hreal ⊢
              exact P.univ_mem_SFamily_of_realK hG hk_ge_L hreal
            · exact ⟨hreal, st.exists_theta_of_pos hrpos⟩
          have hXne : st.Xset.Nonempty := ⟨w₀, hw₀X⟩
          have hex_Y : ∃ Y : Finset (Fin n), 1 ≤ Y.card ∧ Y.card ≤ k ∧
              (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ st.Xset)).card < k := by
            unfold RealK at hnotReal
            push Not at hnotReal
            exact hnotReal hXne
          obtain ⟨Y, hY1, hYk, hYsmall⟩ := hex_Y
          let Z : Finset (Fin n) := st.Xset ∩ Y
          have hZ_iff : ∀ y ∈ Y, y ∈ Z ↔ y ∈ st.Xset := fun y hy => by
            simp [Z, hy]
          have hYsmallZ : (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ Z)).card < k := by
            have heq : Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ Z) =
                Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ st.Xset) := by
              ext a; simp only [mem_filter, mem_univ, true_and]
              exact forall₂_congr fun y hy => by rw [hZ_iff y hy]
            rw [heq]; exact hYsmall
          have hFsmall := hC Y Z hY1 hYk Finset.inter_subset_right hYsmallZ
          have hFsmallX : (Finset.univ.filter (fun m => ∀ y ∈ Y, y ∈ F m ↔ y ∈ st.Xset)).card < k := by
            have heq : Finset.univ.filter (fun m => ∀ y ∈ Y, y ∈ F m ↔ y ∈ st.Xset) =
                Finset.univ.filter (fun m => ∀ y ∈ Y, y ∈ F m ↔ y ∈ Z) := by
              ext m; simp only [mem_filter, mem_univ, true_and]
              exact forall₂_congr fun y hy => by rw [hZ_iff y hy]
            rw [heq]; exact hFsmall
          let I_eq := st.I.filter (fun m => ∀ y ∈ Y, y ∈ F m ↔ y ∈ st.Xset)
          let I' := st.I.filter (fun m => ¬ (∀ y ∈ Y, y ∈ F m ↔ y ∈ st.Xset))
          have hIeq_lt : I_eq.card < k :=
            lt_of_le_of_lt (card_le_card (filter_subset_filter _ (subset_univ _))) hFsmallX
          have hI'_card : k * B' ≤ I'.card + k - 1 := by
            have hdisj : Disjoint I' I_eq := disjoint_left.mpr fun m hm1 hm2 =>
              (mem_filter.mp hm1).2 (mem_filter.mp hm2).2
            have hunion : I' ∪ I_eq = st.I := by
              ext m; simp only [I', I_eq, mem_union, mem_filter]
              constructor
              · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
              · intro hm
                by_cases h : ∀ y ∈ Y, y ∈ F m ↔ y ∈ st.Xset
                · exact Or.inr ⟨hm, h⟩
                · exact Or.inl ⟨hm, h⟩
            have hsumI : I'.card + I_eq.card = st.I.card := by
              rw [← card_union_of_disjoint hdisj, hunion]
            omega
          have hex_y : ∃ y ∈ Y, B' ≤ (I'.filter (fun m => ¬ (y ∈ F m ↔ y ∈ st.Xset))).card := by
            by_contra hall
            have hall' : ∀ y ∈ Y, (I'.filter (fun m => ¬ (y ∈ F m ↔ y ∈ st.Xset))).card < B' :=
              fun y hy => lt_of_not_ge fun hge => hall ⟨y, hy, hge⟩
            have hcover : I' ⊆ Y.biUnion (fun y => I'.filter (fun m => ¬ (y ∈ F m ↔ y ∈ st.Xset))) := by
              intro m hm
              have hnot := (mem_filter.mp hm).2
              push Not at hnot
              obtain ⟨y, hy, hdiff⟩ := hnot
              have hdiff' : ¬ (y ∈ F m ↔ y ∈ st.Xset) := by
                rcases hdiff with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> intro hiff <;> tauto
              exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hm, hdiff'⟩⟩
            have hle1 : I'.card ≤ ∑ y ∈ Y, (I'.filter (fun m => ¬ (y ∈ F m ↔ y ∈ st.Xset))).card :=
              (card_le_card hcover).trans card_biUnion_le
            have hle2 : ∑ y ∈ Y, (I'.filter (fun m => ¬ (y ∈ F m ↔ y ∈ st.Xset))).card ≤
                Y.card * (B' - 1) := by
              calc ∑ y ∈ Y, (I'.filter (fun m => ¬ (y ∈ F m ↔ y ∈ st.Xset))).card
                  ≤ ∑ _y ∈ Y, (B' - 1) := nat_sum_le_sum _ _ _ fun y hy => by have := hall' y hy; omega
                _ = Y.card * (B' - 1) := by simp
            have hle3 : Y.card * (B' - 1) ≤ k * (B' - 1) := Nat.mul_le_mul_right _ hYk
            have hmul : k * (B' - 1) + k = k * B' := by
              have h1 : B' = (B' - 1) + 1 := by omega
              conv_rhs => rw [h1, Nat.mul_add, Nat.mul_one]
            omega
          obtain ⟨yStar, _, hyStar_card⟩ := hex_y
          let I'' := I'.filter (fun m => ¬ (yStar ∈ F m ↔ yStar ∈ st.Xset))
          have hI''_sub : I'' ⊆ st.I := fun m hm => (mem_filter.mp (mem_filter.mp hm).1).1
          by_cases hyX : yStar ∈ st.Xset
          · refine addClause I'' hI''_sub hyStar_card hw₀X yStar hyX fun m hm => ?_
            have hdiff := (mem_filter.mp hm).2
            tauto
          · have hnotX := hyX
            rw [st.mem_Xset] at hnotX
            push Not at hnotX
            obtain ⟨s, hs, hnotadj⟩ := hnotX
            refine expand I'' hI''_sub hyStar_card s hs yStar (fun m hm => ?_) hnotadj
            have hdiff := (mem_filter.mp hm).2
            tauto
      · -- Branch 1: `¬ (W ⊆ X)`
        rw [Finset.not_subset] at hWX
        obtain ⟨wStar, hwStarW, hwStarX⟩ := hWX
        rw [st.mem_Xset] at hwStarX
        push Not at hwStarX
        obtain ⟨s, hs, hnotadj⟩ := hwStarX
        have hB'_le : B' ≤ st.I.card := by
          have : 1 * B' ≤ k * B' := Nat.mul_le_mul_right B' hk_pos
          omega
        exact expand st.I Subset.rfl hB'_le s hs wStar (fun m _ => hWsub m hwStarW) hnotadj
  -- Initial valid state at `pot = 0, r = 0, I = univ`:
  have hinit : FamilyState P G k F 0 :=
    { I := Finset.univ
      r := 0
      p := fun _ => 0
      a := fun _ _ => w₀
      b := fun _ _ => w₀
      c := fun _ => w₀
      hr := Nat.zero_le _
      hp_lo := fun _ h => by omega
      hp_hi := fun _ h => by omega
      hpot := by simp
      hI := by simp
      hb_mem := fun _ h => by omega
      hc_notmem := fun _ h => by omega
      hab := fun _ h => by omega
      hc_clause := fun _ h => by omega }
  exact hmain (P.M_max + 1) 0 (by omega) hinit

/-! ## Structural Relations and Corollary 3.5 -/

/-- Minimal-set incidence `I_min(G)`: `w ∈ X` with no proper `Y ∈ S^(k)(G)` containing `w`. -/
def I_min {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) (w : Fin n) (X : Finset (Fin n)) : Prop :=
  X ∈ P.SFamily G k ∧ w ∈ X ∧ ¬ ∃ Y ∈ P.SFamily G k, w ∈ Y ∧ Y ⊂ X

/-- Hasse cover relation `H_cov(G)` on `S^(k)(G)`. -/
def H_cov {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) (Y X : Finset (Fin n)) : Prop :=
  Y ∈ P.SFamily G k ∧ X ∈ P.SFamily G k ∧ Y ⊂ X ∧
    ¬ ∃ Z ∈ P.SFamily G k, Y ⊂ Z ∧ Z ⊂ X

/-- Directed residual edges `E_res(G)`. -/
def E_res {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) (u w : Fin n) : Prop :=
  G.Adj u w ∧ ¬ ∃ X ∈ P.SFamily G k, w ∈ X ∧ X ⊆ nbrs G u

/-- Undirected off-diagonal residual simple graph `E_res^offdiag(G)`. -/
def E_res_offdiag {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin n) where
  Adj u w := u ≠ w ∧ (P.E_res G k u w ∨ P.E_res G k w u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Maximal neighborhood-contained sets `J_max(G)`. -/
def J_max {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) (u : Fin n) (X : Finset (Fin n)) : Prop :=
  X ∈ P.SFamily G k ∧ X ⊆ nbrs G u ∧
    ¬ ∃ X' ∈ P.SFamily G k, X ⊂ X' ∧ X' ⊆ nbrs G u

/-- **Corollary 3.5(1):** `I_min(G)` is `K_{1, T}`-free. -/
theorem I_min_free {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (w : Fin n) (X : Fin (k ^ (P.M_max + 1)) → Finset (Fin n))
    (hinj : Function.Injective X) :
    ¬ (∀ m, P.I_min G k w (X m)) := by
  classical
  intro hI
  have hk_pos : 0 < k := by have := P.two_le_Q₀; have := P.two_le_L; omega
  refine P.family_lemma hG hk1 hk2 X {w} (singleton_nonempty w)
    (fun m => singleton_subset_iff.mpr (hI m).2.1) ?_ ?_ ?_
  · intro m Y hY1 hYk
    have hc := (hI m).1.1.2 Y hY1 hYk
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X m)).card)
    exact ⟨a, (mem_filter.mp ha).2⟩
  · intro X' hX' hwX' m₁ m₂ hsub1 hsub2
    have heq1 : X' = X m₁ := by
      by_contra hne
      exact (hI m₁).2.2 ⟨X', hX', singleton_subset_iff.mp hwX', Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne⟩⟩
    have heq2 : X' = X m₂ := by
      by_contra hne
      exact (hI m₂).2.2 ⟨X', hX', singleton_subset_iff.mp hwX', Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, hne⟩⟩
    exact hinj (heq1.symm.trans heq2)
  · intro Y Z hY1 hYk _ hsmall
    have hempty : Finset.univ.filter (fun m => ∀ y ∈ Y, y ∈ X m ↔ y ∈ Z) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun m hm => ?_
      have hmatch := (mem_filter.mp hm).2
      have hfil : Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X m) =
          Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ Z) := by
        ext a; simp only [mem_filter, mem_univ, true_and]
        exact forall₂_congr fun y hy => by rw [hmatch y hy]
      have hc := (hI m).1.1.2 Y hY1 hYk
      rw [hfil] at hc
      omega
    rw [hempty, card_empty]
    exact hk_pos

/-- **Corollary 3.5(2):** `H_cov(G)` is `K_{2, T}`-free. -/
theorem H_cov_free {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (Z₀ Z₁ : Finset (Fin n)) (hne : Z₀ ≠ Z₁)
    (X : Fin (k ^ (P.M_max + 1)) → Finset (Fin n))
    (hinj : Function.Injective X) :
    ¬ (∀ m, P.H_cov G k Z₀ (X m) ∧ P.H_cov G k Z₁ (X m)) := by
  classical
  intro hH
  have hk_pos : 0 < k := by have := P.two_le_Q₀; have := P.two_le_L; omega
  have hT_pos : 0 < k ^ (P.M_max + 1) := Nat.pow_pos hk_pos
  have hWne : (Z₀ ∪ Z₁).Nonempty :=
    ((hH ⟨0, hT_pos⟩).1.1.1.1).mono subset_union_left
  refine P.family_lemma hG hk1 hk2 X (Z₀ ∪ Z₁) hWne
    (fun m => union_subset (hH m).1.2.2.1.subset (hH m).2.2.2.1.subset) ?_ ?_ ?_
  · intro m Y hY1 hYk
    have hc := (hH m).1.2.1.1.2 Y hY1 hYk
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X m)).card)
    exact ⟨a, (mem_filter.mp ha).2⟩
  · intro X' hX' hWX' m₁ m₂ hsub1 hsub2
    have hZ₀_sub : Z₀ ⊆ X' := subset_union_left.trans hWX'
    have hZ₁_sub : Z₁ ⊆ X' := subset_union_right.trans hWX'
    have hZ₀_ssub : Z₀ ⊂ X' := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hZ₀_sub, fun heq => ?_⟩
      have hZ₁_ssub : Z₁ ⊂ Z₀ := Finset.ssubset_iff_subset_ne.mpr ⟨heq ▸ hZ₁_sub, hne.symm⟩
      exact (hH m₁).2.2.2.2 ⟨Z₀, (hH m₁).1.1, hZ₁_ssub, (hH m₁).1.2.2.1⟩
    have heq1 : X' = X m₁ := by
      by_contra hne1
      exact (hH m₁).1.2.2.2 ⟨X', hX', hZ₀_ssub, Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hne1⟩⟩
    have heq2 : X' = X m₂ := by
      by_contra hne2
      exact (hH m₂).1.2.2.2 ⟨X', hX', hZ₀_ssub, Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, hne2⟩⟩
    exact hinj (heq1.symm.trans heq2)
  · intro Y Z hY1 hYk _ hsmall
    have hempty : Finset.univ.filter (fun m => ∀ y ∈ Y, y ∈ X m ↔ y ∈ Z) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun m hm => ?_
      have hmatch := (mem_filter.mp hm).2
      have hfil : Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X m) =
          Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ Z) := by
        ext a; simp only [mem_filter, mem_univ, true_and]
        exact forall₂_congr fun y hy => by rw [hmatch y hy]
      have hc := (hH m).1.2.1.1.2 Y hY1 hYk
      rw [hfil] at hc
      omega
    rw [hempty, card_empty]
    exact hk_pos

/-- **Corollary 3.5(3):** `E_res(G)` is `K_{T, 1}`-free. -/
theorem E_res_free {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (w : Fin n) (u : Fin (k ^ (P.M_max + 1)) → Fin n)
    (hinj : Function.Injective u) :
    ¬ (∀ m, P.E_res G k (u m) w) := by
  classical
  intro hE
  refine P.family_lemma hG hk1 hk2 (fun m => nbrs G (u m)) {w} (singleton_nonempty w)
    (fun m => singleton_subset_iff.mpr ((mem_nbrs G (u m) w).mpr (hE m).1)) ?_ ?_ ?_
  · intro m Y _ _
    exact ⟨u m, fun y _ => (mem_nbrs G (u m) y).symm⟩
  · intro X hX hwX m₁ _ hsub1 _
    exact absurd ⟨X, hX, singleton_subset_iff.mp hwX, hsub1⟩ (hE m₁).2
  · intro Y Z _ _ _ hsmall
    have hle : (Finset.univ.filter (fun m => ∀ y ∈ Y, y ∈ nbrs G (u m) ↔ y ∈ Z)).card ≤
        (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ Z)).card := by
      refine Finset.card_le_card_of_injOn u (fun m hm => ?_) (fun m₁ _ m₂ _ heq => hinj heq)
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hm ⊢
      intro y hy
      exact (mem_nbrs G (u m) y).symm.trans (hm y hy)
    exact lt_of_le_of_lt hle hsmall

/-- **Corollary 3.5(3) (Colorability):** `E_res^offdiag(G)` admits a proper `(2T - 1)`-coloring. -/
theorem E_res_offdiag_colorable {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k) :
    ∃ col : Fin n → Fin (2 * k ^ (P.M_max + 1) - 1),
      ∀ u w : Fin n, (P.E_res_offdiag G k).Adj u w → col u ≠ col w := by
  classical
  set T : ℕ := k ^ (P.M_max + 1)
  have hk_pos : 1 ≤ k := by have := P.two_le_Q₀; have := P.two_le_L; omega
  have hT_pos : 1 ≤ T := Nat.one_le_pow _ _ hk_pos
  have hindeg : ∀ w : Fin n,
      (Finset.univ.filter (fun u : Fin n => u ≠ w ∧ P.E_res G k u w)).card ≤ T - 1 := by
    intro w
    by_contra hgt
    have hle : T ≤ (Finset.univ.filter (fun u : Fin n => u ≠ w ∧ P.E_res G k u w)).card := by omega
    let S := Finset.univ.filter (fun u : Fin n => u ≠ w ∧ P.E_res G k u w)
    let e : Fin T ↪o Fin n := (Fin.castLEOrderEmb hle).trans (S.orderEmbOfFin rfl)
    refine P.E_res_free hG hk1 hk2 w e e.injective fun m => ?_
    exact (mem_filter.mp (Finset.orderEmbOfFin_mem S rfl _)).2.2
  -- Prove proper `(2T - 1)`-colorability of the induced subgraph on every `U : Finset (Fin n)`.
  have hcol_sub : ∀ U : Finset (Fin n),
      ∃ col : Fin n → Fin (2 * T - 1),
        ∀ u ∈ U, ∀ w ∈ U, (P.E_res_offdiag G k).Adj u w → col u ≠ col w := by
    intro U
    induction hU : U.card using Nat.strong_induction_on generalizing U with
    | _ sz ih =>
      by_cases hUempty : U = ∅
      · subst hUempty
        exact ⟨fun _ => ⟨0, by omega⟩, fun _ hu => absurd hu (notMem_empty _)⟩
      · have hUpos : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hUempty)
        -- Double-counting bound on total degree in `U`:
        have hsum_deg : ∑ v ∈ U, (U.filter (fun w => (P.E_res_offdiag G k).Adj v w)).card ≤
            (2 * T - 2) * U.card := by
          have hpt : ∀ v ∈ U,
              (U.filter (fun w => (P.E_res_offdiag G k).Adj v w)).card ≤
              (U.filter (fun w => v ≠ w ∧ P.E_res G k v w)).card +
              (U.filter (fun w => w ≠ v ∧ P.E_res G k w v)).card := by
            intro v _
            have hsub : U.filter (fun w => (P.E_res_offdiag G k).Adj v w) ⊆
                U.filter (fun w => v ≠ w ∧ P.E_res G k v w) ∪
                U.filter (fun w => w ≠ v ∧ P.E_res G k w v) := by
              intro w hw
              rcases (mem_filter.mp hw) with ⟨hwU, hne, hor⟩
              rcases hor with hvw | hwv
              · exact mem_union_left _ (mem_filter.mpr ⟨hwU, hne, hvw⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨hwU, hne.symm, hwv⟩)
            exact (card_le_card hsub).trans (card_union_le _ _)
          have hsum_in : ∑ v ∈ U, (U.filter (fun w => w ≠ v ∧ P.E_res G k w v)).card ≤
              (T - 1) * U.card := by
            calc ∑ v ∈ U, (U.filter (fun w => w ≠ v ∧ P.E_res G k w v)).card
                ≤ ∑ v ∈ U, (Finset.univ.filter (fun w => w ≠ v ∧ P.E_res G k w v)).card :=
                  nat_sum_le_sum _ _ _ fun v _ => card_le_card (filter_subset_filter _ (subset_univ _))
              _ ≤ ∑ _v ∈ U, (T - 1) := nat_sum_le_sum _ _ _ fun v _ => hindeg v
              _ = U.card * (T - 1) := by simp
              _ = (T - 1) * U.card := Nat.mul_comm _ _
          have hsum_out_eq : ∑ v ∈ U, (U.filter (fun w => v ≠ w ∧ P.E_res G k v w)).card =
              ∑ w ∈ U, (U.filter (fun v => v ≠ w ∧ P.E_res G k v w)).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
          have hsum_out : ∑ v ∈ U, (U.filter (fun w => v ≠ w ∧ P.E_res G k v w)).card ≤
              (T - 1) * U.card := by
            rw [hsum_out_eq]
            exact hsum_in
          have hadd : ∑ v ∈ U, (U.filter (fun w => (P.E_res_offdiag G k).Adj v w)).card ≤
              ∑ v ∈ U, (U.filter (fun w => v ≠ w ∧ P.E_res G k v w)).card +
              ∑ v ∈ U, (U.filter (fun w => w ≠ v ∧ P.E_res G k w v)).card := by
            rw [← Finset.sum_add_distrib]
            exact nat_sum_le_sum _ _ _ hpt
          have h2T : (T - 1) * U.card + (T - 1) * U.card = (2 * T - 2) * U.card := by
            rw [← Nat.add_mul]
            congr 1
            omega
          omega
        -- Hence some vertex `v ∈ U` has degree at most `2 * T - 2` in `U`.
        have hex_low : ∃ v ∈ U, (U.filter (fun w => (P.E_res_offdiag G k).Adj v w)).card ≤ 2 * T - 2 := by
          by_contra hall
          push Not at hall
          have hge : (2 * T - 1) * U.card ≤
              ∑ v ∈ U, (U.filter (fun w => (P.E_res_offdiag G k).Adj v w)).card := by
            calc (2 * T - 1) * U.card = U.card * (2 * T - 1) := Nat.mul_comm _ _
              _ = ∑ _v ∈ U, (2 * T - 1) := by simp
              _ ≤ ∑ v ∈ U, (U.filter (fun w => (P.E_res_offdiag G k).Adj v w)).card :=
                nat_sum_le_sum _ _ _ fun v hv => by have := hall v hv; omega
          have hstrict : (2 * T - 2) * U.card + U.card = (2 * T - 1) * U.card := by
            have h1 : 2 * T - 1 = (2 * T - 2) + 1 := by omega
            rw [h1, Nat.add_mul, Nat.one_mul]
          omega
        obtain ⟨v, hvU, hvdeg⟩ := hex_low
        have her_lt : (U.erase v).card < sz := by
          rw [← hU]; exact card_erase_lt_of_mem hvU
        obtain ⟨col', hcol'⟩ := ih (U.erase v).card her_lt (U.erase v) rfl
        let used : Finset (Fin (2 * T - 1)) :=
          (U.filter (fun w => (P.E_res_offdiag G k).Adj v w)).image col'
        have hused_lt : used.card < (Finset.univ : Finset (Fin (2 * T - 1))).card := by
          have h1 : used.card ≤ (U.filter (fun w => (P.E_res_offdiag G k).Adj v w)).card := card_image_le
          simp only [card_univ, Fintype.card_fin]
          omega
        have hfree : (Finset.univ \ used).Nonempty :=
          Finset.sdiff_nonempty.mpr fun hsub => not_lt_of_ge (card_le_card hsub) hused_lt
        obtain ⟨c₀, hc₀⟩ := hfree
        have hc₀_notused : c₀ ∉ used := (mem_sdiff.mp hc₀).2
        refine ⟨Function.update col' v c₀, fun u hu w hw hadj => ?_⟩
        have hne : u ≠ w := hadj.1
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := hne.symm
          simp only [Function.update_self, Function.update_of_ne hwv]
          intro heq
          exact hc₀_notused (heq ▸ mem_image_of_mem col' (mem_filter.mpr ⟨hw, hadj⟩))
        · by_cases hwv : w = v
          · subst hwv
            simp only [Function.update_self, Function.update_of_ne huv]
            intro heq
            exact hc₀_notused (heq.symm ▸ mem_image_of_mem col'
              (mem_filter.mpr ⟨hu, (P.E_res_offdiag G k).symm.symm _ _ hadj⟩))
          · simp only [Function.update_of_ne huv, Function.update_of_ne hwv]
            exact hcol' u (mem_erase.mpr ⟨huv, hu⟩) w (mem_erase.mpr ⟨hwv, hw⟩) hadj
  obtain ⟨col, hcol⟩ := hcol_sub Finset.univ
  exact ⟨col, fun u w hadj => hcol u (mem_univ u) w (mem_univ w) hadj⟩

/-- **Corollary 3.5(4):** `J_max(G)` is `K_{T, 2}`-free. -/
theorem J_max_free {n : ℕ} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (Z₀ Z₁ : Finset (Fin n)) (hne : Z₀ ≠ Z₁)
    (u : Fin (k ^ (P.M_max + 1)) → Fin n)
    (hinj : Function.Injective u) :
    ¬ (∀ m, P.J_max G k (u m) Z₀ ∧ P.J_max G k (u m) Z₁) := by
  classical
  intro hJ
  have hk_pos : 0 < k := by have := P.two_le_Q₀; have := P.two_le_L; omega
  have hT_pos : 0 < k ^ (P.M_max + 1) := Nat.pow_pos hk_pos
  have hWne : (Z₀ ∪ Z₁).Nonempty :=
    ((hJ ⟨0, hT_pos⟩).1.1.1.1).mono subset_union_left
  refine P.family_lemma hG hk1 hk2 (fun m => nbrs G (u m)) (Z₀ ∪ Z₁) hWne
    (fun m => union_subset (hJ m).1.2.1 (hJ m).2.2.1) ?_ ?_ ?_
  · intro m Y _ _
    exact ⟨u m, fun y _ => (mem_nbrs G (u m) y).symm⟩
  · intro X hX hWX m₁ _ hsub1 _
    by_cases hXZ₀ : X = Z₀
    · have hZ₁_ssub : Z₁ ⊂ Z₀ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hXZ₀ ▸ (subset_union_right.trans hWX), hne.symm⟩
      exact absurd ⟨Z₀, (hJ m₁).1.1, hZ₁_ssub, (hJ m₁).1.2.1⟩ (hJ m₁).2.2.2
    · have hZ₀_ssub : Z₀ ⊂ X :=
        Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left.trans hWX, Ne.symm hXZ₀⟩
      exact absurd ⟨X, hX, hZ₀_ssub, hsub1⟩ (hJ m₁).1.2.2
  · intro Y Z _ _ _ hsmall
    have hle : (Finset.univ.filter (fun m => ∀ y ∈ Y, y ∈ nbrs G (u m) ↔ y ∈ Z)).card ≤
        (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ Z)).card := by
      refine Finset.card_le_card_of_injOn u (fun m hm => ?_) (fun m₁ _ m₂ _ heq => hinj heq)
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hm ⊢
      intro y hy
      exact (mem_nbrs G (u m) y).symm.trans (hm y hy)
    exact lt_of_le_of_lt hle hsmall

end Params

end MS2601Conj16
