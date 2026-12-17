module

public import Defs
public import Ramsey
public import FOBuilder
public import CNFPoset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# NoCoding: Elementary Finite No-Coding Lemma (Lemma 4.1)

Formalization of Lemma 4.1 (Elementary Finite No-Coding):
For every `(H_{t₀}, M̄_{t₀}, K_{c₀}^irrefl)`-free monadically dependent class `C`, there exist
finite thresholds `k₀ ≥ M_neq` and `M₀ ≥ 3` such that for every 3-way partition of `P.Idx` into
`(Const, Xi, Zeta)`, no `G ∈ C` admits `M₀ × M₀` pairwise distinct sets
`X_{u, v} = thetaSet G (merge c₀ ξ_u ζ_v) ∈ SFamily G k₀`.
-/

namespace MS2601Conj16

/-- A 3-way partition of `P.Idx`, represented as a labeling into `Fin 3`
(`0 = Const`, `1 = Xi`, `2 = Zeta`). -/
abbrev IdxPart (P : Params) : Type := P.Idx → Fin 3

/-- Assemble a `θ`-parameter tuple from a `Const` assignment `c₀`, a `Xi` assignment `ξ`,
and a `Zeta` assignment `ζ` according to partition `part`. -/
def mergeTuple {P : Params} {V : Type*} (part : IdxPart P)
    (c₀ ξ ζ : P.Idx → V) : P.Idx → V :=
  fun i => match part i with
    | 0 => c₀ i
    | 1 => ξ i
    | 2 => ζ i

/-- The 4-color symmetric, non-copying, equality-free `∃⁺`-transduction `T_sub` used in
Lemma 4.1 (`colors = 4`: `0 = U_L`, `1 = U_R`, `2 = U_D`, `3 = U_E`). -/
def T_sub : GraphTransduction where
  colors := 4
  domain := colBF (0 : Fin 4) (fvar 0)
  edge :=
    let psi (x x' : (coloredGraphLanguage 4).Term (Fin 2 ⊕ Fin 0)) :
        (coloredGraphLanguage 4).BoundedFormula (Fin 2) 0 :=
      exN 3 (
        colBF (1 : Fin 4) (newVar 0) ⊓
        colBF (2 : Fin 4) (newVar 1) ⊓
        colBF (3 : Fin 4) (newVar 2) ⊓
        adjBF (liftTerm 3 x') (newVar 1) ⊓
        adjBF (newVar 0) (newVar 1) ⊓
        adjBF (liftTerm 3 x) (newVar 2) ⊓
        adjBF (newVar 0) (newVar 2))
    psi (fvar 0) (fvar 1) ⊔ psi (fvar 1) (fvar 0)

/-! ## Internal Helpers: Pigeonhole, Order Types, Truth-Table Collapse, and Transduction -/

/-- Sum bound over a finite set: if `g b ≤ c` for all `b ∈ B`, then `∑ b ∈ B, g b ≤ B.card * c`. -/
private lemma sum_le_card_mul {β : Type*} [DecidableEq β] (B : Finset β) (g : β → ℕ) (c : ℕ)
    (h : ∀ b ∈ B, g b ≤ c) : ∑ b ∈ B, g b ≤ B.card * c := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    rw [Finset.sum_insert hbs, Finset.card_insert_of_notMem hbs, Nat.add_mul, Nat.one_mul]
    have hb := h b (Finset.mem_insert_self b s)
    have hs := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

/-- Fiberwise pigeonhole principle: if `f` maps `A` into `B` and `(r - 1) * |B| + 1 ≤ |A|` with
`r ≥ 1`, then some fiber over `b ∈ B` has size at least `r`. -/
private lemma exists_fiber_card_ge {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (f : α → β)
    (hf : ∀ a ∈ A, f a ∈ B) (r : ℕ) (hr : 1 ≤ r)
    (hcard : (r - 1) * B.card + 1 ≤ A.card) :
    ∃ b ∈ B, r ≤ (A.filter (fun a => f a = b)).card := by
  by_contra h
  push Not at h
  have hle : ∀ b ∈ B, (A.filter (fun a => f a = b)).card ≤ r - 1 := fun b hb => by
    have := h b hb; omega
  have hsum : A.card = ∑ b ∈ B, (A.filter (fun a => f a = b)).card :=
    Finset.card_eq_sum_card_fiberwise hf
  have hbound : ∑ b ∈ B, (A.filter (fun a => f a = b)).card ≤ B.card * (r - 1) :=
    sum_le_card_mul B _ (r - 1) hle
  rw [mul_comm] at hbound
  omega

/-- Two strictly increasing pairs have the same order type. -/
private lemma sameOrderType_pair_lt {m : ℕ} {a b c d : Fin m} (h1 : a < b) (h2 : c < d) :
    SameOrderType ![a, b] ![c, d] := by
  intro s t
  match s, t with
  | ⟨0, _⟩, ⟨0, _⟩ => simp
  | ⟨0, _⟩, ⟨1, _⟩ =>
    change a ≤ b ↔ c ≤ d
    exact ⟨fun _ => le_of_lt h2, fun _ => le_of_lt h1⟩
  | ⟨1, _⟩, ⟨0, _⟩ =>
    change b ≤ a ↔ d ≤ c
    exact ⟨fun h => (not_le_of_gt h1 h).elim, fun h => (not_le_of_gt h2 h).elim⟩
  | ⟨1, _⟩, ⟨1, _⟩ => simp

/-- Two equal pairs have the same order type. -/
private lemma sameOrderType_pair_eq {m : ℕ} (a c : Fin m) :
    SameOrderType ![a, a] ![c, c] := by
  intro s t
  match s, t with
  | ⟨0, _⟩, ⟨0, _⟩ => simp
  | ⟨0, _⟩, ⟨1, _⟩ => simp
  | ⟨1, _⟩, ⟨0, _⟩ => simp
  | ⟨1, _⟩, ⟨1, _⟩ => simp

/-- Two strictly decreasing pairs have the same order type. -/
private lemma sameOrderType_pair_gt {m : ℕ} {a b c d : Fin m} (h1 : b < a) (h2 : d < c) :
    SameOrderType ![a, b] ![c, d] := by
  intro s t
  match s, t with
  | ⟨0, _⟩, ⟨0, _⟩ => simp
  | ⟨0, _⟩, ⟨1, _⟩ =>
    change a ≤ b ↔ c ≤ d
    exact ⟨fun h => (not_le_of_gt h1 h).elim, fun h => (not_le_of_gt h2 h).elim⟩
  | ⟨1, _⟩, ⟨0, _⟩ =>
    change b ≤ a ↔ d ≤ c
    exact ⟨fun _ => le_of_lt h2, fun _ => le_of_lt h1⟩
  | ⟨1, _⟩, ⟨1, _⟩ => simp

/-- Reflexivity of `SameOrderType`. -/
private lemma sameOrderType_refl {α : Type*} [LinearOrder α] {ℓ : ℕ} (a : Fin ℓ → α) :
    SameOrderType a a :=
  fun _ _ => Iff.rfl

/-- **Truth-table collapse (Lemma 4.1, Step 2):** For a homogeneous `Fin m × Fin m` family of
`k₀`-realizable `θ`-definable sets with `w a b ∈ θ(z a b') ↔ b' = b`, the membership relation
`w a b ∈ θ(z a' b')` collapses to either point-type (`a = a' ∧ b = b'`) or slice-type (`b = b'`). -/
private lemma truth_table_collapse {P : Params} {n m k₀ : ℕ} {G : PRGraph (Fin n)}
    (hGfree : P.IsForbiddenFree G)
    (hm_Lθ : P.L_θ ≤ m) (hm_Mneq : P.M_neq ≤ m) (hk₀_Mneq : P.M_neq ≤ k₀)
    (z : Fin m → Fin m → P.Idx → Fin n) (w : Fin m → Fin m → Fin n)
    (hreal : ∀ a b : Fin m, Params.RealK G k₀ (P.thetaSet G (z a b)))
    (hsame : ∀ a b b' : Fin m, w a b ∈ P.thetaSet G (z a b') ↔ b' = b)
    (hhom : ∀ a₁ a₂ a₁' a₂' b₁ b₂ b₁' b₂' : Fin m,
      SameOrderType ![a₁, a₂] ![a₁', a₂'] → SameOrderType ![b₁, b₂] ![b₁', b₂'] →
      (w a₁ b₁ ∈ P.thetaSet G (z a₂ b₂) ↔ w a₁' b₁' ∈ P.thetaSet G (z a₂' b₂'))) :
    (∀ a a' b b' : Fin m, w a b ∈ P.thetaSet G (z a' b') ↔ a = a' ∧ b = b') ∨
    (∀ a a' b b' : Fin m, w a b ∈ P.thetaSet G (z a' b') ↔ b = b') := by
  have hm4 : 4 ≤ m := le_trans P.four_le_L_θ hm_Lθ
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 < i1 := by simp [i0, i1]
  -- For any fixed (b₀, b₀'), the off-diagonal bits (a < a') and (a' < a) agree by Lemma 3.2(1).
  have hoff_eq : ∀ b₀ b₀' : Fin m,
      (w i0 b₀ ∈ P.thetaSet G (z i1 b₀') ↔ w i1 b₀ ∈ P.thetaSet G (z i0 b₀')) := by
    intro b₀ b₀'
    constructor
    · intro hlt
      by_contra hgt
      have hbad :
          (∀ i j : Fin P.L_θ, j < i →
            w (Fin.castLE hm_Lθ j) b₀ ∈ P.thetaSet G (z (Fin.castLE hm_Lθ i) b₀')) ∧
          (∀ i j : Fin P.L_θ, i < j →
            w (Fin.castLE hm_Lθ j) b₀ ∉ P.thetaSet G (z (Fin.castLE hm_Lθ i) b₀')) := by
        refine ⟨fun i j hji => ?_, fun i j hij => ?_⟩
        · have hji' : Fin.castLE hm_Lθ j < Fin.castLE hm_Lθ i := hji
          exact (hhom _ _ i0 i1 b₀ b₀' b₀ b₀' (sameOrderType_pair_lt hji' hi01)
            (sameOrderType_refl _)).mpr hlt
        · have hij' : Fin.castLE hm_Lθ i < Fin.castLE hm_Lθ j := hij
          intro hmem
          exact hgt ((hhom _ _ i1 i0 b₀ b₀' b₀ b₀' (sameOrderType_pair_gt hij' hi01)
            (sameOrderType_refl _)).mp hmem)
      exact P.no_theta_offdiag_ladder_swapped hGfree
        (fun i => z (Fin.castLE hm_Lθ i) b₀') (fun j => w (Fin.castLE hm_Lθ j) b₀) hbad
    · intro hgt
      by_contra hlt
      have hbad :
          (∀ i j : Fin P.L_θ, i < j →
            w (Fin.castLE hm_Lθ j) b₀ ∈ P.thetaSet G (z (Fin.castLE hm_Lθ i) b₀')) ∧
          (∀ i j : Fin P.L_θ, j < i →
            w (Fin.castLE hm_Lθ j) b₀ ∉ P.thetaSet G (z (Fin.castLE hm_Lθ i) b₀')) := by
        refine ⟨fun i j hij => ?_, fun i j hji => ?_⟩
        · have hij' : Fin.castLE hm_Lθ i < Fin.castLE hm_Lθ j := hij
          exact (hhom _ _ i1 i0 b₀ b₀' b₀ b₀' (sameOrderType_pair_gt hij' hi01)
            (sameOrderType_refl _)).mpr hgt
        · have hji' : Fin.castLE hm_Lθ j < Fin.castLE hm_Lθ i := hji
          intro hmem
          exact hlt ((hhom _ _ i0 i1 b₀ b₀' b₀ b₀' (sameOrderType_pair_lt hji' hi01)
            (sameOrderType_refl _)).mp hmem)
      exact P.no_theta_offdiag_ladder hGfree
        (fun i => z (Fin.castLE hm_Lθ i) b₀') (fun j => w (Fin.castLE hm_Lθ j) b₀) hbad
  -- For b₀ ≠ b₀', the off-diagonal bit must be false by Real_k₀ + Lemma 3.1(2).
  have hneq_false : ∀ a a' b₀ b₀' : Fin m, b₀ ≠ b₀' → w a b₀ ∉ P.thetaSet G (z a' b₀') := by
    intro a a' b₀ b₀' hbne
    have hlt_false : w i0 b₀ ∉ P.thetaSet G (z i1 b₀') := by
      intro hlt
      have hgt : w i1 b₀ ∈ P.thetaSet G (z i0 b₀') := (hoff_eq b₀ b₀').mp hlt
      have hall : ∀ u u' : Fin m, w u b₀ ∈ P.thetaSet G (z u' b₀') ↔ u ≠ u' := by
        intro u u'
        rcases lt_trichotomy u u' with h | rfl | h
        · exact ⟨fun _ => ne_of_lt h, fun _ =>
            (hhom _ _ i0 i1 b₀ b₀' b₀ b₀' (sameOrderType_pair_lt h hi01)
              (sameOrderType_refl _)).mpr hlt⟩
        · constructor
          · intro hm
            exact (hbne ((hsame u b₀ b₀').mp hm).symm).elim
          · intro hne; exact (hne rfl).elim
        · exact ⟨fun _ => ne_of_gt h, fun _ =>
            (hhom _ _ i1 i0 b₀ b₀' b₀ b₀' (sameOrderType_pair_gt h hi01)
              (sameOrderType_refl _)).mpr hgt⟩
      -- Realize the co-matching via RealK G k₀
      let emb : Fin P.M_neq → Fin m := Fin.castLE hm_Mneq
      let Y : Finset (Fin n) := Finset.univ.image (fun j : Fin P.M_neq => w (emb j) b₀)
      have hMpos : 1 ≤ P.M_neq := P.one_le_M_neq
      have hY1 : 1 ≤ Y.card := by
        have hne : Y.Nonempty := ⟨w (emb ⟨0, hMpos⟩) b₀,
          Finset.mem_image.mpr ⟨⟨0, hMpos⟩, Finset.mem_univ _, rfl⟩⟩
        exact Finset.one_le_card.mpr hne
      have hYk : Y.card ≤ k₀ := by
        calc Y.card ≤ (Finset.univ : Finset (Fin P.M_neq)).card := Finset.card_image_le
          _ = P.M_neq := by simp
          _ ≤ k₀ := hk₀_Mneq
      have hex_u : ∀ i : Fin P.M_neq, ∃ u : Fin n,
          ∀ y ∈ Y, G.Adj u y ↔ y ∈ P.thetaSet G (z (emb i) b₀') := by
        intro i
        have hcard := (hreal (emb i) b₀').2 Y hY1 hYk
        have hpos : 0 < (by classical exact (Finset.univ.filter (fun u : Fin n =>
            ∀ y ∈ Y, G.Adj u y ↔ y ∈ P.thetaSet G (z (emb i) b₀'))).card) := by omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        classical
        exact ⟨u, (Finset.mem_filter.mp hu).2⟩
      choose u hu using hex_u
      apply P.no_coMatching_tuple hGfree u (fun j => w (emb j) b₀)
      intro i j
      have hmemY : w (emb j) b₀ ∈ Y := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      rw [hu i _ hmemY, hall (emb j) (emb i)]
      constructor
      · intro hne heq; exact hne (congrArg emb heq.symm)
      · intro hne heq; exact hne (Fin.castLE_injective hm_Mneq heq).symm
    have hgt_false : w i1 b₀ ∉ P.thetaSet G (z i0 b₀') := fun h => hlt_false ((hoff_eq b₀ b₀').mpr h)
    rcases lt_trichotomy a a' with h | rfl | h
    · intro hm
      exact hlt_false ((hhom _ _ i0 i1 b₀ b₀' b₀ b₀' (sameOrderType_pair_lt h hi01)
        (sameOrderType_refl _)).mp hm)
    · intro hm
      exact hbne ((hsame a b₀ b₀').mp hm).symm
    · intro hm
      exact hgt_false ((hhom _ _ i1 i0 b₀ b₀' b₀ b₀' (sameOrderType_pair_gt h hi01)
        (sameOrderType_refl _)).mp hm)
  -- Case split on the diagonal-slice off-diagonal bit `w i0 i0 ∈ θ(z i1 i0)`.
  by_cases hγ : w i0 i0 ∈ P.thetaSet G (z i1 i0)
  · right
    have hγ' : w i1 i0 ∈ P.thetaSet G (z i0 i0) := (hoff_eq i0 i0).mp hγ
    intro a a' b b'
    constructor
    · intro hm
      by_contra hbne
      exact hneq_false a a' b b' hbne hm
    · rintro rfl
      rcases lt_trichotomy a a' with h | rfl | h
      · exact (hhom _ _ i0 i1 b b i0 i0 (sameOrderType_pair_lt h hi01)
          (sameOrderType_pair_eq b i0)).mpr hγ
      · exact (hsame a b b).mpr rfl
      · exact (hhom _ _ i1 i0 b b i0 i0 (sameOrderType_pair_gt h hi01)
          (sameOrderType_pair_eq b i0)).mpr hγ'
  · left
    have hγ' : w i1 i0 ∉ P.thetaSet G (z i0 i0) := fun h => hγ ((hoff_eq i0 i0).mpr h)
    intro a a' b b'
    constructor
    · intro hm
      have hbb : b = b' := by
        by_contra hbne
        exact hneq_false a a' b b' hbne hm
      subst hbb
      refine ⟨?_, rfl⟩
      rcases lt_trichotomy a a' with h | rfl | h
      · exact (hγ ((hhom _ _ i0 i1 b b i0 i0 (sameOrderType_pair_lt h hi01)
          (sameOrderType_pair_eq b i0)).mp hm)).elim
      · rfl
      · exact (hγ' ((hhom _ _ i1 i0 b b i0 i0 (sameOrderType_pair_gt h hi01)
          (sameOrderType_pair_eq b i0)).mp hm)).elim
    · rintro ⟨rfl, rfl⟩
      exact (hsame a b b).mpr rfl

/-- **Point-case coordinate extraction (Lemma 4.1, Step 3a):** From a homogeneous point-type
witness family `pt u v ∈ X u' v' ↔ u = u' ∧ v = v'`, extract coordinate rows `x` and columns `w`
such that `G.Adj (x u') (pt u v) ↔ u' = u` and `G.Adj (w v') (pt u v) ↔ v' = v`. -/
private lemma extract_from_point {P : Params} {n m m₂ : ℕ} {G : PRGraph (Fin n)}
    (hGfree : P.IsForbiddenFree G)
    (hm₂ : m₂ ≤ m) (hm_Lθ : P.L_θ ≤ m)
    (part : IdxPart P) (c₀ : P.Idx → Fin n) (ξ ζ : Fin m → P.Idx → Fin n)
    (pt : Fin m → Fin m → Fin n)
    (hpt : ∀ u u' v v' : Fin m,
      pt u v ∈ P.thetaSet G (mergeTuple part c₀ (ξ u') (ζ v')) ↔ u = u' ∧ v = v')
    (hhom_adj : ∀ u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' : Fin m, ∀ i : P.Idx,
      SameOrderType ![u₁, u₂] ![u₁', u₂'] → SameOrderType ![v₁, v₂] ![v₁', v₂'] →
      (G.Adj (mergeTuple part c₀ (ξ u₂) (ζ v₂) i) (pt u₁ v₁) ↔
       G.Adj (mergeTuple part c₀ (ξ u₂') (ζ v₂') i) (pt u₁' v₁'))) :
    ∃ (x w : Fin m₂ → Fin n) (Y : Fin m₂ → Fin m₂ → Fin n),
      (∀ u' u v : Fin m₂, G.Adj (x u') (Y u v) ↔ u' = u) ∧
      (∀ v' u v : Fin m₂, G.Adj (w v') (Y u v) ↔ v' = v) := by
  have hm4 : 4 ≤ m := le_trans P.four_le_L_θ hm_Lθ
  have hm_L : P.L ≤ m := le_trans (le_of_lt P.L_lt_L_θ) hm_Lθ
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hi01 : i0 < i1 := by simp [i0, i1]
  have hi01_ne : i0 ≠ i1 := ne_of_lt hi01
  -- Extract γ* ∈ Xi (part γ* = 1) separating X(i0, i0) from X(i1, i0) at pt(i0, i0).
  have hmem00 : pt i0 i0 ∈ P.thetaSet G (mergeTuple part c₀ (ξ i0) (ζ i0)) :=
    (hpt i0 i0 i0 i0).mpr ⟨rfl, rfl⟩
  have hnot10 : pt i0 i0 ∉ P.thetaSet G (mergeTuple part c₀ (ξ i1) (ζ i0)) := by
    intro h; exact hi01_ne ((hpt i0 i1 i0 i0).mp h).1
  rw [P.mem_thetaSet] at hmem00 hnot10
  push Not at hnot10
  obtain ⟨r₁, hr₁⟩ := hnot10
  obtain ⟨j₁, hj₁⟩ := hmem00 r₁
  let γ : P.Idx := (r₁, j₁)
  have hγ_yes : G.Adj (mergeTuple part c₀ (ξ i0) (ζ i0) γ) (pt i0 i0) := hj₁
  have hγ_no : ¬ G.Adj (mergeTuple part c₀ (ξ i1) (ζ i0) γ) (pt i0 i0) := hr₁ j₁
  have hpart_γ : part γ = 1 := by
    have hne : mergeTuple part c₀ (ξ i0) (ζ i0) γ ≠ mergeTuple part c₀ (ξ i1) (ζ i0) γ := by
      intro heq; exact hγ_no (heq ▸ hγ_yes)
    unfold mergeTuple at hne
    match h : part γ with
    | ⟨0, _⟩ => simp [h] at hne
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => simp [h] at hne
  have hmerge_γ : ∀ u' v' : Fin m, mergeTuple part c₀ (ξ u') (ζ v') γ = ξ u' γ := by
    intro u' v'; simp [mergeTuple, hpart_γ]
  have hγ_eq : ∀ u v : Fin m, G.Adj (ξ u γ) (pt u v) := by
    intro u v
    rw [← hmerge_γ u v]
    exact (hhom_adj u u i0 i0 v v i0 i0 γ
      (sameOrderType_pair_eq u i0) (sameOrderType_pair_eq v i0)).mpr hγ_yes
  have hγ_lt : ∀ u u' v : Fin m, u < u' → ¬ G.Adj (ξ u' γ) (pt u v) := by
    intro u u' v hu
    rw [← hmerge_γ u' v]
    intro hadj
    exact hγ_no ((hhom_adj u u' i0 i1 v v i0 i0 γ
      (sameOrderType_pair_lt hu hi01) (sameOrderType_pair_eq v i0)).mp hadj)
  have hγ_gt_base : ¬ G.Adj (ξ i0 γ) (pt i1 i0) := by
    intro hgt
    have hgt' : G.Adj (mergeTuple part c₀ (ξ i0) (ζ i0) γ) (pt i1 i0) := by
      rwa [hmerge_γ i0 i0]
    have hhalf : ∀ u' u : Fin m, G.Adj (ξ u' γ) (pt u i0) ↔ u' ≤ u := by
      intro u' u
      rcases lt_trichotomy u' u with h | rfl | h
      · refine ⟨fun _ => le_of_lt h, fun _ => ?_⟩
        rw [← hmerge_γ u' i0]
        exact (hhom_adj u u' i1 i0 i0 i0 i0 i0 γ
          (sameOrderType_pair_gt h hi01) (sameOrderType_pair_eq i0 i0)).mpr hgt'
      · exact ⟨fun _ => le_rfl, fun _ => hγ_eq u' i0⟩
      · exact ⟨fun hadj => (hγ_lt u u' i0 h hadj).elim, fun hle => (not_le_of_gt h hle).elim⟩
    apply P.no_halfGraph_tuple hGfree
      (fun i : Fin P.L => ξ (Fin.castLE hm_L i) γ)
      (fun j : Fin P.L => pt (Fin.castLE hm_L j) i0)
    intro i j
    exact (hhalf (Fin.castLE hm_L i) (Fin.castLE hm_L j)).trans Iff.rfl
  have hγ_all : ∀ u' u v : Fin m, G.Adj (ξ u' γ) (pt u v) ↔ u' = u := by
    intro u' u v
    rcases lt_trichotomy u' u with h | rfl | h
    · constructor
      · intro hadj
        rw [← hmerge_γ u' v] at hadj
        have hbad := (hhom_adj u u' i1 i0 v v i0 i0 γ
          (sameOrderType_pair_gt h hi01) (sameOrderType_pair_eq v i0)).mp hadj
        rw [hmerge_γ i0 i0] at hbad
        exact (hγ_gt_base hbad).elim
      · intro heq; exact (ne_of_lt h heq).elim
    · exact ⟨fun _ => rfl, fun _ => hγ_eq u' v⟩
    · exact ⟨fun hadj => (hγ_lt u u' v h hadj).elim, fun heq => (ne_of_gt h heq).elim⟩
  -- Symmetrically extract δ* ∈ Zeta (part δ* = 2) separating X(i0, i0) from X(i0, i1) at pt(i0, i0).
  have hnot01 : pt i0 i0 ∉ P.thetaSet G (mergeTuple part c₀ (ξ i0) (ζ i1)) := by
    intro h; exact hi01_ne ((hpt i0 i0 i0 i1).mp h).2
  rw [P.mem_thetaSet] at hnot01
  push Not at hnot01
  obtain ⟨r₂, hr₂⟩ := hnot01
  obtain ⟨j₂, hj₂⟩ := hmem00 r₂
  let δ : P.Idx := (r₂, j₂)
  have hδ_yes : G.Adj (mergeTuple part c₀ (ξ i0) (ζ i0) δ) (pt i0 i0) := hj₂
  have hδ_no : ¬ G.Adj (mergeTuple part c₀ (ξ i0) (ζ i1) δ) (pt i0 i0) := hr₂ j₂
  have hpart_δ : part δ = 2 := by
    have hne : mergeTuple part c₀ (ξ i0) (ζ i0) δ ≠ mergeTuple part c₀ (ξ i0) (ζ i1) δ := by
      intro heq; exact hδ_no (heq ▸ hδ_yes)
    unfold mergeTuple at hne
    match h : part δ with
    | ⟨0, _⟩ => simp [h] at hne
    | ⟨1, _⟩ => simp [h] at hne
    | ⟨2, _⟩ => rfl
  have hmerge_δ : ∀ u' v' : Fin m, mergeTuple part c₀ (ξ u') (ζ v') δ = ζ v' δ := by
    intro u' v'; simp [mergeTuple, hpart_δ]
  have hδ_eq : ∀ u v : Fin m, G.Adj (ζ v δ) (pt u v) := by
    intro u v
    rw [← hmerge_δ u v]
    exact (hhom_adj u u i0 i0 v v i0 i0 δ
      (sameOrderType_pair_eq u i0) (sameOrderType_pair_eq v i0)).mpr hδ_yes
  have hδ_lt : ∀ u v v' : Fin m, v < v' → ¬ G.Adj (ζ v' δ) (pt u v) := by
    intro u v v' hv
    rw [← hmerge_δ u v']
    intro hadj
    exact hδ_no ((hhom_adj u u i0 i0 v v' i0 i1 δ
      (sameOrderType_pair_eq u i0) (sameOrderType_pair_lt hv hi01)).mp hadj)
  have hδ_gt_base : ¬ G.Adj (ζ i0 δ) (pt i0 i1) := by
    intro hgt
    have hgt' : G.Adj (mergeTuple part c₀ (ξ i0) (ζ i0) δ) (pt i0 i1) := by
      rwa [hmerge_δ i0 i0]
    have hhalf : ∀ v' v : Fin m, G.Adj (ζ v' δ) (pt i0 v) ↔ v' ≤ v := by
      intro v' v
      rcases lt_trichotomy v' v with h | rfl | h
      · refine ⟨fun _ => le_of_lt h, fun _ => ?_⟩
        rw [← hmerge_δ i0 v']
        exact (hhom_adj i0 i0 i0 i0 v v' i1 i0 δ
          (sameOrderType_pair_eq i0 i0) (sameOrderType_pair_gt h hi01)).mpr hgt'
      · exact ⟨fun _ => le_rfl, fun _ => hδ_eq i0 v'⟩
      · exact ⟨fun hadj => (hδ_lt i0 v v' h hadj).elim, fun hle => (not_le_of_gt h hle).elim⟩
    apply P.no_halfGraph_tuple hGfree
      (fun i : Fin P.L => ζ (Fin.castLE hm_L i) δ)
      (fun j : Fin P.L => pt i0 (Fin.castLE hm_L j))
    intro i j
    exact (hhalf (Fin.castLE hm_L i) (Fin.castLE hm_L j)).trans Iff.rfl
  have hδ_all : ∀ v' u v : Fin m, G.Adj (ζ v' δ) (pt u v) ↔ v' = v := by
    intro v' u v
    rcases lt_trichotomy v' v with h | rfl | h
    · constructor
      · intro hadj
        rw [← hmerge_δ u v'] at hadj
        have hbad := (hhom_adj u u i0 i0 v v' i1 i0 δ
          (sameOrderType_pair_eq u i0) (sameOrderType_pair_gt h hi01)).mp hadj
        rw [hmerge_δ i0 i0] at hbad
        exact (hδ_gt_base hbad).elim
      · intro heq; exact (ne_of_lt h heq).elim
    · exact ⟨fun _ => rfl, fun _ => hδ_eq u v'⟩
    · exact ⟨fun hadj => (hδ_lt u v v' h hadj).elim, fun heq => (ne_of_gt h heq).elim⟩
  -- Restrict to Fin m₂.
  let e₂ : Fin m₂ → Fin m := Fin.castLE hm₂
  refine ⟨fun u => ξ (e₂ u) γ, fun v => ζ (e₂ v) δ, fun u v => pt (e₂ u) (e₂ v), ?_, ?_⟩
  · intro u' u v
    rw [hγ_all]
    exact ⟨fun h => Fin.castLE_injective hm₂ h, fun h => congrArg e₂ h⟩
  · intro v' u v
    rw [hδ_all]
    exact ⟨fun h => Fin.castLE_injective hm₂ h, fun h => congrArg e₂ h⟩

/-- **Transducing `F₀` via `T_sub` (Lemma 4.1, Step 3 conclusion):** Given `x, w, Y` satisfying
`G.Adj (x u') (Y u v) ↔ u' = u` and `G.Adj (w v') (Y u v) ↔ v' = v`, the 4-color transduction
`T_sub` realizes `F₀` inside `G`. -/
private lemma realize_T_sub_of_encoding {n m₂ : ℕ} {G : PRGraph (Fin n)} {F₀ : PRGraph (Fin m₂)}
    (x w : Fin m₂ → Fin n) (Y : Fin m₂ → Fin m₂ → Fin n)
    (hxY : ∀ u' u v : Fin m₂, G.Adj (x u') (Y u v) ↔ u' = u)
    (hwY : ∀ v' u v : Fin m₂, G.Adj (w v') (Y u v) ↔ v' = v) :
    ∃ (col : Fin T_sub.colors → Set (Fin n)) (f : Fin m₂ ↪ Fin n),
      (∀ v : Fin n, v ∈ Set.range f ↔ RealizeIn G col T_sub.domain ![v]) ∧
      ∀ u v : Fin m₂, F₀.Adj u v ↔ RealizeIn G col T_sub.edge ![f u, f v] := by
  have hx_inj : Function.Injective x := by
    intro u u' h
    have hadj : G.Adj (x u') (Y u u) := h ▸ (hxY u u u).mpr rfl
    exact ((hxY u' u u).mp hadj).symm
  let f : Fin m₂ ↪ Fin n := ⟨x, hx_inj⟩
  let col : Fin 4 → Set (Fin n)
    | 0 => Set.range x
    | 1 => Set.range w
    | 2 => {v | ∃ a : Fin m₂, Y a a = v}
    | 3 => {v | ∃ b c : Fin m₂, F₀.Adj b c ∧ Y b c = v}
  refine ⟨col, f, ?_, ?_⟩
  · intro v
    change v ∈ Set.range x ↔ RealizeIn G col (colBF (0 : Fin 4) (fvar 0)) ![v]
    simp [RealizeIn, FirstOrder.Language.Formula.Realize, col]
  · -- Evaluate the inner formula `psi`
    have hpsi : ∀ (a b : Fin m₂),
        letI := coloredGraphStructure G col
        (exN (n := 0) 3 (
          colBF (1 : Fin 4) (newVar 0) ⊓
          colBF (2 : Fin 4) (newVar 1) ⊓
          colBF (3 : Fin 4) (newVar 2) ⊓
          adjBF (liftTerm 3 (fvar (1 : Fin 2))) (newVar 1) ⊓
          adjBF (newVar 0) (newVar 1) ⊓
          adjBF (liftTerm 3 (fvar (0 : Fin 2))) (newVar 2) ⊓
          adjBF (newVar 0) (newVar 2))).Realize ![x a, x b] (default : Fin 0 → Fin n) ↔ F₀.Adj a b := by
      intro a b
      let := coloredGraphStructure G col
      rw [realize_exN]
      simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF, realize_adjBF,
        realize_liftTerm, FirstOrder.Language.Term.realize_var, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ⟨ys, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩
        rcases h1 with ⟨v, hv⟩
        rcases h2 with ⟨a', ha'⟩
        rcases h3 with ⟨b', c', hFbc, hYbc⟩
        rw [← ha'] at h4 h5
        rw [← hv] at h5 h7
        rw [← hYbc] at h6 h7
        have hb : b = a' := (hxY b a' a').mp h4
        have hv' : v = a' := (hwY v a' a').mp h5
        have ha : a = b' := (hxY a b' c').mp h6
        have hc : v = c' := (hwY v b' c').mp h7
        rw [ha, hb, ← hv', hc]
        exact hFbc
      · intro hFab
        refine ⟨![w b, Y b b, Y a b], ?_⟩
        refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact ⟨b, rfl⟩
        · exact ⟨b, rfl⟩
        · exact ⟨a, b, hFab, rfl⟩
        · exact (hxY b b b).mpr rfl
        · exact (hwY b b b).mpr rfl
        · exact (hxY a a b).mpr rfl
        · exact (hwY b a b).mpr rfl
    have hpsi_swap : ∀ (a b : Fin m₂),
        letI := coloredGraphStructure G col
        (exN (n := 0) 3 (
          colBF (1 : Fin 4) (newVar 0) ⊓
          colBF (2 : Fin 4) (newVar 1) ⊓
          colBF (3 : Fin 4) (newVar 2) ⊓
          adjBF (liftTerm 3 (fvar (0 : Fin 2))) (newVar 1) ⊓
          adjBF (newVar 0) (newVar 1) ⊓
          adjBF (liftTerm 3 (fvar (1 : Fin 2))) (newVar 2) ⊓
          adjBF (newVar 0) (newVar 2))).Realize ![x a, x b] (default : Fin 0 → Fin n) ↔ F₀.Adj b a := by
      intro a b
      let := coloredGraphStructure G col
      rw [realize_exN]
      simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF, realize_adjBF,
        realize_liftTerm, FirstOrder.Language.Term.realize_var, Sum.elim_inl,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · rintro ⟨ys, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩
        rcases h1 with ⟨v, hv⟩
        rcases h2 with ⟨a', ha'⟩
        rcases h3 with ⟨b', c', hFbc, hYbc⟩
        rw [← ha'] at h4 h5
        rw [← hv] at h5 h7
        rw [← hYbc] at h6 h7
        have ha : a = a' := (hxY a a' a').mp h4
        have hv' : v = a' := (hwY v a' a').mp h5
        have hb : b = b' := (hxY b b' c').mp h6
        have hc : v = c' := (hwY v b' c').mp h7
        rw [hb, ha, ← hv', hc]
        exact hFbc
      · intro hFba
        refine ⟨![w a, Y a a, Y b a], ?_⟩
        refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · exact ⟨a, rfl⟩
        · exact ⟨a, rfl⟩
        · exact ⟨b, a, hFba, rfl⟩
        · exact (hxY a a a).mpr rfl
        · exact (hwY a a a).mpr rfl
        · exact (hxY b b a).mpr rfl
        · exact (hwY a b a).mpr rfl
    intro u v
    change F₀.Adj u v ↔ RealizeIn G col T_sub.edge ![x u, x v]
    unfold RealizeIn FirstOrder.Language.Formula.Realize T_sub
    dsimp only
    let := coloredGraphStructure G col
    rw [FirstOrder.Language.BoundedFormula.realize_sup, hpsi u v, hpsi_swap u v]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => F₀.symm h')⟩

/-! ## Main Theorem: Elementary Finite No-Coding (Lemma 4.1) -/

/-- **Lemma 4.1 (Elementary Finite No-Coding).** -/
theorem no_coding (P : Params) (C : GraphClass)
    (hCfree : ∀ n G, C n G → P.IsForbiddenFree G)
    (hMD : MonadicallyDependent C) :
    ∃ k₀ M₀ : ℕ, P.M_neq ≤ k₀ ∧ 3 ≤ M₀ ∧
      ∀ (n : ℕ) (G : PRGraph (Fin n)), C n G →
        ∀ (part : IdxPart P) (c₀ : P.Idx → Fin n)
          (ξ ζ : Fin M₀ → P.Idx → Fin n),
          (∀ u v : Fin M₀, P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ v)) ∈ P.SFamily G k₀) →
          ¬ Function.Injective (fun p : Fin M₀ × Fin M₀ =>
              P.thetaSet G (mergeTuple part c₀ (ξ p.1) (ζ p.2))) := by
  classical
  -- Step 1: Handle empty class `C` vacuously.
  by_cases hCne : ∃ n G, C n G
  swap
  · exact ⟨P.M_neq, 3, le_rfl, le_rfl, fun n G hG => (hCne ⟨n, G, hG⟩).elim⟩
  obtain ⟨n₀, G₀, hG₀⟩ := hCne
  -- Step 2: Extract a finite simple graph `F₀` not realized by `T_sub` from `C`, with `1 ≤ m₂`.
  have hnotReal : ¬ RealizesTransduction T_sub C allSimpleGraphs :=
    fun h => hMD ⟨T_sub, h⟩
  have hex_F₀ : ∃ (m₂ : ℕ) (F₀ : PRGraph (Fin m₂)), allSimpleGraphs m₂ F₀ ∧
      ¬ ∃ (n : ℕ) (G : PRGraph (Fin n)), C n G ∧
        ∃ (col : Fin T_sub.colors → Set (Fin n)) (f : Fin m₂ ↪ Fin n),
          (∀ x : Fin n, x ∈ Set.range f ↔ RealizeIn G col T_sub.domain ![x]) ∧
          ∀ u v : Fin m₂, F₀.Adj u v ↔ RealizeIn G col T_sub.edge ![f u, f v] := by
    by_contra h
    apply hnotReal
    intro m₂ F₀ hF₀
    by_contra h'
    exact h ⟨m₂, F₀, hF₀, h'⟩
  obtain ⟨m₂, F₀, hF₀_simp, hF₀_notReal⟩ := hex_F₀
  have hm₂_pos : 1 ≤ m₂ := by
    by_contra hm₂0
    have hm₂_eq : m₂ = 0 := by omega
    subst hm₂_eq
    apply hF₀_notReal
    refine ⟨n₀, G₀, hG₀, fun _ => ∅, ⟨Fin.elim0, fun a => a.elim0⟩, ?_, fun u => u.elim0⟩
    intro x
    constructor
    · rintro ⟨a, _⟩; exact a.elim0
    · intro hx
      let col₀ : Fin 4 → Set (Fin n₀) := fun _ => ∅
      have hx' : RealizeIn G₀ col₀ (colBF (0 : Fin 4) (fvar 0)) ![x] := hx
      simp [RealizeIn, FirstOrder.Language.Formula.Realize, col₀] at hx'
  -- Step 3: Set explicit finite constants.
  let m : ℕ := max (max m₂ P.L_θ) P.M_neq
  have hm₂ : m₂ ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have hm_Lθ : P.L_θ ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have hm_Mneq : P.M_neq ≤ m := le_max_right _ _
  let k₀ : ℕ := 2 * m
  have hk₀_Mneq : P.M_neq ≤ k₀ := by omega
  have hk₀_m₂ : 2 * m₂ ≤ k₀ := by omega
  let Col : Type := Bool × Bool × (P.Idx → Bool) × (P.Idx → Bool)
  let N₂ : ℕ := bipartiteRamseyNumber Col 2 m
  have hN₂_pos : 1 ≤ N₂ := by
    have : Nonempty (OrderType 2 × OrderType 2 → Col) :=
      ⟨fun _ => (false, false, fun _ => false, fun _ => false)⟩
    obtain ⟨_, hle⟩ := (hypergraphRamseyProp_hypergraphRamseyNumber (2 * 2)
      (fun (_ : OrderType 2 × OrderType 2 → Col) => 2 * m + 2 * 2)).exists_le
    change 2 * m + 2 * 2 ≤ N₂ at hle
    omega
  let R₁ : ℕ := P.S_grav N₂
  have hR₁_pos : 1 ≤ R₁ := Nat.one_le_two_pow
  let C₁ : ℕ := (N₂ - 1) * Nat.choose R₁ N₂ + 1
  let C₀ : ℕ := P.S_grav C₁
  let M₀ : ℕ := max 3 (max C₀ ((R₁ - 1) * Nat.choose C₀ C₁ + 1))
  have hM₀_3 : 3 ≤ M₀ := le_max_left _ _
  have hC₀_M₀ : C₀ ≤ M₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₀_pigeon : (R₁ - 1) * Nat.choose C₀ C₁ + 1 ≤ M₀ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨k₀, M₀, hk₀_Mneq, hM₀_3, ?_⟩
  intro n G hGC part c₀ ξ ζ hX_mem hX_inj
  have hGfree : P.IsForbiddenFree G := hCfree n G hGC
  let X : Fin M₀ → Fin M₀ → Finset (Fin n) :=
    fun u v => P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ v))
  -- Step 4a: Pass 1 (rows) — apply 1D Gravier matching on each row, then pigeonhole over C₁-subsets.
  have hpass1_row : ∀ u : Fin M₀,
      ∃ S : Finset (Fin C₀), S.card = C₁ ∧
        ∀ c ∈ S, ∃ y : Fin n, ∀ c' ∈ S, y ∈ X u (Fin.castLE hC₀_M₀ c') ↔ c' = c := by
    intro u
    let F_u : Finset (Finset (Fin n)) :=
      (Finset.univ : Finset (Fin C₀)).image (fun c => X u (Fin.castLE hC₀_M₀ c))
    have hinj_row : Function.Injective (fun c : Fin C₀ => X u (Fin.castLE hC₀_M₀ c)) := by
      intro c₁ c₂ heq
      have hp : (u, Fin.castLE hC₀_M₀ c₁) = (u, Fin.castLE hC₀_M₀ c₂) := hX_inj heq
      exact Fin.castLE_injective hC₀_M₀ (Prod.mk.inj hp).2
    have hF_u_mem : ∀ A ∈ F_u, A ∈ P.SFamily G k₀ := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨c, _, rfl⟩
      exact hX_mem u (Fin.castLE hC₀_M₀ c)
    have hF_u_card : P.S_grav C₁ ≤ F_u.card := by
      rw [Finset.card_image_of_injective _ hinj_row, Finset.card_univ, Fintype.card_fin]
    obtain ⟨X_r, y_r, hXr_mem, hXr_match⟩ :=
      P.gravier_matching_SFamily hGfree hk₀_Mneq F_u hF_u_mem hF_u_card
    have hex_c : ∀ i : Fin C₁, ∃ c : Fin C₀, X u (Fin.castLE hC₀_M₀ c) = X_r i := fun i => by
      rcases Finset.mem_image.mp (hXr_mem i) with ⟨c, _, hc⟩
      exact ⟨c, hc⟩
    choose cv hcv using hex_c
    have hcv_inj : Function.Injective cv := by
      intro i j hij
      have hXeq : X_r i = X_r j := by rw [← hcv i, ← hcv j, hij]
      have hyin : y_r j ∈ X_r i := hXeq ▸ (hXr_match j j).mpr rfl
      exact (hXr_match i j).mp hyin
    refine ⟨Finset.univ.image cv, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hcv_inj, Finset.card_univ, Fintype.card_fin]
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
      refine ⟨y_r j, fun c' hc' => ?_⟩
      rcases Finset.mem_image.mp hc' with ⟨i, _, rfl⟩
      rw [hcv i, hXr_match i j]
      exact ⟨fun h => congrArg cv h, fun h => hcv_inj h⟩
  choose S_row hS_row_card hy_row using hpass1_row
  let B₁ : Finset (Finset (Fin C₀)) := (Finset.univ : Finset (Fin C₀)).powersetCard C₁
  have hB₁_card : B₁.card = Nat.choose C₀ C₁ := by
    simp [B₁]
  have hS_in_B₁ : ∀ u ∈ (Finset.univ : Finset (Fin M₀)), S_row u ∈ B₁ := fun u _ =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_row_card u⟩
  have hcard1 : (R₁ - 1) * B₁.card + 1 ≤ (Finset.univ : Finset (Fin M₀)).card := by
    rw [hB₁_card, Finset.card_univ, Fintype.card_fin]
    exact hM₀_pigeon
  obtain ⟨Cols₁, hCols₁_mem, hRows₁_card_ge⟩ :=
    exists_fiber_card_ge (Finset.univ : Finset (Fin M₀)) B₁ S_row hS_in_B₁ R₁ hR₁_pos hcard1
  have hCols₁_card : Cols₁.card = C₁ := (Finset.mem_powersetCard.mp hCols₁_mem).2
  obtain ⟨Rows₁, hRows₁_sub, hRows₁_card⟩ :=
    Finset.exists_subset_card_eq hRows₁_card_ge
  have hRows₁_eq : ∀ u ∈ Rows₁, S_row u = Cols₁ := fun u hu =>
    (Finset.mem_filter.mp (hRows₁_sub hu)).2
  -- Step 4b: Pass 2 (cols) — apply 1D Gravier matching on each surviving column, then pigeonhole.
  have hpass2_col : ∀ c : Fin C₀,
      ∃ T : Finset (Fin M₀), T ⊆ Rows₁ ∧ T.card = N₂ ∧
        ∀ u ∈ T, ∃ z : Fin n, ∀ u' ∈ T, z ∈ X u' (Fin.castLE hC₀_M₀ c) ↔ u' = u := by
    intro c
    let F_c : Finset (Finset (Fin n)) := Rows₁.image (fun u => X u (Fin.castLE hC₀_M₀ c))
    have hinj_col : Function.Injective (fun u : Fin M₀ => X u (Fin.castLE hC₀_M₀ c)) := by
      intro u₁ u₂ heq
      have hp : (u₁, Fin.castLE hC₀_M₀ c) = (u₂, Fin.castLE hC₀_M₀ c) := hX_inj heq
      exact (Prod.mk.inj hp).1
    have hF_c_mem : ∀ A ∈ F_c, A ∈ P.SFamily G k₀ := by
      intro A hA
      rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
      exact hX_mem u (Fin.castLE hC₀_M₀ c)
    have hF_c_card : P.S_grav N₂ ≤ F_c.card := by
      rw [Finset.card_image_of_injective _ hinj_col, hRows₁_card]
    obtain ⟨X_c, z_c, hXc_mem, hXc_match⟩ :=
      P.gravier_matching_SFamily hGfree hk₀_Mneq F_c hF_c_mem hF_c_card
    have hex_u : ∀ i : Fin N₂, ∃ u ∈ Rows₁, X u (Fin.castLE hC₀_M₀ c) = X_c i := fun i => by
      rcases Finset.mem_image.mp (hXc_mem i) with ⟨u, hu, hXu⟩
      exact ⟨u, hu, hXu⟩
    choose ru hru_mem hru_eq using hex_u
    have hru_inj : Function.Injective ru := by
      intro i j hij
      have hXeq : X_c i = X_c j := by rw [← hru_eq i, ← hru_eq j, hij]
      have hzin : z_c j ∈ X_c i := hXeq ▸ (hXc_match j j).mpr rfl
      exact (hXc_match i j).mp hzin
    refine ⟨Finset.univ.image ru, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      exact hru_mem i
    · rw [Finset.card_image_of_injective _ hru_inj, Finset.card_univ, Fintype.card_fin]
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
      refine ⟨z_c j, fun u' hu' => ?_⟩
      rcases Finset.mem_image.mp hu' with ⟨i, _, rfl⟩
      rw [hru_eq i, hXc_match i j]
      exact ⟨fun h => congrArg ru h, fun h => hru_inj h⟩
  choose T_col hT_col_sub hT_col_card hz_col using hpass2_col
  let B₂ : Finset (Finset (Fin M₀)) := Rows₁.powersetCard N₂
  have hB₂_card : B₂.card = Nat.choose R₁ N₂ := by
    rw [Finset.card_powersetCard, hRows₁_card]
  have hT_in_B₂ : ∀ c ∈ Cols₁, T_col c ∈ B₂ := fun c _ =>
    Finset.mem_powersetCard.mpr ⟨hT_col_sub c, hT_col_card c⟩
  have hcard2 : (N₂ - 1) * B₂.card + 1 ≤ Cols₁.card := by
    rw [hB₂_card, hCols₁_card]
  obtain ⟨Rows₂, hRows₂_mem, hCols₂_card_ge⟩ :=
    exists_fiber_card_ge Cols₁ B₂ T_col hT_in_B₂ N₂ hN₂_pos hcard2
  have hRows₂_sub : Rows₂ ⊆ Rows₁ := (Finset.mem_powersetCard.mp hRows₂_mem).1
  have hRows₂_card : Rows₂.card = N₂ := (Finset.mem_powersetCard.mp hRows₂_mem).2
  obtain ⟨Cols₂, hCols₂_sub, hCols₂_card⟩ :=
    Finset.exists_subset_card_eq hCols₂_card_ge
  have hCols₂_sub₁ : Cols₂ ⊆ Cols₁ := fun c hc => (Finset.mem_filter.mp (hCols₂_sub hc)).1
  have hCols₂_eq : ∀ c ∈ Cols₂, T_col c = Rows₂ := fun c hc =>
    (Finset.mem_filter.mp (hCols₂_sub hc)).2
  -- Step 4c: Re-index `Rows₂ × Cols₂` onto `Fin N₂ × Fin N₂` and apply 2D Bipartite Ramsey.
  let eR : Fin N₂ ↪o Fin M₀ := Rows₂.orderEmbOfFin hRows₂_card
  let eC : Fin N₂ ↪o Fin C₀ := Cols₂.orderEmbOfFin hCols₂_card
  let ξ₂ : Fin N₂ → P.Idx → Fin n := fun u => ξ (eR u)
  let ζ₂ : Fin N₂ → P.Idx → Fin n := fun v => ζ (Fin.castLE hC₀_M₀ (eC v))
  let X₂ : Fin N₂ → Fin N₂ → Finset (Fin n) :=
    fun u v => P.thetaSet G (mergeTuple part c₀ (ξ₂ u) (ζ₂ v))
  have hex_y₂ : ∀ u v : Fin N₂, ∃ y : Fin n, ∀ v' : Fin N₂, y ∈ X₂ u v' ↔ v' = v := by
    intro u v
    have hu_R₁ : eR u ∈ Rows₁ := hRows₂_sub (Rows₂.orderEmbOfFin_mem hRows₂_card u)
    have hv_C₁ : eC v ∈ Cols₁ := hCols₂_sub₁ (Cols₂.orderEmbOfFin_mem hCols₂_card v)
    have hv_Su : eC v ∈ S_row (eR u) := (hRows₁_eq (eR u) hu_R₁).symm ▸ hv_C₁
    obtain ⟨y, hy⟩ := hy_row (eR u) (eC v) hv_Su
    refine ⟨y, fun v' => ?_⟩
    have hv'_Su : eC v' ∈ S_row (eR u) :=
      (hRows₁_eq (eR u) hu_R₁).symm ▸ hCols₂_sub₁ (Cols₂.orderEmbOfFin_mem hCols₂_card v')
    rw [show X₂ u v' = X (eR u) (Fin.castLE hC₀_M₀ (eC v')) from rfl, hy (eC v') hv'_Su]
    exact ⟨fun h => eC.injective h, fun h => congrArg eC h⟩
  choose y₂ hy₂ using hex_y₂
  have hex_z₂ : ∀ u v : Fin N₂, ∃ z : Fin n, ∀ u' : Fin N₂, z ∈ X₂ u' v ↔ u' = u := by
    intro u v
    have hu_R₂ : eR u ∈ Rows₂ := Rows₂.orderEmbOfFin_mem hRows₂_card u
    have hv_C₂ : eC v ∈ Cols₂ := Cols₂.orderEmbOfFin_mem hCols₂_card v
    have hu_Tv : eR u ∈ T_col (eC v) := (hCols₂_eq (eC v) hv_C₂).symm ▸ hu_R₂
    obtain ⟨z, hz⟩ := hz_col (eC v) (eR u) hu_Tv
    refine ⟨z, fun u' => ?_⟩
    have hu'_Tv : eR u' ∈ T_col (eC v) :=
      (hCols₂_eq (eC v) hv_C₂).symm ▸ Rows₂.orderEmbOfFin_mem hRows₂_card u'
    rw [show X₂ u' v = X (eR u') (Fin.castLE hC₀_M₀ (eC v)) from rfl, hz (eR u') hu'_Tv]
    exact ⟨fun h => eR.injective h, fun h => congrArg eR h⟩
  choose z₂ hz₂ using hex_z₂
  let colorFn : (Fin 2 → Fin N₂) → (Fin 2 → Fin N₂) → Col := fun a b =>
    (decide (y₂ (a 0) (b 0) ∈ X₂ (a 1) (b 1)),
     decide (z₂ (a 0) (b 0) ∈ X₂ (a 1) (b 1)),
     fun i => decide (G.Adj (mergeTuple part c₀ (ξ₂ (a 1)) (ζ₂ (b 1)) i) (y₂ (a 0) (b 0))),
     fun i => decide (G.Adj (mergeTuple part c₀ (ξ₂ (a 1)) (ζ₂ (b 1)) i) (z₂ (a 0) (b 0))))
  obtain ⟨φ, ψ, hhom⟩ := bipartite_ramsey (K := Col) 2 m (N := N₂) le_rfl colorFn
  let ξ₃ : Fin m → P.Idx → Fin n := fun u => ξ₂ (φ u)
  let ζ₃ : Fin m → P.Idx → Fin n := fun v => ζ₂ (ψ v)
  let X₃ : Fin m → Fin m → Finset (Fin n) :=
    fun u v => P.thetaSet G (mergeTuple part c₀ (ξ₃ u) (ζ₃ v))
  let y₃ : Fin m → Fin m → Fin n := fun u v => y₂ (φ u) (ψ v)
  let z₃ : Fin m → Fin m → Fin n := fun u v => z₂ (φ u) (ψ v)
  have hX₃_real : ∀ u v : Fin m, Params.RealK G k₀ (X₃ u v) := fun u v =>
    (hX_mem (eR (φ u)) (Fin.castLE hC₀_M₀ (eC (ψ v)))).1
  have hy₃_same : ∀ u v v' : Fin m, y₃ u v ∈ X₃ u v' ↔ v' = v := fun u v v' => by
    rw [show X₃ u v' = X₂ (φ u) (ψ v') from rfl, hy₂ (φ u) (ψ v) (ψ v')]
    exact ⟨fun h => ψ.injective h, fun h => congrArg ψ h⟩
  have hz₃_same : ∀ u u' v : Fin m, z₃ u v ∈ X₃ u' v ↔ u' = u := fun u u' v => by
    rw [show X₃ u' v = X₂ (φ u') (ψ v) from rfl, hz₂ (φ u) (ψ v) (φ u')]
    exact ⟨fun h => φ.injective h, fun h => congrArg φ h⟩
  -- Unpack the 4 components of homogeneity.
  have hhom_col : ∀ u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' : Fin m,
      SameOrderType ![u₁, u₂] ![u₁', u₂'] → SameOrderType ![v₁, v₂] ![v₁', v₂'] →
      colorFn (φ ∘ ![u₁, u₂]) (ψ ∘ ![v₁, v₂]) = colorFn (φ ∘ ![u₁', u₂']) (ψ ∘ ![v₁', v₂']) :=
    fun u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' hu hv => hhom _ _ _ _ hu hv
  have hhom_y : ∀ u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' : Fin m,
      SameOrderType ![u₁, u₂] ![u₁', u₂'] → SameOrderType ![v₁, v₂] ![v₁', v₂'] →
      (y₃ u₁ v₁ ∈ X₃ u₂ v₂ ↔ y₃ u₁' v₁' ∈ X₃ u₂' v₂') := by
    intro u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' hu hv
    have hc := congrArg Prod.fst (hhom_col u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' hu hv)
    simpa [colorFn, y₃, X₃, X₂, ξ₃, ζ₃] using congrArg (· = true) hc
  have hhom_z : ∀ u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' : Fin m,
      SameOrderType ![u₁, u₂] ![u₁', u₂'] → SameOrderType ![v₁, v₂] ![v₁', v₂'] →
      (z₃ u₁ v₁ ∈ X₃ u₂ v₂ ↔ z₃ u₁' v₁' ∈ X₃ u₂' v₂') := by
    intro u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' hu hv
    have hc := congrArg (fun c => c.2.1) (hhom_col u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' hu hv)
    simpa [colorFn, z₃, X₃, X₂, ξ₃, ζ₃] using congrArg (· = true) hc
  have hhom_y_adj : ∀ u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' : Fin m, ∀ i : P.Idx,
      SameOrderType ![u₁, u₂] ![u₁', u₂'] → SameOrderType ![v₁, v₂] ![v₁', v₂'] →
      (G.Adj (mergeTuple part c₀ (ξ₃ u₂) (ζ₃ v₂) i) (y₃ u₁ v₁) ↔
       G.Adj (mergeTuple part c₀ (ξ₃ u₂') (ζ₃ v₂') i) (y₃ u₁' v₁')) := by
    intro u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' i hu hv
    have hc := congrArg (fun c => c.2.2.1 i) (hhom_col u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' hu hv)
    simpa [colorFn, y₃, ξ₃, ζ₃] using congrArg (· = true) hc
  have hhom_z_adj : ∀ u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' : Fin m, ∀ i : P.Idx,
      SameOrderType ![u₁, u₂] ![u₁', u₂'] → SameOrderType ![v₁, v₂] ![v₁', v₂'] →
      (G.Adj (mergeTuple part c₀ (ξ₃ u₂) (ζ₃ v₂) i) (z₃ u₁ v₁) ↔
       G.Adj (mergeTuple part c₀ (ξ₃ u₂') (ζ₃ v₂') i) (z₃ u₁' v₁')) := by
    intro u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' i hu hv
    have hc := congrArg (fun c => c.2.2.2 i) (hhom_col u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' hu hv)
    simpa [colorFn, z₃, ξ₃, ζ₃] using congrArg (· = true) hc
  -- Step 5: Truth-table collapse for `y₃` and `z₃`.
  have hy_collapse := truth_table_collapse hGfree hm_Lθ hm_Mneq hk₀_Mneq
    (fun u v => mergeTuple part c₀ (ξ₃ u) (ζ₃ v)) y₃ hX₃_real hy₃_same hhom_y
  have hz_collapse := truth_table_collapse hGfree hm_Lθ hm_Mneq hk₀_Mneq
    (fun v u => mergeTuple part c₀ (ξ₃ u) (ζ₃ v)) (fun v u => z₃ u v)
    (fun v u => hX₃_real u v) (fun v u u' => hz₃_same u u' v)
    (fun v₁ v₂ v₁' v₂' u₁ u₂ u₁' u₂' hv hu => hhom_z u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' hu hv)
  -- Step 6: Construct `(x, w, Y)` realizing the bipartite encoding of `F₀` and contradict `hF₀_notReal`.
  have henc : ∃ (x w : Fin m₂ → Fin n) (Y : Fin m₂ → Fin m₂ → Fin n),
      (∀ u' u v : Fin m₂, G.Adj (x u') (Y u v) ↔ u' = u) ∧
      (∀ v' u v : Fin m₂, G.Adj (w v') (Y u v) ↔ v' = v) := by
    rcases hy_collapse with hYpoint | hYcol
    · exact extract_from_point hGfree hm₂ hm_Lθ part c₀ ξ₃ ζ₃ y₃ hYpoint hhom_y_adj
    · rcases hz_collapse with hZpoint | hZrow
      · exact extract_from_point hGfree hm₂ hm_Lθ part c₀ ξ₃ ζ₃ z₃
          (fun u u' v v' => (hZpoint v v' u u').trans and_comm) hhom_z_adj
      · -- Y-col and Z-row: set x u := z₃ u 0, w v := y₃ 0 v, and synthesize Y u v via RealK.
        have hm4 : 4 ≤ m := le_trans P.four_le_L_θ hm_Lθ
        let i0 : Fin m := ⟨0, by omega⟩
        let e₂ : Fin m₂ → Fin m := Fin.castLE hm₂
        let x : Fin m₂ → Fin n := fun u => z₃ (e₂ u) i0
        let w : Fin m₂ → Fin n := fun v => y₃ i0 (e₂ v)
        let S_test : Finset (Fin n) := (Finset.univ.image x) ∪ (Finset.univ.image w)
        have hS1 : 1 ≤ S_test.card := by
          have hne : S_test.Nonempty := ⟨x ⟨0, hm₂_pos⟩,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hm₂_pos⟩, Finset.mem_univ _, rfl⟩)⟩
          exact Finset.one_le_card.mpr hne
        have hSk : S_test.card ≤ k₀ := by
          calc S_test.card ≤ (Finset.univ.image x).card + (Finset.univ.image w).card :=
                Finset.card_union_le _ _
            _ ≤ (Finset.univ : Finset (Fin m₂)).card + (Finset.univ : Finset (Fin m₂)).card :=
                Nat.add_le_add Finset.card_image_le Finset.card_image_le
            _ = 2 * m₂ := by simp; omega
            _ ≤ k₀ := hk₀_m₂
        have hex_Y : ∀ u v : Fin m₂, ∃ y : Fin n,
            ∀ t ∈ S_test, G.Adj y t ↔ t ∈ X₃ (e₂ u) (e₂ v) := by
          intro u v
          have hcard := (hX₃_real (e₂ u) (e₂ v)).2 S_test hS1 hSk
          have hk₀_pos : 1 ≤ k₀ := le_trans P.one_le_M_neq hk₀_Mneq
          have hpos : 0 < (Finset.univ.filter (fun y : Fin n =>
              ∀ t ∈ S_test, G.Adj y t ↔ t ∈ X₃ (e₂ u) (e₂ v))).card := by omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          exact ⟨y, (Finset.mem_filter.mp hy).2⟩
        choose Y hY using hex_Y
        refine ⟨x, w, Y, ?_, ?_⟩
        · intro u' u v
          have hxmem : x u' ∈ S_test :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u', Finset.mem_univ _, rfl⟩)
          calc G.Adj (x u') (Y u v) ↔ G.Adj (Y u v) (x u') := ⟨fun h => G.symm h, fun h => G.symm h⟩
            _ ↔ x u' ∈ X₃ (e₂ u) (e₂ v) := hY u v (x u') hxmem
            _ ↔ e₂ u' = e₂ u := hZrow i0 (e₂ v) (e₂ u') (e₂ u)
            _ ↔ u' = u := ⟨fun h => Fin.castLE_injective hm₂ h, fun h => congrArg e₂ h⟩
        · intro v' u v
          have hwmem : w v' ∈ S_test :=
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v', Finset.mem_univ _, rfl⟩)
          calc G.Adj (w v') (Y u v) ↔ G.Adj (Y u v) (w v') := ⟨fun h => G.symm h, fun h => G.symm h⟩
            _ ↔ w v' ∈ X₃ (e₂ u) (e₂ v) := hY u v (w v') hwmem
            _ ↔ e₂ v' = e₂ v := hYcol i0 (e₂ u) (e₂ v') (e₂ v)
            _ ↔ v' = v := ⟨fun h => Fin.castLE_injective hm₂ h, fun h => congrArg e₂ h⟩
  obtain ⟨x, w, Y, hxY, hwY⟩ := henc
  exact hF₀_notReal ⟨n, G, hGC, realize_T_sub_of_encoding x w Y hxY hwY⟩

end MS2601Conj16
