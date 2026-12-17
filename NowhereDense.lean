module

public import Defs
public import Ramsey
public import FOBuilder
public import CNFPoset
public import NoCoding
public import HostGraph
public import HostFO
public import Subdivision
public import PathGrid

@[expose] public section

/-!
# NowhereDense: Direct Nowhere-Denseness of the 4-Sort Host Class (Theorem 4.3 Steps 3–6)

Formalization of Theorem 4.3 (Steps 3–6):
Given arbitrarily large `ProfileGrid`s of a fixed profile `(ℓ, s)` (`2 ≤ ℓ`), `2K`-homogenization,
Activity, Slide, Two-Slot `(TS)`, Index-Conservation `(IC)`, `Bind_L` `(BL)`, and `Subdivision` +
`HostFO` recover every finite simple graph `F₀` via a fixed FO-transduction, contradicting monadic
dependence and establishing `NowhereDense (hostClassRefl P k* C)`.
-/

namespace MS2601Conj16

open Finset

/-! ## 1. Sort-Tuple Utilities and Order-Type Helpers -/

private theorem HostSort3.arity_le_K (P : Params) (st : HostSort3) : st.arity P ≤ P.K := by
  cases st with
  | p0 => have := P.two_le_K; simp [HostSort3.arity]; omega
  | pS => simp [HostSort3.arity]
  | pTop => simp [HostSort3.arity]

private theorem HostSort3.zero_lt_arity (P : Params) (st : HostSort3) : 0 < st.arity P := by
  cases st with
  | p0 => simp [HostSort3.arity]
  | pS => have := P.two_le_K; simp [HostSort3.arity]; omega
  | pTop => have := P.two_le_K; simp [HostSort3.arity]; omega

/-- Cast a non-`p0` sort tuple `Fin (st.arity P) → Fin n` to a `θ`-parameter `P.Idx → Fin n`. -/
private noncomputable def toThetaArg (P : Params) {n : ℕ} {st : HostSort3}
    (c : Fin (st.arity P) → Fin n) (h : st ≠ .p0) : P.Idx → Fin n :=
  fun idx => c ⟨(P.idxEquiv.symm idx).val, by
    cases st with
    | p0 => exact absurd rfl h
    | pS => exact (P.idxEquiv.symm idx).isLt
    | pTop => exact (P.idxEquiv.symm idx).isLt⟩

private theorem validRep_iff_thetaSet (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    {st : HostSort3} (h : st ≠ .p0) (c : Fin (st.arity P) → Fin n) :
    st.ValidRep P G k c ↔ P.thetaSet G (toThetaArg P c h) ∈ P.SFamily G k := by
  cases st with
  | p0 => exact absurd rfl h
  | pS => rfl
  | pTop => rfl

private theorem bindMem_iff_thetaSet (P : Params) {n : ℕ} (G : PRGraph (Fin n))
    {st : HostSort3} (h : st ≠ .p0) (x : Fin n) (c : Fin (st.arity P) → Fin n) :
    st.BindMem P G x c ↔ x ∈ P.thetaSet G (toThetaArg P c h) := by
  cases st with
  | p0 => exact absurd rfl h
  | pS => rfl
  | pTop => rfl

private theorem eqRep_iff_thetaSet (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    {st : HostSort3} (h : st ≠ .p0) (c c' : Fin (st.arity P) → Fin n) :
    st.EqRep P G k c c' ↔
      st.ValidRep P G k c ∧ st.ValidRep P G k c' ∧
        P.thetaSet G (toThetaArg P c h) = P.thetaSet G (toThetaArg P c' h) := by
  cases st with
  | p0 => exact absurd rfl h
  | pS =>
    constructor
    · rintro ⟨h1, h2, heq⟩
      refine ⟨h1, h2, ?_⟩
      simp only [HostSort3.decode, HostVertex.set.injEq] at heq
      exact congrArg Subtype.val heq
    · rintro ⟨h1, h2, heq⟩
      refine ⟨h1, h2, ?_⟩
      simp only [HostSort3.decode, HostVertex.set.injEq]
      exact Subtype.ext heq
  | pTop =>
    constructor
    · rintro ⟨h1, h2, heq⟩
      refine ⟨h1, h2, ?_⟩
      simp only [HostSort3.decode, HostVertex.top.injEq] at heq
      exact congrArg Subtype.val heq
    · rintro ⟨h1, h2, heq⟩
      refine ⟨h1, h2, ?_⟩
      simp only [HostSort3.decode, HostVertex.top.injEq]
      exact Subtype.ext heq

private theorem bindMem_of_p0 (P : Params) {n : ℕ} (G : PRGraph (Fin n))
    {st : HostSort3} (h : st = .p0) (y : Fin n) (c : Fin (st.arity P) → Fin n) :
    st.BindMem P G y c ↔ c ⟨0, HostSort3.zero_lt_arity P st⟩ = y := by
  subst h; rfl

private theorem eqRep_of_p0 (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    {st : HostSort3} (h : st = .p0) (c c' : Fin (st.arity P) → Fin n) :
    st.EqRep P G k c c' ↔
      c ⟨0, HostSort3.zero_lt_arity P st⟩ = c' ⟨0, HostSort3.zero_lt_arity P st⟩ := by
  subst h
  constructor
  · rintro ⟨_, _, heq⟩
    simpa [HostSort3.decode] using heq
  · intro heq
    exact ⟨trivial, trivial, by simp [HostSort3.decode, heq]⟩

private theorem decode_eq_of_eq {P : Params} {n k : ℕ} {G : PRGraph (Fin n)} {st : HostSort3}
    {c c' : Fin (st.arity P) → Fin n} (h : c = c')
    (hc : st.ValidRep P G k c) (hc' : st.ValidRep P G k c') :
    st.decode P G k c hc = st.decode P G k c' hc' := by
  subst h; rfl

private theorem eqRep_refl_iff {P : Params} {n k : ℕ} {G : PRGraph (Fin n)} {st : HostSort3}
    {c : Fin (st.arity P) → Fin n} :
    st.EqRep P G k c c ↔ st.ValidRep P G k c :=
  ⟨fun ⟨h, _, _⟩ => h, fun h => ⟨h, h, rfl⟩⟩

private theorem eqRep_symm {P : Params} {n k : ℕ} {G : PRGraph (Fin n)} {st : HostSort3}
    {c c' : Fin (st.arity P) → Fin n} (h : st.EqRep P G k c c') :
    st.EqRep P G k c' c := by
  rcases h with ⟨h1, h2, heq⟩
  exact ⟨h2, h1, heq.symm⟩

private theorem eqRep_trans {P : Params} {n k : ℕ} {G : PRGraph (Fin n)} {st : HostSort3}
    {c₁ c₂ c₃ : Fin (st.arity P) → Fin n}
    (h12 : st.EqRep P G k c₁ c₂) (h23 : st.EqRep P G k c₂ c₃) :
    st.EqRep P G k c₁ c₃ := by
  rcases h12 with ⟨h1, h2, heq12⟩
  rcases h23 with ⟨h2', h3, heq23⟩
  exact ⟨h1, h3, heq12.trans heq23⟩

private theorem adjRep_of_eqRep {P : Params} {n k : ℕ} {G : PRGraph (Fin n)}
    {st st' : HostSort3} {c d : Fin (st.arity P) → Fin n} {c' d' : Fin (st'.arity P) → Fin n}
    (hcd : st.EqRep P G k c d) (hcd' : st'.EqRep P G k c' d')
    (hadj : st.AdjRep P G k st' c c') :
    st.AdjRep P G k st' d d' := by
  rcases hcd with ⟨hc, hd, heq⟩
  rcases hcd' with ⟨hc', hd', heq'⟩
  rcases hadj with ⟨hc1, hc1', ha⟩
  exact ⟨hd, hd', by rwa [← heq, ← heq']⟩

private theorem bindMem_of_eqRep {P : Params} {n k : ℕ} {G : PRGraph (Fin n)}
    {st : HostSort3} {x : Fin n} {c c' : Fin (st.arity P) → Fin n}
    (heq : st.EqRep P G k c c') :
    st.BindMem P G x c ↔ st.BindMem P G x c' := by
  rcases heq with ⟨h1, h2, hdec⟩
  cases st with
  | p0 =>
    simp only [HostSort3.decode, HostVertex.vtx.injEq] at hdec
    simp [HostSort3.BindMem, hdec]
  | pS =>
    simp only [HostSort3.decode, HostVertex.set.injEq] at hdec
    have hset : P.thetaSet G (c ∘ P.idxEquiv.symm) = P.thetaSet G (c' ∘ P.idxEquiv.symm) :=
      congrArg Subtype.val hdec
    simp only [HostSort3.BindMem, hset]
  | pTop =>
    simp only [HostSort3.decode, HostVertex.top.injEq] at hdec
    have hset : P.thetaSet G (c ∘ P.idxEquiv.symm) = P.thetaSet G (c' ∘ P.idxEquiv.symm) :=
      congrArg Subtype.val hdec
    simp only [HostSort3.BindMem, hset]

/-- Concatenate two `K`-tuples into a `(2 * K)`-tuple. -/
private def appendK {α : Type*} {K : ℕ} (a b : Fin K → α) : Fin (2 * K) → α :=
  fun t => if h : t.val < K then a ⟨t.val, h⟩ else b ⟨t.val - K, by omega⟩

/-- First half of a `(2 * K)`-tuple. -/
private def fstK {α : Type*} {K : ℕ} (v : Fin (2 * K) → α) : Fin K → α :=
  fun i => v ⟨i.val, by omega⟩

/-- Second half of a `(2 * K)`-tuple. -/
private def sndK {α : Type*} {K : ℕ} (v : Fin (2 * K) → α) : Fin K → α :=
  fun i => v ⟨i.val + K, by omega⟩

private theorem fstK_appendK {α : Type*} {K : ℕ} (a b : Fin K → α) :
    fstK (appendK a b) = a := by
  funext i; simp [fstK, appendK, i.isLt]

private theorem sndK_appendK {α : Type*} {K : ℕ} (a b : Fin K → α) :
    sndK (appendK a b) = b := by
  funext i
  have h : ¬ (i.val + K < K) := by omega
  simp [sndK, appendK, h]

private theorem comp_appendK {α β : Type*} {K : ℕ} (f : α → β) (a b : Fin K → α) :
    f ∘ appendK a b = appendK (f ∘ a) (f ∘ b) := by
  funext t
  by_cases h : t.val < K <;> simp [appendK, h]

private theorem sameOrderType_refl {α : Type*} [LinearOrder α] {m : ℕ} (a : Fin m → α) :
    SameOrderType a a :=
  fun _ _ => Iff.rfl

private theorem sameOrderType_symm {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    {a : Fin m → α} {b : Fin m → β} (h : SameOrderType a b) : SameOrderType b a :=
  fun s t => (h s t).symm

private theorem sameOrderType_trans {α β γ : Type*} [LinearOrder α] [LinearOrder β]
    [LinearOrder γ] {m : ℕ} {a : Fin m → α} {b : Fin m → β} {c : Fin m → γ}
    (hab : SameOrderType a b) (hbc : SameOrderType b c) : SameOrderType a c :=
  fun s t => (hab s t).trans (hbc s t)

private theorem sameOrderType_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    {a : Fin m → α} {b : Fin m → β} (h : SameOrderType a b) (s t : Fin m) :
    a s < a t ↔ b s < b t := by
  rw [← not_le, ← not_le, h t s]

private theorem sameOrderType_eq_iff {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    {a : Fin m → α} {b : Fin m → β} (h : SameOrderType a b) (s t : Fin m) :
    a s = a t ↔ b s = b t := by
  rw [le_antisymm_iff, le_antisymm_iff, h s t, h t s]

private theorem sameOrderType_appendK {α β : Type*} [LinearOrder α] [LinearOrder β] {K : ℕ}
    {a₁ a₁' : Fin K → α} {a₂ a₂' : Fin K → β}
    (h11 : ∀ s t, a₁ s ≤ a₁ t ↔ a₂ s ≤ a₂ t)
    (h22 : ∀ s t, a₁' s ≤ a₁' t ↔ a₂' s ≤ a₂' t)
    (h12 : ∀ s t, a₁ s ≤ a₁' t ↔ a₂ s ≤ a₂' t)
    (h21 : ∀ s t, a₁' s ≤ a₁ t ↔ a₂' s ≤ a₂ t) :
    SameOrderType (appendK a₁ a₁') (appendK a₂ a₂') := by
  intro s t
  by_cases hs : s.val < K <;> by_cases ht : t.val < K <;> simp only [appendK, hs, ht, ↓reduceDIte]
  · exact h11 _ _
  · exact h12 _ _
  · exact h21 _ _
  · exact h22 _ _

private theorem sameOrderType_appendK_diag {α β : Type*} [LinearOrder α] [LinearOrder β] {K : ℕ}
    {a₁ : Fin K → α} {a₂ : Fin K → β} (h : SameOrderType a₁ a₂) :
    SameOrderType (appendK a₁ a₁) (appendK a₂ a₂) :=
  sameOrderType_appendK h h h h

/-- Replace every occurrence of `r` in `v` by `r'`. -/
private def replaceVal {α : Type*} [DecidableEq α] {m : ℕ}
    (v : Fin m → α) (r r' : α) : Fin m → α :=
  fun c => if v c = r then r' else v c

/-- Pair `(v₁, v₂)` realizing an upward perturbation of the single value `r` of `v` while keeping
all other coordinates equal and preserving `v`'s order type. -/
private def SameOrderTypeWithGap {α : Type*} [LinearOrder α] {m : ℕ}
    (v v₁ v₂ : Fin m → α) (r : α) : Prop :=
  SameOrderType v v₁ ∧ SameOrderType v v₂ ∧
  (∀ c, v c ≠ r → v₁ c = v₂ c) ∧
  (∀ c, v c = r → v₁ c < v₂ c)

private theorem sameOrderType_appendK_of_gap {α : Type*} [LinearOrder α] {K : ℕ}
    {v v₁ v₂ v' v₁' v₂' : Fin K → α} {r r' : α}
    (hv : SameOrderType v v') (hr : ∀ c, v c = r ↔ v' c = r')
    (hg : SameOrderTypeWithGap v v₁ v₂ r) (hg' : SameOrderTypeWithGap v' v₁' v₂' r') :
    SameOrderType (appendK v₁ v₂) (appendK v₁' v₂') := by
  rcases hg with ⟨h1, h2, heq, hlt⟩
  rcases hg' with ⟨h1', h2', heq', hlt'⟩
  have h12_lhs : ∀ s t, v₁ s ≤ v₂ t ↔ v s ≤ v t := by
    intro s t
    by_cases hs : v s = r <;> by_cases ht : v t = r
    · have hst : v₂ s = v₂ t := (sameOrderType_eq_iff h2 s t).mp (hs.trans ht.symm)
      rw [← hst]
      exact ⟨fun _ => le_of_eq (hs.trans ht.symm), fun _ => le_of_lt (hlt s hs)⟩
    · rw [← heq t ht]; exact (h1 s t).symm
    · rw [heq s hs]; exact (h2 s t).symm
    · rw [heq s hs]; exact (h2 s t).symm
  have h12_rhs : ∀ s t, v₁' s ≤ v₂' t ↔ v' s ≤ v' t := by
    intro s t
    by_cases hs : v' s = r' <;> by_cases ht : v' t = r'
    · have hst : v₂' s = v₂' t := (sameOrderType_eq_iff h2' s t).mp (hs.trans ht.symm)
      rw [← hst]
      exact ⟨fun _ => le_of_eq (hs.trans ht.symm), fun _ => le_of_lt (hlt' s hs)⟩
    · rw [← heq' t ht]; exact (h1' s t).symm
    · rw [heq' s hs]; exact (h2' s t).symm
    · rw [heq' s hs]; exact (h2' s t).symm
  have h21_lhs : ∀ s t, v₂ s ≤ v₁ t ↔ (v s ≤ v t ∧ ¬ (v s = r ∧ v t = r)) := by
    intro s t
    by_cases hs : v s = r <;> by_cases ht : v t = r
    · have hst : v₁ s = v₁ t := (sameOrderType_eq_iff h1 s t).mp (hs.trans ht.symm)
      rw [← hst]
      exact ⟨fun h => absurd h (not_le_of_gt (hlt s hs)), fun h => absurd ⟨hs, ht⟩ h.2⟩
    · rw [heq t ht]
      exact ⟨fun h => ⟨(h2 s t).mpr h, fun h' => ht h'.2⟩, fun h => (h2 s t).mp h.1⟩
    · rw [← heq s hs]
      exact ⟨fun h => ⟨(h1 s t).mpr h, fun h' => hs h'.1⟩, fun h => (h1 s t).mp h.1⟩
    · rw [← heq s hs]
      exact ⟨fun h => ⟨(h1 s t).mpr h, fun h' => hs h'.1⟩, fun h => (h1 s t).mp h.1⟩
  have h21_rhs : ∀ s t, v₂' s ≤ v₁' t ↔ (v' s ≤ v' t ∧ ¬ (v' s = r' ∧ v' t = r')) := by
    intro s t
    by_cases hs : v' s = r' <;> by_cases ht : v' t = r'
    · have hst : v₁' s = v₁' t := (sameOrderType_eq_iff h1' s t).mp (hs.trans ht.symm)
      rw [← hst]
      exact ⟨fun h => absurd h (not_le_of_gt (hlt' s hs)), fun h => absurd ⟨hs, ht⟩ h.2⟩
    · rw [heq' t ht]
      exact ⟨fun h => ⟨(h2' s t).mpr h, fun h' => ht h'.2⟩, fun h => (h2' s t).mp h.1⟩
    · rw [← heq' s hs]
      exact ⟨fun h => ⟨(h1' s t).mpr h, fun h' => hs h'.1⟩, fun h => (h1' s t).mp h.1⟩
    · rw [← heq' s hs]
      exact ⟨fun h => ⟨(h1' s t).mpr h, fun h' => hs h'.1⟩, fun h => (h1' s t).mp h.1⟩
  refine sameOrderType_appendK
    (fun s t => ((h1 s t).symm.trans (hv s t)).trans (h1' s t))
    (fun s t => ((h2 s t).symm.trans (hv s t)).trans (h2' s t))
    (fun s t => ((h12_lhs s t).trans (hv s t)).trans (h12_rhs s t).symm)
    (fun s t => ?_)
  rw [h21_lhs, h21_rhs, hv s t, hr s, hr t]

/-- Every `K`-tuple into `Fin N` (`2 * K ≤ N`) admits a gap-perturbation pair at any value `r`. -/
private theorem exists_gap_pair {K N : ℕ} (hKN : 2 * K ≤ N) (v : Fin K → Fin N) (r : Fin N) :
    ∃ v₁ v₂ : Fin K → Fin N, SameOrderTypeWithGap v v₁ v₂ r := by
  let S : Finset (Fin N) := Finset.univ.image v
  have hS_le : S.card ≤ K := (Finset.card_image_le).trans (by simp)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let rk (c : Fin K) : Fin S.card := e.symm ⟨v c, Finset.mem_image_of_mem v (Finset.mem_univ c)⟩
  have hrk_le : ∀ s t, rk s ≤ rk t ↔ v s ≤ v t := by
    intro s t
    change e.symm ⟨v s, _⟩ ≤ e.symm ⟨v t, _⟩ ↔ v s ≤ v t
    rw [OrderIso.le_iff_le]
    rfl
  let v₁ : Fin K → Fin N := fun c => ⟨2 * (rk c).val, by have := (rk c).isLt; omega⟩
  let v₂ : Fin K → Fin N := fun c =>
    if v c = r then ⟨2 * (rk c).val + 1, by have := (rk c).isLt; omega⟩
    else ⟨2 * (rk c).val, by have := (rk c).isLt; omega⟩
  refine ⟨v₁, v₂, ?_, ?_, ?_, ?_⟩
  · intro s t
    rw [← hrk_le s t]
    simp only [v₁, Fin.le_iff_val_le_val]
    omega
  · intro s t
    rw [← hrk_le s t]
    by_cases hs : v s = r <;> by_cases ht : v t = r
    · have hst : rk s = rk t := le_antisymm ((hrk_le s t).mpr (le_of_eq (hs.trans ht.symm)))
        ((hrk_le t s).mpr (le_of_eq (ht.trans hs.symm)))
      simp [v₂, hs, ht, hst]
    · have hne : rk s ≠ rk t := fun h => by
        have := (hrk_le s t).mp (le_of_eq h)
        have := (hrk_le t s).mp (le_of_eq h.symm)
        exact ht ((le_antisymm ‹_› ‹_›).symm.trans hs)
      simp only [v₂, hs, ht, ↓reduceIte, Fin.le_iff_val_le_val]
      have hne' : (rk s).val ≠ (rk t).val := fun h => hne (Fin.ext h)
      omega
    · have hne : rk s ≠ rk t := fun h => by
        have := (hrk_le s t).mp (le_of_eq h)
        have := (hrk_le t s).mp (le_of_eq h.symm)
        exact hs ((le_antisymm ‹_› ‹_›).trans ht)
      simp only [v₂, hs, ht, ↓reduceIte, Fin.le_iff_val_le_val]
      have hne' : (rk s).val ≠ (rk t).val := fun h => hne (Fin.ext h)
      omega
    · simp only [v₂, hs, ht, ↓reduceIte, Fin.le_iff_val_le_val]
      omega
  · intro c hc; simp [v₁, v₂, hc]
  · intro c hc; simp [v₁, v₂, hc, Fin.lt_def]

/-! ## 2. Homogenized Grid Extraction (Theorem 4.3 Step 3) -/

/-- Pull back a `ProfileGrid` along injective row and column maps. -/
private def ProfileGrid.reindex {P : Params} {k ℓ n N M : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {G : PRGraph (Fin n)} (grid : ProfileGrid P k ℓ s G N)
    (ρ γ : Fin M → Fin N) (hρ : Function.Injective ρ) (hγ : Function.Injective γ) :
    ProfileGrid P k ℓ s G M where
  rep p i j := grid.rep p (ρ i) (γ j)
  valid p i j := grid.valid p (ρ i) (γ j)
  left_indep i j₁ j₂ := grid.left_indep (ρ i) (γ j₁) (γ j₂)
  right_indep i₁ i₂ j := grid.right_indep (ρ i₁) (ρ i₂) (γ j)
  step_adj p i j := grid.step_adj p (ρ i) (γ j)
  cross_disj p q i i' j j' hi hj :=
    grid.cross_disj p q (ρ i) (ρ i') (γ j) (γ j') (fun h => hi (hρ h)) (fun h => hj (hγ h))

/-- Diagonal-mixed tuple `w^p[iv, jv]` constructed from a `ProfileGrid` (`Theorem 4.3 Step 3`). -/
private def wTuple {P : Params} {k ℓ n M : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {G : PRGraph (Fin n)} (grid : ProfileGrid P k ℓ s G M)
    (p : Fin (ℓ + 1)) (iv jv : Fin P.K → Fin M) : Fin ((s p).arity P) → Fin n :=
  fun c => grid.rep p
    (iv ⟨c.val, lt_of_lt_of_le c.isLt ((s p).arity_le_K P)⟩)
    (jv ⟨c.val, lt_of_lt_of_le c.isLt ((s p).arity_le_K P)⟩) c

private theorem wTuple_reindex {P : Params} {k ℓ n N M : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {G : PRGraph (Fin n)} (grid : ProfileGrid P k ℓ s G N)
    (ρ γ : Fin M → Fin N) (hρ : Function.Injective ρ) (hγ : Function.Injective γ)
    (p : Fin (ℓ + 1)) (iv jv : Fin P.K → Fin M) :
    wTuple (grid.reindex ρ γ hρ hγ) p iv jv = wTuple grid p (ρ ∘ iv) (γ ∘ jv) :=
  rfl

private theorem wTuple_const {P : Params} {k ℓ n M : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {G : PRGraph (Fin n)} (grid : ProfileGrid P k ℓ s G M)
    (p : Fin (ℓ + 1)) (i j : Fin M) :
    wTuple grid p (fun _ => i) (fun _ => j) = grid.rep p i j :=
  rfl

/-- A `2K`-homogenized `ProfileGrid` equipped with row-extractor vertices `x : Fin N_hom → Fin n`. -/
private structure HomGrid (P : Params) (k ℓ : ℕ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (N_hom : ℕ) where
  grid : ProfileGrid P k ℓ s G N_hom
  x : Fin N_hom → Fin n
  x_inj : Function.Injective x
  x_bind_self : ∀ i j j₀ : Fin N_hom,
    (s 0).BindMem P G (x j) (grid.rep 0 i j₀) ↔ j = i
  hom_eq : ∀ (p : Fin (ℓ + 1)) (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin P.K → Fin N_hom),
    SameOrderType (appendK i₁ i₁') (appendK i₂ i₂') →
    SameOrderType (appendK j₁ j₁') (appendK j₂ j₂') →
    ((s p).EqRep P G k (wTuple grid p i₁ j₁) (wTuple grid p i₁' j₁') ↔
     (s p).EqRep P G k (wTuple grid p i₂ j₂) (wTuple grid p i₂' j₂'))
  hom_adj : ∀ (p : Fin ℓ) (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin P.K → Fin N_hom),
    SameOrderType (appendK i₁ i₁') (appendK i₂ i₂') →
    SameOrderType (appendK j₁ j₁') (appendK j₂ j₂') →
    ((s p.castSucc).AdjRep P G k (s p.succ)
        (wTuple grid p.castSucc i₁ j₁) (wTuple grid p.succ i₁' j₁') ↔
     (s p.castSucc).AdjRep P G k (s p.succ)
        (wTuple grid p.castSucc i₂ j₂) (wTuple grid p.succ i₂' j₂'))
  hom_bind : ∀ (i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' : Fin P.K → Fin N_hom),
    SameOrderType (appendK i₁ i₁') (appendK i₂ i₂') →
    SameOrderType (appendK j₁ j₁') (appendK j₂ j₂') →
    ((s 0).BindMem P G (x (i₁ ⟨0, by have := P.two_le_K; omega⟩)) (wTuple grid 0 i₁' j₁') ↔
     (s 0).BindMem P G (x (i₂ ⟨0, by have := P.two_le_K; omega⟩)) (wTuple grid 0 i₂' j₂'))

private theorem HomGrid.validRep_of_sameOrderType {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    {i₁ i₂ j₁ j₂ : Fin P.K → Fin N_hom}
    (hi : SameOrderType i₁ i₂) (hj : SameOrderType j₁ j₂) :
    (s p).ValidRep P G k (wTuple H.grid p i₁ j₁) ↔
      (s p).ValidRep P G k (wTuple H.grid p i₂ j₂) := by
  rw [← eqRep_refl_iff, ← eqRep_refl_iff]
  exact H.hom_eq p i₁ i₁ i₂ i₂ j₁ j₁ j₂ j₂
    (sameOrderType_appendK_diag hi) (sameOrderType_appendK_diag hj)

/-- **Theorem 4.3 Step 3:** Extract a `2K`-homogenized `HomGrid` of any target size `N_hom`
using Gravier matching (Corollary 3.3) and Multi-Dimensional Bipartite Ramsey (Lemma 2.1). -/
private theorem extract_homGrid (P : Params) {k ℓ : ℕ} (hk_neq : P.M_neq ≤ k)
    (s : Fin (ℓ + 1) → HostSort3) (C : GraphClass)
    (hCfree : ∀ n G, C n G → P.IsForbiddenFree G)
    (hgrid : ∀ N : ℕ, ∃ (n : ℕ) (G : PRGraph (Fin n)), C n G ∧
      Nonempty (ProfileGrid P k ℓ s G N))
    (N_hom : ℕ) :
    ∃ (n : ℕ) (G : PRGraph (Fin n)), C n G ∧ Nonempty (HomGrid P k ℓ s G N_hom) := by
  classical
  let Col := (Fin (ℓ + 1) → Bool) × (Fin ℓ → Bool) × Bool
  let N₁ : ℕ := max 2 (bipartiteRamseyNumber Col (2 * P.K) N_hom)
  have hN1_two : 2 ≤ N₁ := le_max_left _ _
  have hN1_ram : bipartiteRamseyNumber Col (2 * P.K) N_hom ≤ N₁ := le_max_right _ _
  let N : ℕ := max N₁ (P.S_grav N₁)
  have hN_ge1 : N₁ ≤ N := le_max_left _ _
  have hN_grav : P.S_grav N₁ ≤ N := le_max_right _ _
  obtain ⟨n, G, hCG, ⟨grid0⟩⟩ := hgrid N
  have hG : P.IsForbiddenFree G := hCfree n G hCG
  -- Step 3a: extract N₁-grid and matching vertices x₁
  have hstep1 : ∃ (grid1 : ProfileGrid P k ℓ s G N₁) (x1 : Fin N₁ → Fin n),
      ∀ i j j₀ : Fin N₁, (s 0).BindMem P G (x1 j) (grid1.rep 0 i j₀) ↔ j = i := by
    by_cases hs0 : s 0 = .p0
    · let cast1 : Fin N₁ → Fin N := Fin.castLE hN_ge1
      let grid1 := grid0.reindex cast1 cast1 (Fin.castLE_injective hN_ge1)
        (Fin.castLE_injective hN_ge1)
      let x1 : Fin N₁ → Fin n := fun i =>
        grid1.rep 0 i ⟨0, by omega⟩ ⟨0, HostSort3.zero_lt_arity P (s 0)⟩
      refine ⟨grid1, x1, fun i j j₀ => ?_⟩
      rw [bindMem_of_p0 P G hs0, grid1.left_indep i j₀ ⟨0, by omega⟩]
      constructor
      · intro heq
        by_contra hne
        have hcd := grid1.cross_disj 0 0 i j ⟨0, by omega⟩ ⟨1, by omega⟩
          (Ne.symm hne) (by simp [Fin.ext_iff])
        have hdec_eq : (s 0).decode P G k (grid1.rep 0 i ⟨0, by omega⟩) (grid1.valid 0 i ⟨0, by omega⟩) =
            (s 0).decode P G k (grid1.rep 0 j ⟨1, by omega⟩) (grid1.valid 0 j ⟨1, by omega⟩) := by
          have heq' : (s 0).EqRep P G k (grid1.rep 0 i ⟨0, by omega⟩) (grid1.rep 0 j ⟨0, by omega⟩) :=
            (eqRep_of_p0 P G k hs0 _ _).mpr heq
          rcases heq' with ⟨_, _, hdec⟩
          exact hdec.trans (decode_eq_of_eq (grid1.left_indep j ⟨0, by omega⟩ ⟨1, by omega⟩) _ _)
        exact hcd hdec_eq
      · rintro rfl; rfl
    · let X0 : Fin N → Finset (Fin n) := fun i =>
        P.thetaSet G (toThetaArg P (grid0.rep 0 i ⟨0, by omega⟩) hs0)
      have hX0_inj : Function.Injective X0 := by
        intro i j hij
        by_contra hne
        have hcd := grid0.cross_disj 0 0 i j ⟨0, by omega⟩ ⟨1, by omega⟩
          hne (by simp [Fin.ext_iff])
        have heq : (s 0).EqRep P G k (grid0.rep 0 i ⟨0, by omega⟩) (grid0.rep 0 j ⟨0, by omega⟩) :=
          (eqRep_iff_thetaSet P G k hs0 _ _).mpr
            ⟨grid0.valid 0 i ⟨0, by omega⟩, grid0.valid 0 j ⟨0, by omega⟩, hij⟩
        rcases heq with ⟨_, _, hdec⟩
        exact hcd (hdec.trans (decode_eq_of_eq (grid0.left_indep j ⟨0, by omega⟩ ⟨1, by omega⟩) _ _))
      let F_set : Finset (Finset (Fin n)) := Finset.univ.image X0
      have hF_mem : ∀ X ∈ F_set, X ∈ P.SFamily G k := by
        intro X hX
        rcases Finset.mem_image.mp hX with ⟨i, _, rfl⟩
        exact (validRep_iff_thetaSet P G k hs0 _).mp (grid0.valid 0 i ⟨0, by omega⟩)
      have hF_card : P.S_grav N₁ ≤ F_set.card := by
        rw [Finset.card_image_of_injective _ hX0_inj, Finset.card_univ, Fintype.card_fin]
        exact hN_grav
      obtain ⟨X_sel, x_sel, hX_in, hmatch⟩ :=
        P.gravier_matching_SFamily hG hk_neq F_set hF_mem hF_card
      have hex : ∀ r : Fin N₁, ∃ i : Fin N, X0 i = X_sel r := by
        intro r
        rcases Finset.mem_image.mp (hX_in r) with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      choose ρ hρ using hex
      have hρ_inj : Function.Injective ρ := by
        intro r₁ r₂ heq
        have hXeq : X_sel r₁ = X_sel r₂ := by rw [← hρ r₁, ← hρ r₂, heq]
        have hmem : x_sel r₁ ∈ X_sel r₂ := hXeq ▸ (hmatch r₁ r₁).mpr rfl
        exact ((hmatch r₂ r₁).mp hmem).symm
      let grid1 := grid0.reindex ρ (Fin.castLE hN_ge1) hρ_inj (Fin.castLE_injective hN_ge1)
      refine ⟨grid1, x_sel, fun i j j₀ => ?_⟩
      rw [bindMem_iff_thetaSet P G hs0]
      change x_sel j ∈ P.thetaSet G (toThetaArg P (grid0.rep 0 (ρ i) (Fin.castLE hN_ge1 j₀)) hs0) ↔ j = i
      rw [grid0.left_indep (ρ i) (Fin.castLE hN_ge1 j₀) ⟨0, by omega⟩]
      change x_sel j ∈ X0 (ρ i) ↔ j = i
      rw [hρ i, hmatch i j, eq_comm]
  obtain ⟨grid1, x1, hx1_bind⟩ := hstep1
  -- Step 3b: 2K-homogenization via Lemma 2.1 (bipartite_ramsey)
  let f : (Fin (2 * P.K) → Fin N₁) → (Fin (2 * P.K) → Fin N₁) → Col := fun I J =>
    (fun p => decide ((s p).EqRep P G k
        (wTuple grid1 p (fstK I) (fstK J)) (wTuple grid1 p (sndK I) (sndK J))),
     fun p => decide ((s p.castSucc).AdjRep P G k (s p.succ)
        (wTuple grid1 p.castSucc (fstK I) (fstK J)) (wTuple grid1 p.succ (sndK I) (sndK J))),
     decide ((s 0).BindMem P G
        (x1 (fstK I ⟨0, by have := P.two_le_K; omega⟩))
        (wTuple grid1 0 (sndK I) (sndK J))))
  obtain ⟨φ, ψ, hhom⟩ := bipartite_ramsey (2 * P.K) N_hom hN1_ram f
  let gridH := grid1.reindex φ ψ φ.injective ψ.injective
  let xH : Fin N_hom → Fin n := x1 ∘ φ
  have hxH_bind : ∀ i j j₀ : Fin N_hom, (s 0).BindMem P G (xH j) (gridH.rep 0 i j₀) ↔ j = i := by
    intro i j j₀
    change (s 0).BindMem P G (x1 (φ j)) (grid1.rep 0 (φ i) (ψ j₀)) ↔ j = i
    rw [hx1_bind (φ i) (φ j) (ψ j₀)]
    exact φ.injective.eq_iff
  have hxH_inj : Function.Injective xH := by
    intro i j hij
    have h1 := (hxH_bind j j (i)).mpr rfl
    rw [← hij] at h1
    exact (hxH_bind j i i).mp h1
  refine ⟨n, G, hCG, ⟨⟨gridH, xH, hxH_inj, hxH_bind, ?_, ?_, ?_⟩⟩⟩
  · intro p i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' hi hj
    have heq := congrArg (fun c => c.1 p)
      (hhom (appendK i₁ i₁') (appendK i₂ i₂') (appendK j₁ j₁') (appendK j₂ j₂') hi hj)
    simpa only [gridH, f, comp_appendK, fstK_appendK, sndK_appendK, decide_eq_decide,
      wTuple_reindex] using heq
  · intro p i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' hi hj
    have heq := congrArg (fun c => c.2.1 p)
      (hhom (appendK i₁ i₁') (appendK i₂ i₂') (appendK j₁ j₁') (appendK j₂ j₂') hi hj)
    simpa only [gridH, f, comp_appendK, fstK_appendK, sndK_appendK, decide_eq_decide,
      wTuple_reindex] using heq
  · intro i₁ i₁' i₂ i₂' j₁ j₁' j₂ j₂' hi hj
    have heq := congrArg (fun c => c.2.2)
      (hhom (appendK i₁ i₁') (appendK i₂ i₂') (appendK j₁ j₁') (appendK j₂ j₂') hi hj)
    simpa only [gridH, f, comp_appendK, fstK_appendK, sndK_appendK, decide_eq_decide,
      wTuple_reindex, Function.comp_apply, xH] using heq

/-! ## 3. Activity and Slide (Theorem 4.3 Step 4) -/

/-- Row value `r` (occurring in `iv`) is **active** for `(iv, jv)` at level `p` if perturbing
`r` inside its open order-type interval changes `[wTuple p iv jv]_{s_p}`. -/
private def RowActive {P : Params} {k ℓ n N_hom : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {G : PRGraph (Fin n)} (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    (iv jv : Fin P.K → Fin N_hom) (r : Fin N_hom) : Prop :=
  (∃ c : Fin P.K, iv c = r) ∧
  ∃ iv₁ iv₂ : Fin P.K → Fin N_hom,
    SameOrderTypeWithGap iv iv₁ iv₂ r ∧
    ¬ (s p).EqRep P G k (wTuple H.grid p iv₁ jv) (wTuple H.grid p iv₂ jv)

/-- Column value `q` (occurring in `jv`) is **active** for `(iv, jv)` at level `p`. -/
private def ColActive {P : Params} {k ℓ n N_hom : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {G : PRGraph (Fin n)} (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    (iv jv : Fin P.K → Fin N_hom) (q : Fin N_hom) : Prop :=
  (∃ c : Fin P.K, jv c = q) ∧
  ∃ jv₁ jv₂ : Fin P.K → Fin N_hom,
    SameOrderTypeWithGap jv jv₁ jv₂ q ∧
    ¬ (s p).EqRep P G k (wTuple H.grid p iv jv₁) (wTuple H.grid p iv jv₂)

private theorem rowActive_of_sameOrderType {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (hKN : 2 * P.K ≤ N_hom) (p : Fin (ℓ + 1))
    {iv iv' jv jv' : Fin P.K → Fin N_hom} {r r' : Fin N_hom}
    (hi : SameOrderType iv iv') (hj : SameOrderType jv jv')
    (hr : ∀ c, iv c = r ↔ iv' c = r') :
    RowActive H p iv jv r ↔ RowActive H p iv' jv' r' := by
  constructor
  · rintro ⟨⟨c, hc⟩, iv₁, iv₂, hgap, hne⟩
    refine ⟨⟨c, (hr c).mp hc⟩, ?_⟩
    obtain ⟨iv₁', iv₂', hgap'⟩ := exists_gap_pair hKN iv' r'
    refine ⟨iv₁', iv₂', hgap', fun heq => hne ?_⟩
    exact (H.hom_eq p iv₁ iv₂ iv₁' iv₂' jv jv jv' jv'
      (sameOrderType_appendK_of_gap hi hr hgap hgap')
      (sameOrderType_appendK_diag hj)).mpr heq
  · rintro ⟨⟨c, hc⟩, iv₁', iv₂', hgap', hne⟩
    refine ⟨⟨c, (hr c).mpr hc⟩, ?_⟩
    obtain ⟨iv₁, iv₂, hgap⟩ := exists_gap_pair hKN iv r
    refine ⟨iv₁, iv₂, hgap, fun heq => hne ?_⟩
    exact (H.hom_eq p iv₁ iv₂ iv₁' iv₂' jv jv jv' jv'
      (sameOrderType_appendK_of_gap hi hr hgap hgap')
      (sameOrderType_appendK_diag hj)).mp heq

private theorem colActive_of_sameOrderType {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (hKN : 2 * P.K ≤ N_hom) (p : Fin (ℓ + 1))
    {iv iv' jv jv' : Fin P.K → Fin N_hom} {q q' : Fin N_hom}
    (hi : SameOrderType iv iv') (hj : SameOrderType jv jv')
    (hq : ∀ c, jv c = q ↔ jv' c = q') :
    ColActive H p iv jv q ↔ ColActive H p iv' jv' q' := by
  constructor
  · rintro ⟨⟨c, hc⟩, jv₁, jv₂, hgap, hne⟩
    refine ⟨⟨c, (hq c).mp hc⟩, ?_⟩
    obtain ⟨jv₁', jv₂', hgap'⟩ := exists_gap_pair hKN jv' q'
    refine ⟨jv₁', jv₂', hgap', fun heq => hne ?_⟩
    exact (H.hom_eq p iv iv iv' iv' jv₁ jv₂ jv₁' jv₂'
      (sameOrderType_appendK_diag hi)
      (sameOrderType_appendK_of_gap hj hq hgap hgap')).mpr heq
  · rintro ⟨⟨c, hc⟩, jv₁', jv₂', hgap', hne⟩
    refine ⟨⟨c, (hq c).mpr hc⟩, ?_⟩
    obtain ⟨jv₁, jv₂, hgap⟩ := exists_gap_pair hKN jv q
    refine ⟨jv₁, jv₂, hgap, fun heq => hne ?_⟩
    exact (H.hom_eq p iv iv iv' iv' jv₁ jv₂ jv₁' jv₂'
      (sameOrderType_appendK_diag hi)
      (sameOrderType_appendK_of_gap hj hq hgap hgap')).mp heq

private theorem not_eqRep_of_rowActive_gap {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    {iv iv₁ iv₂ jv : Fin P.K → Fin N_hom} {r : Fin N_hom}
    (hact : RowActive H p iv jv r) (hgap : SameOrderTypeWithGap iv iv₁ iv₂ r) :
    ¬ (s p).EqRep P G k (wTuple H.grid p iv₁ jv) (wTuple H.grid p iv₂ jv) := by
  rcases hact with ⟨_, iv₁', iv₂', hgap', hne⟩
  intro heq
  exact hne ((H.hom_eq p iv₁' iv₂' iv₁ iv₂ jv jv jv jv
    (sameOrderType_appendK_of_gap (sameOrderType_refl iv) (fun _ => Iff.rfl) hgap' hgap)
    (sameOrderType_appendK_diag (sameOrderType_refl jv))).mpr heq)

private theorem not_eqRep_of_colActive_gap {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    {iv jv jv₁ jv₂ : Fin P.K → Fin N_hom} {q : Fin N_hom}
    (hact : ColActive H p iv jv q) (hgap : SameOrderTypeWithGap jv jv₁ jv₂ q) :
    ¬ (s p).EqRep P G k (wTuple H.grid p iv jv₁) (wTuple H.grid p iv jv₂) := by
  rcases hact with ⟨_, jv₁', jv₂', hgap', hne⟩
  intro heq
  exact hne ((H.hom_eq p iv iv iv iv jv₁' jv₂' jv₁ jv₂
    (sameOrderType_appendK_diag (sameOrderType_refl iv))
    (sameOrderType_appendK_of_gap (sameOrderType_refl jv) (fun _ => Iff.rfl) hgap' hgap)).mpr heq)

private theorem eqRep_of_not_rowActive_gap {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    {iv iv₁ iv₂ jv : Fin P.K → Fin N_hom} {r : Fin N_hom}
    (hmem : ∃ c, iv c = r) (hnact : ¬ RowActive H p iv jv r)
    (hgap : SameOrderTypeWithGap iv iv₁ iv₂ r) :
    (s p).EqRep P G k (wTuple H.grid p iv₁ jv) (wTuple H.grid p iv₂ jv) := by
  by_contra hne
  exact hnact ⟨hmem, iv₁, iv₂, hgap, hne⟩

private theorem eqRep_of_not_colActive_gap {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    {iv jv jv₁ jv₂ : Fin P.K → Fin N_hom} {q : Fin N_hom}
    (hmem : ∃ c, jv c = q) (hnact : ¬ ColActive H p iv jv q)
    (hgap : SameOrderTypeWithGap jv jv₁ jv₂ q) :
    (s p).EqRep P G k (wTuple H.grid p iv jv₁) (wTuple H.grid p iv jv₂) := by
  by_contra hne
  exact hnact ⟨hmem, jv₁, jv₂, hgap, hne⟩

private theorem not_colActive_zero {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) {iv jv : Fin P.K → Fin N_hom}
    (hvalid : (s 0).ValidRep P G k (wTuple H.grid 0 iv jv)) (q : Fin N_hom) :
    ¬ ColActive H 0 iv jv q := by
  rintro ⟨_, jv₁, jv₂, hgap, hne⟩
  apply hne
  have heq_w : wTuple H.grid 0 iv jv₁ = wTuple H.grid 0 iv jv₂ := by
    funext c; exact congrFun (H.grid.left_indep _ _ _) c
  rw [heq_w]
  exact eqRep_refl_iff.mpr ((H.validRep_of_sameOrderType 0 (sameOrderType_refl iv) hgap.2.1).mp hvalid)

private theorem not_rowActive_last {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) {iv jv : Fin P.K → Fin N_hom}
    (hvalid : (s ⟨ℓ, Nat.lt_succ_self ℓ⟩).ValidRep P G k
      (wTuple H.grid ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv))
    (r : Fin N_hom) :
    ¬ RowActive H ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv r := by
  rintro ⟨_, iv₁, iv₂, hgap, hne⟩
  apply hne
  have heq_w : wTuple H.grid ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv₁ jv =
      wTuple H.grid ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv₂ jv := by
    funext c; exact congrFun (H.grid.right_indep _ _ _) c
  rw [heq_w]
  exact eqRep_refl_iff.mpr
    ((H.validRep_of_sameOrderType ⟨ℓ, Nat.lt_succ_self ℓ⟩ hgap.2.1 (sameOrderType_refl jv)).mp hvalid)

private theorem rowActive_eq_zero_of_p0 {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1)) (hp : s p = .p0)
    {iv jv : Fin P.K → Fin N_hom} {r : Fin N_hom}
    (hvalid : (s p).ValidRep P G k (wTuple H.grid p iv jv))
    (hact : RowActive H p iv jv r) :
    r = iv ⟨0, by have := P.two_le_K; omega⟩ := by
  by_contra hne
  rcases hact with ⟨_, iv₁, iv₂, hgap, hneq⟩
  apply hneq
  have heq_w : wTuple H.grid p iv₁ jv = wTuple H.grid p iv₂ jv := by
    funext c
    have har : (s p).arity P = 1 := by rw [hp]; rfl
    have hc0 : c.val = 0 := by have := c.isLt; omega
    have hidx : (⟨c.val, lt_of_lt_of_le c.isLt ((s p).arity_le_K P)⟩ : Fin P.K) =
        ⟨0, by have := P.two_le_K; omega⟩ := Fin.ext hc0
    simp only [wTuple, hidx]
    rw [hgap.2.2.1 _ (Ne.symm hne)]
  rw [heq_w]
  exact eqRep_refl_iff.mpr ((H.validRep_of_sameOrderType p hgap.2.1 (sameOrderType_refl jv)).mp hvalid)

private theorem colActive_eq_zero_of_p0 {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1)) (hp : s p = .p0)
    {iv jv : Fin P.K → Fin N_hom} {q : Fin N_hom}
    (hvalid : (s p).ValidRep P G k (wTuple H.grid p iv jv))
    (hact : ColActive H p iv jv q) :
    q = jv ⟨0, by have := P.two_le_K; omega⟩ := by
  by_contra hne
  rcases hact with ⟨_, jv₁, jv₂, hgap, hneq⟩
  apply hneq
  have heq_w : wTuple H.grid p iv jv₁ = wTuple H.grid p iv jv₂ := by
    funext c
    have har : (s p).arity P = 1 := by rw [hp]; rfl
    have hc0 : c.val = 0 := by have := c.isLt; omega
    have hidx : (⟨c.val, lt_of_lt_of_le c.isLt ((s p).arity_le_K P)⟩ : Fin P.K) =
        ⟨0, by have := P.two_le_K; omega⟩ := Fin.ext hc0
    simp only [wTuple, hidx]
    rw [hgap.2.2.1 _ (Ne.symm hne)]
  rw [heq_w]
  exact eqRep_refl_iff.mpr ((H.validRep_of_sameOrderType p (sameOrderType_refl iv) hgap.2.1).mp hvalid)

/-- **Slide (Rows):** Any order-type-preserving re-placement `iv'` of `iv` that fixes every
row-active value preserves `[wTuple p iv jv]_{s_p}`. -/
private theorem slide_rows {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    (iv iv' jv : Fin P.K → Fin N_hom)
    (hvalid : (s p).ValidRep P G k (wTuple H.grid p iv jv))
    (hotp : SameOrderType iv iv')
    (hfix : ∀ c : Fin P.K, RowActive H p iv jv (iv c) → iv' c = iv c) :
    (s p).EqRep P G k (wTuple H.grid p iv jv) (wTuple H.grid p iv' jv) := by
  let S : Finset (Fin N_hom) := Finset.univ.image iv
  let q : ℕ := S.card
  let e : Fin q ≃o S := S.orderIsoOfFin rfl
  let rk (c : Fin P.K) : Fin q := e.symm ⟨iv c, Finset.mem_image_of_mem iv (Finset.mem_univ c)⟩
  have hrk_le : ∀ s t, rk s ≤ rk t ↔ iv s ≤ iv t := fun s t => by
    change e.symm ⟨iv s, _⟩ ≤ e.symm ⟨iv t, _⟩ ↔ iv s ≤ iv t
    rw [OrderIso.le_iff_le]; rfl
  have hrk_surj : Function.Surjective rk := by
    intro a
    rcases Finset.mem_image.mp (e a).2 with ⟨c, _, hc⟩
    refine ⟨c, ?_⟩
    apply e.injective
    exact Subtype.ext (by simp [rk, hc])
  let u : Fin q → Fin N_hom := fun a => (e a).val
  have hu_strict : StrictMono u := fun a b hab => e.strictMono hab
  have hu_comp : ∀ c, u (rk c) = iv c := fun c => by simp [u, rk]
  -- Extract target strictly increasing sequence `v : Fin q → Fin N_hom` with `v (rk c) = iv' c`
  let pick (a : Fin q) : Fin P.K := Classical.choose (hrk_surj a)
  have hpick : ∀ a, rk (pick a) = a := fun a => Classical.choose_spec (hrk_surj a)
  let v : Fin q → Fin N_hom := fun a => iv' (pick a)
  have hv_comp : ∀ c, v (rk c) = iv' c := fun c => by
    have heq_iv : iv (pick (rk c)) = iv c := by
      rw [← hu_comp (pick (rk c)), ← hu_comp c, hpick]
    exact (sameOrderType_eq_iff hotp (pick (rk c)) c).mp heq_iv
  have hv_strict : StrictMono v := by
    intro a b hab
    have hlt_iv : iv (pick a) < iv (pick b) := by
      rw [← hu_comp (pick a), ← hu_comp (pick b), hpick, hpick]
      exact hu_strict hab
    exact (sameOrderType_lt_iff hotp (pick a) (pick b)).mp hlt_iv
  let w : Fin q → Fin N_hom := fun a => min (u a) (v a)
  have hw_strict : StrictMono w := fun a b hab =>
    lt_min (lt_of_le_of_lt (min_le_left _ _) (hu_strict hab))
           (lt_of_le_of_lt (min_le_right _ _) (hv_strict hab))
  -- Pass 1: move downward left-to-right from `u` to `w = min u v`
  let seq1 (m : ℕ) : Fin q → Fin N_hom := fun a => if a.val < m then w a else u a
  have hseq1_strict : ∀ m, StrictMono (seq1 m) := by
    intro m a b hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;> simp only [seq1, ha, hb, ↓reduceIte]
    · exact hw_strict hab
    · exact lt_of_le_of_lt (min_le_left _ _) (hu_strict hab)
    · have : a.val < b.val := hab; omega
    · exact hu_strict hab
  have hseq1_otp : ∀ m, SameOrderType iv (seq1 m ∘ rk) := by
    intro m s t
    rw [← hrk_le s t]
    exact ((hseq1_strict m).le_iff_le).symm
  have hpass1 : ∀ m, m ≤ q →
      (s p).EqRep P G k (wTuple H.grid p iv jv) (wTuple H.grid p (seq1 m ∘ rk) jv) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : seq1 0 ∘ rk = iv := by funext c; simp [seq1, hu_comp]
      rw [h0]; exact eqRep_refl_iff.mpr hvalid
    | succ m ih =>
      have hstep : (s p).EqRep P G k
          (wTuple H.grid p (seq1 m ∘ rk) jv) (wTuple H.grid p (seq1 (m + 1) ∘ rk) jv) := by
        let a₀ : Fin q := ⟨m, by omega⟩
        by_cases hle : u a₀ ≤ v a₀
        · have heq_seq : seq1 (m + 1) ∘ rk = seq1 m ∘ rk := by
            funext c
            by_cases hc : (rk c).val = m
            · have hrc : rk c = a₀ := Fin.ext hc
              have h1 : a₀.val < m + 1 := by simp [a₀]
              have h2 : ¬ a₀.val < m := by simp [a₀]
              simp only [Function.comp_apply, seq1, hrc, h1, h2, ↓reduceIte, w]
              exact min_eq_left hle
            · have hiff : (rk c).val < m + 1 ↔ (rk c).val < m := by omega
              simp only [Function.comp_apply, seq1, hiff]
          rw [heq_seq]
          exact eqRep_refl_iff.mpr
            ((H.validRep_of_sameOrderType p (hseq1_otp m) (sameOrderType_refl jv)).mp hvalid)
        · have hlt : v a₀ < u a₀ := lt_of_not_ge hle
          have hnact : ¬ RowActive H p iv jv (u a₀) := by
            intro hact
            have hc0 : iv (pick a₀) = u a₀ := by rw [← hu_comp, hpick]
            have hfeq := hfix (pick a₀) (hc0.symm ▸ hact)
            change v a₀ = iv (pick a₀) at hfeq
            rw [hc0] at hfeq
            exact hlt.ne hfeq
          have hgap : SameOrderTypeWithGap iv (seq1 (m + 1) ∘ rk) (seq1 m ∘ rk) (u a₀) := by
            refine ⟨hseq1_otp (m + 1), hseq1_otp m, ?_, ?_⟩
            · intro c hc
              have hrc_ne : rk c ≠ a₀ := fun h => hc (by rw [← hu_comp, h])
              have hval_ne : (rk c).val ≠ m := fun h => hrc_ne (Fin.ext h)
              have hiff : (rk c).val < m + 1 ↔ (rk c).val < m := by omega
              simp only [Function.comp_apply, seq1, hiff]
            · intro c hc
              have hrc : rk c = a₀ := hu_strict.injective (by rw [hu_comp, hc])
              have h1 : a₀.val < m + 1 := by simp [a₀]
              have h2 : ¬ a₀.val < m := by simp [a₀]
              simp only [Function.comp_apply, seq1, hrc, h1, h2, ↓reduceIte, w,
                min_eq_right (le_of_lt hlt)]
              exact hlt
          exact eqRep_symm (eqRep_of_not_rowActive_gap H p ⟨pick a₀, by rw [← hu_comp, hpick]⟩
            hnact hgap)
      exact eqRep_trans (ih (by omega)) hstep
  -- Pass 2: move upward right-to-left from `w` to `v`
  let seq2 (m : ℕ) : Fin q → Fin N_hom := fun a => if a.val < q - m then w a else v a
  have hseq2_strict : ∀ m, StrictMono (seq2 m) := by
    intro m a b hab
    by_cases ha : a.val < q - m <;> by_cases hb : b.val < q - m <;> simp only [seq2, ha, hb, ↓reduceIte]
    · exact hw_strict hab
    · exact lt_of_le_of_lt (min_le_right _ _) (hv_strict hab)
    · have : a.val < b.val := hab; omega
    · exact hv_strict hab
  have hseq2_otp : ∀ m, SameOrderType iv (seq2 m ∘ rk) := by
    intro m s t
    rw [← hrk_le s t]
    exact ((hseq2_strict m).le_iff_le).symm
  have hpass2 : ∀ m, m ≤ q →
      (s p).EqRep P G k (wTuple H.grid p (seq2 0 ∘ rk) jv) (wTuple H.grid p (seq2 m ∘ rk) jv) := by
    intro m hm
    induction m with
    | zero =>
      exact eqRep_refl_iff.mpr
        ((H.validRep_of_sameOrderType p (hseq2_otp 0) (sameOrderType_refl jv)).mp hvalid)
    | succ m ih =>
      have hstep : (s p).EqRep P G k
          (wTuple H.grid p (seq2 m ∘ rk) jv) (wTuple H.grid p (seq2 (m + 1) ∘ rk) jv) := by
        let a₀ : Fin q := ⟨q - 1 - m, by omega⟩
        by_cases hle : v a₀ ≤ u a₀
        · have heq_seq : seq2 (m + 1) ∘ rk = seq2 m ∘ rk := by
            funext c
            by_cases hc : (rk c).val = q - 1 - m
            · have hrc : rk c = a₀ := Fin.ext hc
              have h1 : ¬ ((a₀ : Fin q).val < q - (m + 1)) := by simp [a₀]; omega
              have h2 : (a₀ : Fin q).val < q - m := by simp [a₀]; omega
              simp [seq2, hrc, h1, h2, w, min_eq_right hle]
            · have hiff : (rk c).val < q - (m + 1) ↔ (rk c).val < q - m := by omega
              simp [seq2, hiff]
          rw [heq_seq]
          exact eqRep_refl_iff.mpr
            ((H.validRep_of_sameOrderType p (hseq2_otp m) (sameOrderType_refl jv)).mp hvalid)
        · have hlt : u a₀ < v a₀ := lt_of_not_ge hle
          have hnact : ¬ RowActive H p iv jv (u a₀) := by
            intro hact
            have hc0 : iv (pick a₀) = u a₀ := by rw [← hu_comp, hpick]
            have hfeq := hfix (pick a₀) (hc0.symm ▸ hact)
            change v a₀ = iv (pick a₀) at hfeq
            rw [hc0] at hfeq
            exact hlt.ne' hfeq
          have hgap : SameOrderTypeWithGap iv (seq2 m ∘ rk) (seq2 (m + 1) ∘ rk) (u a₀) := by
            refine ⟨hseq2_otp m, hseq2_otp (m + 1), ?_, ?_⟩
            · intro c hc
              have hrc_ne : rk c ≠ a₀ := fun h => hc (by rw [← hu_comp, h])
              have hval_ne : (rk c).val ≠ q - 1 - m := fun h => hrc_ne (Fin.ext h)
              have hiff : (rk c).val < q - (m + 1) ↔ (rk c).val < q - m := by omega
              simp [seq2, hiff]
            · intro c hc
              have hrc : rk c = a₀ := hu_strict.injective (by rw [hu_comp, hc])
              have h1 : (a₀ : Fin q).val < q - m := by simp [a₀]; omega
              have h2 : ¬ ((a₀ : Fin q).val < q - (m + 1)) := by simp [a₀]; omega
              simp [seq2, hrc, h1, h2, w, min_eq_left (le_of_lt hlt), hlt]
          exact eqRep_of_not_rowActive_gap H p ⟨pick a₀, by rw [← hu_comp, hpick]⟩ hnact hgap
      exact eqRep_trans (ih (by omega)) hstep
  have hjoin : seq1 q ∘ rk = seq2 0 ∘ rk := by
    funext c; simp [seq1, seq2]
  have hend : seq2 q ∘ rk = iv' := by
    funext c; simp [seq2, hv_comp]
  have h1 := hpass1 q le_rfl
  rw [hjoin] at h1
  have h2 := hpass2 q le_rfl
  rw [hend] at h2
  exact eqRep_trans h1 h2

/-- **Slide (Columns):** Symmetric column version of `slide_rows`. -/
private theorem slide_cols {P : Params} {k ℓ n N_hom : ℕ}
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    (iv jv jv' : Fin P.K → Fin N_hom)
    (hvalid : (s p).ValidRep P G k (wTuple H.grid p iv jv))
    (hotp : SameOrderType jv jv')
    (hfix : ∀ c : Fin P.K, ColActive H p iv jv (jv c) → jv' c = jv c) :
    (s p).EqRep P G k (wTuple H.grid p iv jv) (wTuple H.grid p iv jv') := by
  let S : Finset (Fin N_hom) := Finset.univ.image jv
  let q : ℕ := S.card
  let e : Fin q ≃o S := S.orderIsoOfFin rfl
  let rk (c : Fin P.K) : Fin q := e.symm ⟨jv c, Finset.mem_image_of_mem jv (Finset.mem_univ c)⟩
  have hrk_le : ∀ s t, rk s ≤ rk t ↔ jv s ≤ jv t := fun s t => by
    change e.symm ⟨jv s, _⟩ ≤ e.symm ⟨jv t, _⟩ ↔ jv s ≤ jv t
    rw [OrderIso.le_iff_le]; rfl
  have hrk_surj : Function.Surjective rk := by
    intro a
    rcases Finset.mem_image.mp (e a).2 with ⟨c, _, hc⟩
    refine ⟨c, ?_⟩
    apply e.injective
    exact Subtype.ext (by simp [rk, hc])
  let u : Fin q → Fin N_hom := fun a => (e a).val
  have hu_strict : StrictMono u := fun a b hab => e.strictMono hab
  have hu_comp : ∀ c, u (rk c) = jv c := fun c => by simp [u, rk]
  let pick (a : Fin q) : Fin P.K := Classical.choose (hrk_surj a)
  have hpick : ∀ a, rk (pick a) = a := fun a => Classical.choose_spec (hrk_surj a)
  let v : Fin q → Fin N_hom := fun a => jv' (pick a)
  have hv_comp : ∀ c, v (rk c) = jv' c := fun c => by
    have heq_jv : jv (pick (rk c)) = jv c := by
      rw [← hu_comp (pick (rk c)), ← hu_comp c, hpick]
    exact (sameOrderType_eq_iff hotp (pick (rk c)) c).mp heq_jv
  have hv_strict : StrictMono v := by
    intro a b hab
    have hlt_jv : jv (pick a) < jv (pick b) := by
      rw [← hu_comp (pick a), ← hu_comp (pick b), hpick, hpick]
      exact hu_strict hab
    exact (sameOrderType_lt_iff hotp (pick a) (pick b)).mp hlt_jv
  let w : Fin q → Fin N_hom := fun a => min (u a) (v a)
  have hw_strict : StrictMono w := fun a b hab =>
    lt_min (lt_of_le_of_lt (min_le_left _ _) (hu_strict hab))
           (lt_of_le_of_lt (min_le_right _ _) (hv_strict hab))
  let seq1 (m : ℕ) : Fin q → Fin N_hom := fun a => if a.val < m then w a else u a
  have hseq1_strict : ∀ m, StrictMono (seq1 m) := by
    intro m a b hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m <;> simp only [seq1, ha, hb, ↓reduceIte]
    · exact hw_strict hab
    · exact lt_of_le_of_lt (min_le_left _ _) (hu_strict hab)
    · have : a.val < b.val := hab; omega
    · exact hu_strict hab
  have hseq1_otp : ∀ m, SameOrderType jv (seq1 m ∘ rk) := by
    intro m s t
    rw [← hrk_le s t]
    exact ((hseq1_strict m).le_iff_le).symm
  have hpass1 : ∀ m, m ≤ q →
      (s p).EqRep P G k (wTuple H.grid p iv jv) (wTuple H.grid p iv (seq1 m ∘ rk)) := by
    intro m hm
    induction m with
    | zero =>
      have h0 : seq1 0 ∘ rk = jv := by funext c; simp [seq1, hu_comp]
      rw [h0]; exact eqRep_refl_iff.mpr hvalid
    | succ m ih =>
      have hstep : (s p).EqRep P G k
          (wTuple H.grid p iv (seq1 m ∘ rk)) (wTuple H.grid p iv (seq1 (m + 1) ∘ rk)) := by
        let a₀ : Fin q := ⟨m, by omega⟩
        by_cases hle : u a₀ ≤ v a₀
        · have heq_seq : seq1 (m + 1) ∘ rk = seq1 m ∘ rk := by
            funext c
            by_cases hc : (rk c).val = m
            · have hrc : rk c = a₀ := Fin.ext hc
              have h1 : a₀.val < m + 1 := by simp [a₀]
              have h2 : ¬ a₀.val < m := by simp [a₀]
              simp only [Function.comp_apply, seq1, hrc, h1, h2, ↓reduceIte, w]
              exact min_eq_left hle
            · have hiff : (rk c).val < m + 1 ↔ (rk c).val < m := by omega
              simp only [Function.comp_apply, seq1, hiff]
          rw [heq_seq]
          exact eqRep_refl_iff.mpr
            ((H.validRep_of_sameOrderType p (sameOrderType_refl iv) (hseq1_otp m)).mp hvalid)
        · have hlt : v a₀ < u a₀ := lt_of_not_ge hle
          have hnact : ¬ ColActive H p iv jv (u a₀) := by
            intro hact
            have hc0 : jv (pick a₀) = u a₀ := by rw [← hu_comp, hpick]
            have hfeq := hfix (pick a₀) (hc0.symm ▸ hact)
            change v a₀ = jv (pick a₀) at hfeq
            rw [hc0] at hfeq
            exact hlt.ne hfeq
          have hgap : SameOrderTypeWithGap jv (seq1 (m + 1) ∘ rk) (seq1 m ∘ rk) (u a₀) := by
            refine ⟨hseq1_otp (m + 1), hseq1_otp m, ?_, ?_⟩
            · intro c hc
              have hrc_ne : rk c ≠ a₀ := fun h => hc (by rw [← hu_comp, h])
              have hval_ne : (rk c).val ≠ m := fun h => hrc_ne (Fin.ext h)
              have hiff : (rk c).val < m + 1 ↔ (rk c).val < m := by omega
              simp only [Function.comp_apply, seq1, hiff]
            · intro c hc
              have hrc : rk c = a₀ := hu_strict.injective (by rw [hu_comp, hc])
              have h1 : a₀.val < m + 1 := by simp [a₀]
              have h2 : ¬ a₀.val < m := by simp [a₀]
              simp only [Function.comp_apply, seq1, hrc, h1, h2, ↓reduceIte, w,
                min_eq_right (le_of_lt hlt)]
              exact hlt
          exact eqRep_symm (eqRep_of_not_colActive_gap H p ⟨pick a₀, by rw [← hu_comp, hpick]⟩
            hnact hgap)
      exact eqRep_trans (ih (by omega)) hstep
  let seq2 (m : ℕ) : Fin q → Fin N_hom := fun a => if a.val < q - m then w a else v a
  have hseq2_strict : ∀ m, StrictMono (seq2 m) := by
    intro m a b hab
    by_cases ha : a.val < q - m <;> by_cases hb : b.val < q - m <;> simp only [seq2, ha, hb, ↓reduceIte]
    · exact hw_strict hab
    · exact lt_of_le_of_lt (min_le_right _ _) (hv_strict hab)
    · have : a.val < b.val := hab; omega
    · exact hv_strict hab
  have hseq2_otp : ∀ m, SameOrderType jv (seq2 m ∘ rk) := by
    intro m s t
    rw [← hrk_le s t]
    exact ((hseq2_strict m).le_iff_le).symm
  have hpass2 : ∀ m, m ≤ q →
      (s p).EqRep P G k (wTuple H.grid p iv (seq2 0 ∘ rk)) (wTuple H.grid p iv (seq2 m ∘ rk)) := by
    intro m hm
    induction m with
    | zero =>
      exact eqRep_refl_iff.mpr
        ((H.validRep_of_sameOrderType p (sameOrderType_refl iv) (hseq2_otp 0)).mp hvalid)
    | succ m ih =>
      have hstep : (s p).EqRep P G k
          (wTuple H.grid p iv (seq2 m ∘ rk)) (wTuple H.grid p iv (seq2 (m + 1) ∘ rk)) := by
        let a₀ : Fin q := ⟨q - 1 - m, by omega⟩
        by_cases hle : v a₀ ≤ u a₀
        · have heq_seq : seq2 (m + 1) ∘ rk = seq2 m ∘ rk := by
            funext c
            by_cases hc : (rk c).val = q - 1 - m
            · have hrc : rk c = a₀ := Fin.ext hc
              have h1 : ¬ ((a₀ : Fin q).val < q - (m + 1)) := by simp [a₀]; omega
              have h2 : (a₀ : Fin q).val < q - m := by simp [a₀]; omega
              simp [seq2, hrc, h1, h2, w, min_eq_right hle]
            · have hiff : (rk c).val < q - (m + 1) ↔ (rk c).val < q - m := by omega
              simp [seq2, hiff]
          rw [heq_seq]
          exact eqRep_refl_iff.mpr
            ((H.validRep_of_sameOrderType p (sameOrderType_refl iv) (hseq2_otp m)).mp hvalid)
        · have hlt : u a₀ < v a₀ := lt_of_not_ge hle
          have hnact : ¬ ColActive H p iv jv (u a₀) := by
            intro hact
            have hc0 : jv (pick a₀) = u a₀ := by rw [← hu_comp, hpick]
            have hfeq := hfix (pick a₀) (hc0.symm ▸ hact)
            change v a₀ = jv (pick a₀) at hfeq
            rw [hc0] at hfeq
            exact hlt.ne' hfeq
          have hgap : SameOrderTypeWithGap jv (seq2 m ∘ rk) (seq2 (m + 1) ∘ rk) (u a₀) := by
            refine ⟨hseq2_otp m, hseq2_otp (m + 1), ?_, ?_⟩
            · intro c hc
              have hrc_ne : rk c ≠ a₀ := fun h => hc (by rw [← hu_comp, h])
              have hval_ne : (rk c).val ≠ q - 1 - m := fun h => hrc_ne (Fin.ext h)
              have hiff : (rk c).val < q - (m + 1) ↔ (rk c).val < q - m := by omega
              simp [seq2, hiff]
            · intro c hc
              have hrc : rk c = a₀ := hu_strict.injective (by rw [hu_comp, hc])
              have h1 : (a₀ : Fin q).val < q - m := by simp [a₀]; omega
              have h2 : ¬ ((a₀ : Fin q).val < q - (m + 1)) := by simp [a₀]; omega
              simp [seq2, hrc, h1, h2, w, min_eq_left (le_of_lt hlt), hlt]
          exact eqRep_of_not_colActive_gap H p ⟨pick a₀, by rw [← hu_comp, hpick]⟩ hnact hgap
      exact eqRep_trans (ih (by omega)) hstep
  have hjoin : seq1 q ∘ rk = seq2 0 ∘ rk := by
    funext c; simp [seq1, seq2]
  have hend : seq2 q ∘ rk = jv' := by
    funext c; simp [seq2, hv_comp]
  have h1 := hpass1 q le_rfl
  rw [hjoin] at h1
  have h2 := hpass2 q le_rfl
  rw [hend] at h2
  exact eqRep_trans h1 h2

/-- Pack any `K`-tuple into the lower reserve `[0, K)` preserving order type. -/
private theorem exists_pack_low {K N : ℕ} (hKN : K ≤ N) (v : Fin K → Fin N) :
    ∃ v' : Fin K → Fin N, SameOrderType v v' ∧ ∀ c, (v' c).val < K := by
  let S : Finset (Fin N) := Finset.univ.image v
  have hS_le : S.card ≤ K := (Finset.card_image_le).trans (by simp)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let rk (c : Fin K) : Fin S.card := e.symm ⟨v c, Finset.mem_image_of_mem v (Finset.mem_univ c)⟩
  refine ⟨fun c => ⟨(rk c).val, by have := (rk c).isLt; omega⟩, ?_, fun c => by
    dsimp; have := (rk c).isLt; omega⟩
  intro s t
  change v s ≤ v t ↔ (rk s).val ≤ (rk t).val
  have : rk s ≤ rk t ↔ v s ≤ v t := by
    change e.symm ⟨v s, _⟩ ≤ e.symm ⟨v t, _⟩ ↔ v s ≤ v t
    rw [OrderIso.le_iff_le]; rfl
  exact this.symm

/-- Slide all inactive values of `v` into `[0, K) ∪ [N - K, N)` while keeping a single middle
value `α ∈ [K, N - K)` fixed. -/
private theorem exists_pack_around {K N : ℕ} (hKN : 2 * K ≤ N) (v : Fin K → Fin N)
    (α : Fin N) (hα1 : K ≤ α.val) (hα2 : α.val < N - K) :
    ∃ v' : Fin K → Fin N, SameOrderType v v' ∧
      (∀ c, v c = α → v' c = α) ∧
      (∀ c, v c ≠ α → (v' c).val < K ∨ N - K ≤ (v' c).val) := by
  let S : Finset (Fin N) := Finset.univ.image v
  have hS_le : S.card ≤ K := (Finset.card_image_le).trans (by simp)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let rk (c : Fin K) : Fin S.card := e.symm ⟨v c, Finset.mem_image_of_mem v (Finset.mem_univ c)⟩
  have hrk_le : ∀ s t, rk s ≤ rk t ↔ v s ≤ v t := fun s t => by
    change e.symm ⟨v s, _⟩ ≤ e.symm ⟨v t, _⟩ ↔ v s ≤ v t
    rw [OrderIso.le_iff_le]; rfl
  let u (a : Fin S.card) : Fin N := (e a).val
  have hu_strict : StrictMono u := fun a b hab => e.strictMono hab
  have hu_comp : ∀ c, u (rk c) = v c := fun c => by simp [u, rk]
  let f : Fin S.card → Fin N := fun a =>
    if u a < α then ⟨a.val, by have := a.isLt; omega⟩
    else if u a = α then α
    else ⟨N - K + a.val, by have := a.isLt; omega⟩
  have hf_strict : StrictMono f := by
    intro a b hab
    have huab : u a < u b := hu_strict hab
    have ha_lt : a.val < K := lt_of_lt_of_le a.isLt hS_le
    have hb_lt : b.val < K := lt_of_lt_of_le b.isLt hS_le
    have hab_val : a.val < b.val := hab
    by_cases ha1 : u a < α
    · by_cases hb1 : u b < α
      · rw [show f a = ⟨a.val, by have := a.isLt; omega⟩ by simp [f, ha1],
            show f b = ⟨b.val, by have := b.isLt; omega⟩ by simp [f, hb1]]
        exact Fin.lt_def.mpr hab_val
      · by_cases hb2 : u b = α
        · rw [show f a = ⟨a.val, by have := a.isLt; omega⟩ by simp [f, ha1],
              show f b = α by simp [f, hb2]]
          rw [Fin.lt_def]; dsimp; omega
        · rw [show f a = ⟨a.val, by have := a.isLt; omega⟩ by simp [f, ha1],
              show f b = ⟨N - K + b.val, by have := b.isLt; omega⟩ by simp [f, hb1, hb2]]
          rw [Fin.lt_def]; dsimp; omega
    · by_cases ha2 : u a = α
      · have hb1 : ¬ u b < α := not_lt_of_ge (le_of_lt (ha2 ▸ huab))
        have hb2 : u b ≠ α := (ha2 ▸ huab).ne'
        rw [show f a = α by simp [f, ha2],
            show f b = ⟨N - K + b.val, by have := b.isLt; omega⟩ by simp [f, hb1, hb2]]
        rw [Fin.lt_def]; dsimp; omega
      · have hαa : α < u a := lt_of_le_of_ne (le_of_not_gt ha1) (Ne.symm ha2)
        have hαb : α < u b := hαa.trans huab
        have hb1 : ¬ u b < α := not_lt_of_ge (le_of_lt hαb)
        have hb2 : u b ≠ α := hαb.ne'
        rw [show f a = ⟨N - K + a.val, by have := a.isLt; omega⟩ by simp [f, ha1, ha2],
            show f b = ⟨N - K + b.val, by have := b.isLt; omega⟩ by simp [f, hb1, hb2]]
        rw [Fin.lt_def]; dsimp; omega
  refine ⟨f ∘ rk, ?_, ?_, ?_⟩
  · intro s t
    rw [← hrk_le s t]
    exact (hf_strict.le_iff_le).symm
  · intro c hc
    have h2 : u (rk c) = α := by rw [hu_comp, hc]
    simp [f, h2]
  · intro c hc
    have h2 : u (rk c) ≠ α := by rw [hu_comp]; exact hc
    by_cases h1 : u (rk c) < α
    · left; simp only [Function.comp_apply, f, h1, ↓reduceIte]; exact lt_of_lt_of_le (rk c).isLt hS_le
    · right; simp only [Function.comp_apply, f, h1, h2, ↓reduceIte]; omega

/-! ## 4. Two-Slot (TS) and Index-Conservation (IC) (Theorem 4.3 Step 5) -/

/-- Order-type-invariant `M₀ × M₀` table (`M₀ ≥ 3`) that is strictly non-constant along both
axes is globally injective. -/
private theorem injective_of_order_invariant_and_axes {M₀ : ℕ} (hM0 : 3 ≤ M₀) {α : Type*}
    (X : Fin M₀ → Fin M₀ → α)
    (hinv : ∀ u₁ u₂ u₁' u₂' v₁ v₂ v₁' v₂' : Fin M₀,
      (u₁ ≤ u₂ ↔ u₁' ≤ u₂') → (u₂ ≤ u₁ ↔ u₂' ≤ u₁') →
      (v₁ ≤ v₂ ↔ v₁' ≤ v₂') → (v₂ ≤ v₁ ↔ v₂' ≤ v₁') →
      (X u₁ v₁ = X u₂ v₂ ↔ X u₁' v₁' = X u₂' v₂'))
    (hrow : ∀ u₁ u₂ v : Fin M₀, u₁ < u₂ → X u₁ v ≠ X u₂ v)
    (hcol : ∀ u v₁ v₂ : Fin M₀, v₁ < v₂ → X u v₁ ≠ X u v₂) :
    Function.Injective (fun p : Fin M₀ × Fin M₀ => X p.1 p.2) := by
  have hlt_lt : ∀ u₁ u₂ v₁ v₂ : Fin M₀, u₁ < u₂ → v₁ < v₂ → X u₁ v₁ ≠ X u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv heq
    let i0 : Fin M₀ := ⟨0, by omega⟩
    let i1 : Fin M₀ := ⟨1, by omega⟩
    let i2 : Fin M₀ := ⟨2, by omega⟩
    have h10 : X i1 i0 = X i2 i2 := (hinv u₁ u₂ i1 i2 v₁ v₂ i0 i2
      (by simp [le_of_lt hu, i1, i2]) (by simp [not_le_of_gt hu, i1, i2])
      (by simp [le_of_lt hv, i0, i2]) (by simp [not_le_of_gt hv, i0, i2])).mp heq
    have h11 : X i1 i1 = X i2 i2 := (hinv u₁ u₂ i1 i2 v₁ v₂ i1 i2
      (by simp [le_of_lt hu, i1, i2]) (by simp [not_le_of_gt hu, i1, i2])
      (by simp [le_of_lt hv, i1, i2]) (by simp [not_le_of_gt hv, i1, i2])).mp heq
    exact hcol i1 i0 i1 (by simp [Fin.lt_def, i0, i1]) (h10.trans h11.symm)
  have hlt_gt : ∀ u₁ u₂ v₁ v₂ : Fin M₀, u₁ < u₂ → v₂ < v₁ → X u₁ v₁ ≠ X u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv heq
    let i0 : Fin M₀ := ⟨0, by omega⟩
    let i1 : Fin M₀ := ⟨1, by omega⟩
    let i2 : Fin M₀ := ⟨2, by omega⟩
    have h12 : X i1 i2 = X i2 i0 := (hinv u₁ u₂ i1 i2 v₁ v₂ i2 i0
      (by simp [le_of_lt hu, i1, i2]) (by simp [not_le_of_gt hu, i1, i2])
      (by simp [not_le_of_gt hv, i0, i2]) (by simp [le_of_lt hv, i0, i2])).mp heq
    have h11 : X i1 i1 = X i2 i0 := (hinv u₁ u₂ i1 i2 v₁ v₂ i1 i0
      (by simp [le_of_lt hu, i1, i2]) (by simp [not_le_of_gt hu, i1, i2])
      (by simp [not_le_of_gt hv, i0, i1]) (by simp [le_of_lt hv, i0, i1])).mp heq
    exact hcol i1 i1 i2 (by simp [Fin.lt_def, i1, i2]) (h11.trans h12.symm)
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
  rcases lt_trichotomy u₁ u₂ with hu | rfl | hu
  · rcases lt_trichotomy v₁ v₂ with hv | rfl | hv
    · exact absurd heq (hlt_lt u₁ u₂ v₁ v₂ hu hv)
    · exact absurd heq (hrow u₁ u₂ v₁ hu)
    · exact absurd heq (hlt_gt u₁ u₂ v₁ v₂ hu hv)
  · rcases lt_trichotomy v₁ v₂ with hv | rfl | hv
    · exact absurd heq (hcol u₁ v₁ v₂ hv)
    · rfl
    · exact absurd heq.symm (hcol u₁ v₂ v₁ hv)
  · rcases lt_trichotomy v₁ v₂ with hv | rfl | hv
    · exact absurd heq.symm (hlt_gt u₂ u₁ v₂ v₁ hu hv)
    · exact absurd heq.symm (hrow u₂ u₁ v₁ hu)
    · exact absurd heq.symm (hlt_lt u₂ u₁ v₂ v₁ hu hv)

private theorem mergeTuple_zero {P : Params} {V : Type*} {part : IdxPart P} {c₀ ξ ζ : P.Idx → V}
    {i : P.Idx} (h : part i = 0) : mergeTuple part c₀ ξ ζ i = c₀ i := by
  simp [mergeTuple, h]

private theorem mergeTuple_one {P : Params} {V : Type*} {part : IdxPart P} {c₀ ξ ζ : P.Idx → V}
    {i : P.Idx} (h : part i = 1) : mergeTuple part c₀ ξ ζ i = ξ i := by
  simp [mergeTuple, h]

private theorem mergeTuple_two {P : Params} {V : Type*} {part : IdxPart P} {c₀ ξ ζ : P.Idx → V}
    {i : P.Idx} (h : part i = 2) : mergeTuple part c₀ ξ ζ i = ζ i := by
  simp [mergeTuple, h]

/-- Expand a single slot `r` in a `K`-tuple `v` into an `M₀`-block inside `Fin N_hom`. -/
private theorem exists_expand_one {K N M₀ : ℕ} (hM0 : 1 ≤ M₀) (hKN : K + M₀ ≤ N)
    (v : Fin K → Fin N) (r : Fin N) (hr : ∃ c, v c = r) :
    ∃ (f : Fin M₀ → Fin K → Fin N),
      (∀ u, SameOrderType v (f u)) ∧
      (∀ c, v c ≠ r → ∀ u₁ u₂, f u₁ c = f u₂ c) ∧
      (∀ u₁ u₂, u₁ < u₂ → SameOrderTypeWithGap v (f u₁) (f u₂) r) ∧
      (∀ u₁ u₂ u₁' u₂' : Fin M₀,
        (u₁ ≤ u₂ ↔ u₁' ≤ u₂') → (u₂ ≤ u₁ ↔ u₂' ≤ u₁') →
        SameOrderType (appendK (f u₁) (f u₂)) (appendK (f u₁') (f u₂'))) := by
  let S : Finset (Fin N) := Finset.univ.image v
  have hS_le : S.card ≤ K := (Finset.card_image_le).trans (by simp)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let rk (c : Fin K) : Fin S.card := e.symm ⟨v c, Finset.mem_image_of_mem v (Finset.mem_univ c)⟩
  have hrk_le : ∀ s t, rk s ≤ rk t ↔ v s ≤ v t := fun s t => by
    change e.symm ⟨v s, _⟩ ≤ e.symm ⟨v t, _⟩ ↔ v s ≤ v t
    rw [OrderIso.le_iff_le]; rfl
  have hr_mem : r ∈ S := by
    rcases hr with ⟨c, rfl⟩; exact Finset.mem_image_of_mem v (Finset.mem_univ c)
  let ar : Fin S.card := e.symm ⟨r, hr_mem⟩
  have hrk_eq_ar : ∀ c, rk c = ar ↔ v c = r := by
    intro c
    constructor
    · intro h; simpa [rk, ar] using congrArg (fun a => (e a).val) h
    · intro h; apply e.injective; exact Subtype.ext (by simp [rk, ar, h])
  let g (u : Fin M₀) (a : Fin S.card) : Fin N :=
    if a < ar then ⟨a.val, by have := a.isLt; omega⟩
    else if a = ar then ⟨a.val + u.val, by have := a.isLt; have := u.isLt; omega⟩
    else ⟨a.val + (M₀ - 1), by have := a.isLt; omega⟩
  have hg_lt : ∀ u a, a < ar → (g u a).val = a.val := fun u a h => by simp [g, h]
  have hg_eq : ∀ u a, a = ar → (g u a).val = a.val + u.val := fun u a h => by simp [g, h]
  have hg_gt : ∀ u a, ar < a → (g u a).val = a.val + (M₀ - 1) := fun u a h => by
    have h1 : ¬ a < ar := not_lt_of_gt h
    have h2 : a ≠ ar := ne_of_gt h
    simp [g, h1, h2]
  have hg_cmp : ∀ u₁ u₂ a b, a < b → g u₁ a < g u₂ b := by
    intro u₁ u₂ a b hab
    rw [Fin.lt_def]
    have hab' : a.val < b.val := hab
    have hu1 : u₁.val < M₀ := u₁.isLt
    have hu2 : u₂.val < M₀ := u₂.isLt
    rcases lt_trichotomy a ar with ha | rfl | ha
    · rcases lt_trichotomy b ar with hb | rfl | hb
      · rw [hg_lt u₁ a ha, hg_lt u₂ b hb]; omega
      · rw [hg_lt u₁ a ha, hg_eq u₂ ar rfl]; omega
      · rw [hg_lt u₁ a ha, hg_gt u₂ b hb]; omega
    · rw [hg_eq u₁ ar rfl, hg_gt u₂ b hab]; omega
    · rw [hg_gt u₁ a ha, hg_gt u₂ b (ha.trans hab)]; omega
  have hg_le_iff : ∀ u₁ u₂ a b,
      g u₁ a ≤ g u₂ b ↔ a < b ∨ (a = b ∧ (a = ar → u₁ ≤ u₂)) := by
    intro u₁ u₂ a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [le_of_lt (hg_cmp u₁ u₂ a b hab), hab]
    · constructor
      · intro h
        right; refine ⟨rfl, fun ha => ?_⟩
        rw [Fin.le_iff_val_le_val, hg_eq u₁ a ha, hg_eq u₂ a ha] at h
        rw [Fin.le_iff_val_le_val]; omega
      · rintro (h | ⟨_, h⟩)
        · exact absurd h (lt_irrefl _)
        · rw [Fin.le_iff_val_le_val]
          rcases lt_trichotomy a ar with ha | rfl | ha
          · rw [hg_lt u₁ a ha, hg_lt u₂ a ha]
          · rw [hg_eq u₁ ar rfl, hg_eq u₂ ar rfl]; have := h rfl; rw [Fin.le_iff_val_le_val] at this; omega
          · rw [hg_gt u₁ a ha, hg_gt u₂ a ha]
    · exact ⟨fun h => absurd h (not_le_of_gt (hg_cmp u₂ u₁ b a hba)),
        fun h => by rcases h with h | ⟨rfl, _⟩; exact absurd h (lt_asymm hba); exact absurd hba (lt_irrefl _)⟩
  let f : Fin M₀ → Fin K → Fin N := fun u c => g u (rk c)
  have hf_otp : ∀ u, SameOrderType v (f u) := by
    intro u s t
    rw [← hrk_le s t]
    change rk s ≤ rk t ↔ g u (rk s) ≤ g u (rk t)
    rw [hg_le_iff]
    simp [le_iff_lt_or_eq]
  refine ⟨f, hf_otp, ?_, ?_, ?_⟩
  · intro c hc u₁ u₂
    have hne : rk c ≠ ar := fun h => hc ((hrk_eq_ar c).mp h)
    apply Fin.ext
    rcases lt_trichotomy (rk c) ar with ha | ha | ha
    · rw [hg_lt u₁ _ ha, hg_lt u₂ _ ha]
    · exact absurd ha hne
    · rw [hg_gt u₁ _ ha, hg_gt u₂ _ ha]
  · intro u₁ u₂ hu
    refine ⟨hf_otp u₁, hf_otp u₂, ?_, ?_⟩
    · intro c hc
      have hne : rk c ≠ ar := fun h => hc ((hrk_eq_ar c).mp h)
      apply Fin.ext
      rcases lt_trichotomy (rk c) ar with ha | ha | ha
      · rw [hg_lt u₁ _ ha, hg_lt u₂ _ ha]
      · exact absurd ha hne
      · rw [hg_gt u₁ _ ha, hg_gt u₂ _ ha]
    · intro c hc
      have heq : rk c = ar := (hrk_eq_ar c).mpr hc
      rw [Fin.lt_def] at hu ⊢
      change (g u₁ (rk c)).val < (g u₂ (rk c)).val
      rw [hg_eq u₁ _ heq, hg_eq u₂ _ heq]
      omega
  · intro u₁ u₂ u₁' u₂' h12 h21
    refine sameOrderType_appendK
      (fun s t => ((hf_otp u₁ s t).symm.trans (hf_otp u₁' s t)))
      (fun s t => ((hf_otp u₂ s t).symm.trans (hf_otp u₂' s t)))
      (fun s t => by
        change g u₁ (rk s) ≤ g u₂ (rk t) ↔ g u₁' (rk s) ≤ g u₂' (rk t)
        rw [hg_le_iff, hg_le_iff, h12])
      (fun s t => by
        change g u₂ (rk s) ≤ g u₁ (rk t) ↔ g u₂' (rk s) ≤ g u₁' (rk t)
        rw [hg_le_iff, hg_le_iff, h21])

/-- Expand two distinct slots `r₁ < r₂` in a `K`-tuple `v` into disjoint `M₀`-blocks inside
`Fin N_hom`. -/
private theorem exists_expand_two {K N M₀ : ℕ} (hM0 : 1 ≤ M₀) (hKN : K + 2 * M₀ ≤ N)
    (v : Fin K → Fin N) (r₁ r₂ : Fin N) (h12 : r₁ < r₂)
    (hr1 : ∃ c, v c = r₁) (hr2 : ∃ c, v c = r₂) :
    ∃ (f : Fin M₀ → Fin M₀ → Fin K → Fin N),
      (∀ u w, SameOrderType v (f u w)) ∧
      (∀ c, v c ≠ r₁ → v c ≠ r₂ → ∀ u₁ w₁ u₂ w₂, f u₁ w₁ c = f u₂ w₂ c) ∧
      (∀ c, v c = r₁ → ∀ u w₁ w₂, f u w₁ c = f u w₂ c) ∧
      (∀ c, v c = r₂ → ∀ u₁ u₂ w, f u₁ w c = f u₂ w c) ∧
      (∀ u₁ u₂ w, u₁ < u₂ → SameOrderTypeWithGap v (f u₁ w) (f u₂ w) r₁) ∧
      (∀ u w₁ w₂, w₁ < w₂ → SameOrderTypeWithGap v (f u w₁) (f u w₂) r₂) ∧
      (∀ u₁ u₂ u₁' u₂' w₁ w₂ w₁' w₂' : Fin M₀,
        (u₁ ≤ u₂ ↔ u₁' ≤ u₂') → (u₂ ≤ u₁ ↔ u₂' ≤ u₁') →
        (w₁ ≤ w₂ ↔ w₁' ≤ w₂') → (w₂ ≤ w₁ ↔ w₂' ≤ w₁') →
        SameOrderType (appendK (f u₁ w₁) (f u₂ w₂)) (appendK (f u₁' w₁') (f u₂' w₂'))) := by
  let S : Finset (Fin N) := Finset.univ.image v
  have hS_le : S.card ≤ K := (Finset.card_image_le).trans (by simp)
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let rk (c : Fin K) : Fin S.card := e.symm ⟨v c, Finset.mem_image_of_mem v (Finset.mem_univ c)⟩
  have hrk_le : ∀ s t, rk s ≤ rk t ↔ v s ≤ v t := fun s t => by
    change e.symm ⟨v s, _⟩ ≤ e.symm ⟨v t, _⟩ ↔ v s ≤ v t
    rw [OrderIso.le_iff_le]; rfl
  have hr1_mem : r₁ ∈ S := by
    rcases hr1 with ⟨c, rfl⟩; exact Finset.mem_image_of_mem v (Finset.mem_univ c)
  have hr2_mem : r₂ ∈ S := by
    rcases hr2 with ⟨c, rfl⟩; exact Finset.mem_image_of_mem v (Finset.mem_univ c)
  let a₁ : Fin S.card := e.symm ⟨r₁, hr1_mem⟩
  let a₂ : Fin S.card := e.symm ⟨r₂, hr2_mem⟩
  have ha12 : a₁ < a₂ := by
    change e.symm ⟨r₁, hr1_mem⟩ < e.symm ⟨r₂, hr2_mem⟩
    rw [OrderIso.lt_iff_lt]; exact h12
  have hrk_eq_a1 : ∀ c, rk c = a₁ ↔ v c = r₁ := by
    intro c
    constructor
    · intro h; simpa [rk, a₁] using congrArg (fun a => (e a).val) h
    · intro h; apply e.injective; exact Subtype.ext (by simp [rk, a₁, h])
  have hrk_eq_a2 : ∀ c, rk c = a₂ ↔ v c = r₂ := by
    intro c
    constructor
    · intro h; simpa [rk, a₂] using congrArg (fun a => (e a).val) h
    · intro h; apply e.injective; exact Subtype.ext (by simp [rk, a₂, h])
  let g (u w : Fin M₀) (a : Fin S.card) : Fin N :=
    if a < a₁ then ⟨a.val, by have := a.isLt; omega⟩
    else if a = a₁ then ⟨a.val + u.val, by have := a.isLt; have := u.isLt; omega⟩
    else if a < a₂ then ⟨a.val + (M₀ - 1), by have := a.isLt; omega⟩
    else if a = a₂ then ⟨a.val + (M₀ - 1) + w.val, by have := a.isLt; have := w.isLt; omega⟩
    else ⟨a.val + 2 * (M₀ - 1), by have := a.isLt; omega⟩
  have hg1 : ∀ u w a, a < a₁ → (g u w a).val = a.val := fun u w a h => by simp [g, h]
  have hg2 : ∀ u w a, a = a₁ → (g u w a).val = a.val + u.val := fun u w a h => by simp [g, h]
  have hg3 : ∀ u w a, a₁ < a → a < a₂ → (g u w a).val = a.val + (M₀ - 1) := fun u w a h1 h2 => by
    have hlt1 : ¬ a < a₁ := not_lt_of_gt h1
    have hne1 : a ≠ a₁ := ne_of_gt h1
    simp [g, hlt1, hne1, h2]
  have hg4 : ∀ u w a, a = a₂ → (g u w a).val = a.val + (M₀ - 1) + w.val := fun u w a h => by
    subst h
    have hlt1 : ¬ a₂ < a₁ := not_lt_of_gt ha12
    have hne1 : a₂ ≠ a₁ := ne_of_gt ha12
    simp [g, hlt1, hne1]
  have hg5 : ∀ u w a, a₂ < a → (g u w a).val = a.val + 2 * (M₀ - 1) := fun u w a h => by
    have h1 : a₁ < a := ha12.trans h
    have hlt1 : ¬ a < a₁ := not_lt_of_gt h1
    have hne1 : a ≠ a₁ := ne_of_gt h1
    have hlt2 : ¬ a < a₂ := not_lt_of_gt h
    have hne2 : a ≠ a₂ := ne_of_gt h
    simp [g, hlt1, hne1, hlt2, hne2]
  have hg_cmp : ∀ u₁ w₁ u₂ w₂ a b, a < b → g u₁ w₁ a < g u₂ w₂ b := by
    intro u₁ w₁ u₂ w₂ a b hab
    rw [Fin.lt_def]
    have hab' : a.val < b.val := hab
    have hu1 : u₁.val < M₀ := u₁.isLt
    have hw1 : w₁.val < M₀ := w₁.isLt
    have hu2 : u₂.val < M₀ := u₂.isLt
    have hw2 : w₂.val < M₀ := w₂.isLt
    rcases lt_trichotomy a a₁ with ha1 | rfl | ha1
    · rcases lt_trichotomy b a₁ with hb1 | rfl | hb1
      · rw [hg1 u₁ w₁ a ha1, hg1 u₂ w₂ b hb1]; omega
      · rw [hg1 u₁ w₁ a ha1, hg2 u₂ w₂ a₁ rfl]; omega
      · rcases lt_trichotomy b a₂ with hb2 | rfl | hb2
        · rw [hg1 u₁ w₁ a ha1, hg3 u₂ w₂ b hb1 hb2]; omega
        · rw [hg1 u₁ w₁ a ha1, hg4 u₂ w₂ a₂ rfl]; omega
        · rw [hg1 u₁ w₁ a ha1, hg5 u₂ w₂ b hb2]; omega
    · rcases lt_trichotomy b a₂ with hb2 | rfl | hb2
      · rw [hg2 u₁ w₁ a₁ rfl, hg3 u₂ w₂ b hab hb2]; omega
      · rw [hg2 u₁ w₁ a₁ rfl, hg4 u₂ w₂ a₂ rfl]; omega
      · rw [hg2 u₁ w₁ a₁ rfl, hg5 u₂ w₂ b hb2]; omega
    · rcases lt_trichotomy a a₂ with ha2 | rfl | ha2
      · rcases lt_trichotomy b a₂ with hb2 | rfl | hb2
        · rw [hg3 u₁ w₁ a ha1 ha2, hg3 u₂ w₂ b (ha1.trans hab) hb2]; omega
        · rw [hg3 u₁ w₁ a ha1 ha2, hg4 u₂ w₂ a₂ rfl]; omega
        · rw [hg3 u₁ w₁ a ha1 ha2, hg5 u₂ w₂ b hb2]; omega
      · rw [hg4 u₁ w₁ a₂ rfl, hg5 u₂ w₂ b hab]; omega
      · rw [hg5 u₁ w₁ a ha2, hg5 u₂ w₂ b (ha2.trans hab)]; omega
  have hg_le_iff : ∀ u₁ w₁ u₂ w₂ a b,
      g u₁ w₁ a ≤ g u₂ w₂ b ↔
        a < b ∨ (a = b ∧ (a = a₁ → u₁ ≤ u₂) ∧ (a = a₂ → w₁ ≤ w₂)) := by
    intro u₁ w₁ u₂ w₂ a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · simp [le_of_lt (hg_cmp u₁ w₁ u₂ w₂ a b hab), hab]
    · constructor
      · intro h
        right; refine ⟨rfl, fun ha => ?_, fun ha => ?_⟩
        · rw [Fin.le_iff_val_le_val, hg2 u₁ w₁ a ha, hg2 u₂ w₂ a ha] at h
          rw [Fin.le_iff_val_le_val]; omega
        · rw [Fin.le_iff_val_le_val, hg4 u₁ w₁ a ha, hg4 u₂ w₂ a ha] at h
          rw [Fin.le_iff_val_le_val]; omega
      · rintro (h | ⟨_, hu, hw⟩)
        · exact absurd h (lt_irrefl _)
        · rw [Fin.le_iff_val_le_val]
          rcases lt_trichotomy a a₁ with ha1 | rfl | ha1
          · rw [hg1 u₁ w₁ a ha1, hg1 u₂ w₂ a ha1]
          · rw [hg2 u₁ w₁ a₁ rfl, hg2 u₂ w₂ a₁ rfl]; have := hu rfl; rw [Fin.le_iff_val_le_val] at this; omega
          · rcases lt_trichotomy a a₂ with ha2 | rfl | ha2
            · rw [hg3 u₁ w₁ a ha1 ha2, hg3 u₂ w₂ a ha1 ha2]
            · rw [hg4 u₁ w₁ a₂ rfl, hg4 u₂ w₂ a₂ rfl]; have := hw rfl; rw [Fin.le_iff_val_le_val] at this; omega
            · rw [hg5 u₁ w₁ a ha2, hg5 u₂ w₂ a ha2]
    · exact ⟨fun h => absurd h (not_le_of_gt (hg_cmp u₂ w₂ u₁ w₁ b a hba)),
        fun h => by rcases h with h | ⟨rfl, _⟩; exact absurd h (lt_asymm hba); exact absurd hba (lt_irrefl _)⟩
  let f : Fin M₀ → Fin M₀ → Fin K → Fin N := fun u w c => g u w (rk c)
  have hf_otp : ∀ u w, SameOrderType v (f u w) := by
    intro u w s t
    rw [← hrk_le s t]
    change rk s ≤ rk t ↔ g u w (rk s) ≤ g u w (rk t)
    rw [hg_le_iff]
    simp [le_iff_lt_or_eq]
  have hf_const : ∀ c, v c ≠ r₁ → v c ≠ r₂ → ∀ u₁ w₁ u₂ w₂, f u₁ w₁ c = f u₂ w₂ c := by
    intro c hc1 hc2 u₁ w₁ u₂ w₂
    have h1 : rk c ≠ a₁ := fun h => hc1 ((hrk_eq_a1 c).mp h)
    have h2 : rk c ≠ a₂ := fun h => hc2 ((hrk_eq_a2 c).mp h)
    apply Fin.ext
    rcases lt_trichotomy (rk c) a₁ with ha1 | ha1 | ha1
    · rw [hg1 u₁ w₁ _ ha1, hg1 u₂ w₂ _ ha1]
    · exact absurd ha1 h1
    · rcases lt_trichotomy (rk c) a₂ with ha2 | ha2 | ha2
      · rw [hg3 u₁ w₁ _ ha1 ha2, hg3 u₂ w₂ _ ha1 ha2]
      · exact absurd ha2 h2
      · rw [hg5 u₁ w₁ _ ha2, hg5 u₂ w₂ _ ha2]
  have hf_xi : ∀ c, v c = r₁ → ∀ u w₁ w₂, f u w₁ c = f u w₂ c := by
    intro c hc1 u w₁ w₂
    have h1 : rk c = a₁ := (hrk_eq_a1 c).mpr hc1
    apply Fin.ext; rw [hg2 u w₁ _ h1, hg2 u w₂ _ h1]
  have hf_zeta : ∀ c, v c = r₂ → ∀ u₁ u₂ w, f u₁ w c = f u₂ w c := by
    intro c hc2 u₁ u₂ w
    have h2 : rk c = a₂ := (hrk_eq_a2 c).mpr hc2
    apply Fin.ext; rw [hg4 u₁ w _ h2, hg4 u₂ w _ h2]
  refine ⟨f, hf_otp, hf_const, hf_xi, hf_zeta, ?_, ?_, ?_⟩
  · intro u₁ u₂ w hu
    refine ⟨hf_otp u₁ w, hf_otp u₂ w, ?_, ?_⟩
    · intro c hc1
      by_cases hc2 : v c = r₂
      · exact hf_zeta c hc2 u₁ u₂ w
      · exact hf_const c hc1 hc2 u₁ w u₂ w
    · intro c hc1
      have h1 : rk c = a₁ := (hrk_eq_a1 c).mpr hc1
      rw [Fin.lt_def] at hu ⊢
      change (g u₁ w (rk c)).val < (g u₂ w (rk c)).val
      rw [hg2 u₁ w _ h1, hg2 u₂ w _ h1]; omega
  · intro u w₁ w₂ hw
    refine ⟨hf_otp u w₁, hf_otp u w₂, ?_, ?_⟩
    · intro c hc2
      by_cases hc1 : v c = r₁
      · exact hf_xi c hc1 u w₁ w₂
      · exact hf_const c hc1 hc2 u w₁ u w₂
    · intro c hc2
      have h2 : rk c = a₂ := (hrk_eq_a2 c).mpr hc2
      rw [Fin.lt_def] at hw ⊢
      change (g u w₁ (rk c)).val < (g u w₂ (rk c)).val
      rw [hg4 u w₁ _ h2, hg4 u w₂ _ h2]; omega
  · intro u₁ u₂ u₁' u₂' w₁ w₂ w₁' w₂' hu12 hu21 hw12 hw21
    refine sameOrderType_appendK
      (fun s t => (hf_otp u₁ w₁ s t).symm.trans (hf_otp u₁' w₁' s t))
      (fun s t => (hf_otp u₂ w₂ s t).symm.trans (hf_otp u₂' w₂' s t))
      (fun s t => by
        change g u₁ w₁ (rk s) ≤ g u₂ w₂ (rk t) ↔ g u₁' w₁' (rk s) ≤ g u₂' w₂' (rk t)
        rw [hg_le_iff, hg_le_iff, hu12, hw12])
      (fun s t => by
        change g u₂ w₂ (rk s) ≤ g u₁ w₁ (rk t) ↔ g u₂' w₂' (rk s) ≤ g u₁' w₁' (rk t)
        rw [hg_le_iff, hg_le_iff, hu21, hw21])

/-- **Two-Slot (TS), Rows:** Every valid pattern has at most one active row value. -/
private theorem two_slot_rows {P : Params} {k k₀ M₀ ℓ n N_hom : ℕ}
    (hk0 : k₀ ≤ k) (hM0 : 3 ≤ M₀) (hKN : P.K + 2 * M₀ ≤ N_hom)
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (hNoCodG : ∀ (part : IdxPart P) (c₀ : P.Idx → Fin n) (ξ ζ : Fin M₀ → P.Idx → Fin n),
      (∀ u v : Fin M₀, P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ v)) ∈ P.SFamily G k₀) →
      ¬ Function.Injective (fun p : Fin M₀ × Fin M₀ =>
          P.thetaSet G (mergeTuple part c₀ (ξ p.1) (ζ p.2))))
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    {iv jv : Fin P.K → Fin N_hom}
    (hvalid : (s p).ValidRep P G k (wTuple H.grid p iv jv))
    {r₁ r₂ : Fin N_hom}
    (h1 : RowActive H p iv jv r₁) (h2 : RowActive H p iv jv r₂) :
    r₁ = r₂ := by
  by_cases hp : s p = .p0
  · exact (rowActive_eq_zero_of_p0 H p hp hvalid h1).trans
      (rowActive_eq_zero_of_p0 H p hp hvalid h2).symm
  · suffices hlt : ∀ a b : Fin N_hom, a < b → RowActive H p iv jv a → RowActive H p iv jv b → False by
      rcases lt_trichotomy r₁ r₂ with h | h | h
      · exact (hlt r₁ r₂ h h1 h2).elim
      · exact h
      · exact (hlt r₂ r₁ h h2 h1).elim
    intro a b hab ha hb
    obtain ⟨f, hotp, hconst, hxi, hzeta, hgap1, hgap2, hjoint⟩ :=
      exists_expand_two (by omega) hKN iv a b hab ha.1 hb.1
    let z0 : Fin M₀ := ⟨0, by omega⟩
    let part : IdxPart P := fun idx =>
      let c := P.idxEquiv.symm idx
      if iv c = a then 1 else if iv c = b then 2 else 0
    let wArg (u w : Fin M₀) : P.Idx → Fin n :=
      toThetaArg P (wTuple H.grid p (f u w) jv) hp
    let c₀ : P.Idx → Fin n := wArg z0 z0
    let ξ : Fin M₀ → P.Idx → Fin n := fun u => wArg u z0
    let ζ : Fin M₀ → P.Idx → Fin n := fun w => wArg z0 w
    have hmerge : ∀ u w, mergeTuple part c₀ (ξ u) (ζ w) = wArg u w := by
      intro u w
      funext idx
      have hfin : (⟨(P.idxEquiv.symm idx).val,
          lt_of_lt_of_le (by cases hs : s p <;> simp_all [HostSort3.arity])
            ((s p).arity_le_K P)⟩ : Fin P.K) = P.idxEquiv.symm idx := Fin.ext rfl
      by_cases hca : iv (P.idxEquiv.symm idx) = a
      · rw [mergeTuple_one (by simp [part, hca])]
        simp only [ξ, wArg, toThetaArg, wTuple, hfin]
        rw [hxi (P.idxEquiv.symm idx) hca u z0 w]
      · by_cases hcb : iv (P.idxEquiv.symm idx) = b
        · rw [mergeTuple_two (by simp [part, hcb, hab.ne'])]
          simp only [ζ, wArg, toThetaArg, wTuple, hfin]
          rw [hzeta (P.idxEquiv.symm idx) hcb z0 u w]
        · rw [mergeTuple_zero (by simp [part, hca, hcb])]
          simp only [c₀, wArg, toThetaArg, wTuple, hfin]
          rw [hconst (P.idxEquiv.symm idx) hca hcb z0 z0 u w]
    have hval_uw : ∀ u w, (s p).ValidRep P G k (wTuple H.grid p (f u w) jv) := fun u w =>
      (H.validRep_of_sameOrderType p (hotp u w) (sameOrderType_refl jv)).mp hvalid
    have hmem : ∀ u w, P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ w)) ∈ P.SFamily G k₀ := by
      intro u w
      rw [hmerge u w]
      exact Params.SFamily.mono P hk0 ((validRep_iff_thetaSet P G k hp _).mp (hval_uw u w))
    have hinj : Function.Injective (fun q : Fin M₀ × Fin M₀ =>
        P.thetaSet G (mergeTuple part c₀ (ξ q.1) (ζ q.2))) := by
      have hX_eq : ∀ u₁ w₁ u₂ w₂,
          P.thetaSet G (mergeTuple part c₀ (ξ u₁) (ζ w₁)) =
            P.thetaSet G (mergeTuple part c₀ (ξ u₂) (ζ w₂)) ↔
          (s p).EqRep P G k (wTuple H.grid p (f u₁ w₁) jv) (wTuple H.grid p (f u₂ w₂) jv) := by
        intro u₁ w₁ u₂ w₂
        rw [hmerge, hmerge, eqRep_iff_thetaSet P G k hp]
        simp [hval_uw, wArg]
      exact injective_of_order_invariant_and_axes hM0
        (fun u w => P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ w)))
        (fun u₁ u₂ u₁' u₂' w₁ w₂ w₁' w₂' hu12 hu21 hw12 hw21 => by
          rw [hX_eq, hX_eq]
          exact H.hom_eq p _ _ _ _ jv jv jv jv
            (hjoint u₁ u₂ u₁' u₂' w₁ w₂ w₁' w₂' hu12 hu21 hw12 hw21)
            (sameOrderType_appendK_diag (sameOrderType_refl jv)))
        (fun u₁ u₂ w hu heq =>
          not_eqRep_of_rowActive_gap H p ha (hgap1 u₁ u₂ w hu) ((hX_eq _ _ _ _).mp heq))
        (fun u w₁ w₂ hw heq =>
          not_eqRep_of_rowActive_gap H p hb (hgap2 u w₁ w₂ hw) ((hX_eq _ _ _ _).mp heq))
    exact hNoCodG part c₀ ξ ζ hmem hinj

/-- **Two-Slot (TS), Columns:** Every valid pattern has at most one active column value. -/
private theorem two_slot_cols {P : Params} {k k₀ M₀ ℓ n N_hom : ℕ}
    (hk0 : k₀ ≤ k) (hM0 : 3 ≤ M₀) (hKN : P.K + 2 * M₀ ≤ N_hom)
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (hNoCodG : ∀ (part : IdxPart P) (c₀ : P.Idx → Fin n) (ξ ζ : Fin M₀ → P.Idx → Fin n),
      (∀ u v : Fin M₀, P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ v)) ∈ P.SFamily G k₀) →
      ¬ Function.Injective (fun p : Fin M₀ × Fin M₀ =>
          P.thetaSet G (mergeTuple part c₀ (ξ p.1) (ζ p.2))))
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    {iv jv : Fin P.K → Fin N_hom}
    (hvalid : (s p).ValidRep P G k (wTuple H.grid p iv jv))
    {q₁ q₂ : Fin N_hom}
    (h1 : ColActive H p iv jv q₁) (h2 : ColActive H p iv jv q₂) :
    q₁ = q₂ := by
  by_cases hp : s p = .p0
  · exact (colActive_eq_zero_of_p0 H p hp hvalid h1).trans
      (colActive_eq_zero_of_p0 H p hp hvalid h2).symm
  · suffices hlt : ∀ a b : Fin N_hom, a < b → ColActive H p iv jv a → ColActive H p iv jv b → False by
      rcases lt_trichotomy q₁ q₂ with h | h | h
      · exact (hlt q₁ q₂ h h1 h2).elim
      · exact h
      · exact (hlt q₂ q₁ h h2 h1).elim
    intro a b hab ha hb
    obtain ⟨f, hotp, hconst, hxi, hzeta, hgap1, hgap2, hjoint⟩ :=
      exists_expand_two (by omega) hKN jv a b hab ha.1 hb.1
    let z0 : Fin M₀ := ⟨0, by omega⟩
    let part : IdxPart P := fun idx =>
      let c := P.idxEquiv.symm idx
      if jv c = a then 1 else if jv c = b then 2 else 0
    let wArg (u w : Fin M₀) : P.Idx → Fin n :=
      toThetaArg P (wTuple H.grid p iv (f u w)) hp
    let c₀ : P.Idx → Fin n := wArg z0 z0
    let ξ : Fin M₀ → P.Idx → Fin n := fun u => wArg u z0
    let ζ : Fin M₀ → P.Idx → Fin n := fun w => wArg z0 w
    have hmerge : ∀ u w, mergeTuple part c₀ (ξ u) (ζ w) = wArg u w := by
      intro u w
      funext idx
      have hfin : (⟨(P.idxEquiv.symm idx).val,
          lt_of_lt_of_le (by cases hs : s p <;> simp_all [HostSort3.arity])
            ((s p).arity_le_K P)⟩ : Fin P.K) = P.idxEquiv.symm idx := Fin.ext rfl
      by_cases hca : jv (P.idxEquiv.symm idx) = a
      · rw [mergeTuple_one (by simp [part, hca])]
        simp only [ξ, wArg, toThetaArg, wTuple, hfin]
        rw [hxi (P.idxEquiv.symm idx) hca u z0 w]
      · by_cases hcb : jv (P.idxEquiv.symm idx) = b
        · rw [mergeTuple_two (by simp [part, hcb, hab.ne'])]
          simp only [ζ, wArg, toThetaArg, wTuple, hfin]
          rw [hzeta (P.idxEquiv.symm idx) hcb z0 u w]
        · rw [mergeTuple_zero (by simp [part, hca, hcb])]
          simp only [c₀, wArg, toThetaArg, wTuple, hfin]
          rw [hconst (P.idxEquiv.symm idx) hca hcb z0 z0 u w]
    have hval_uw : ∀ u w, (s p).ValidRep P G k (wTuple H.grid p iv (f u w)) := fun u w =>
      (H.validRep_of_sameOrderType p (sameOrderType_refl iv) (hotp u w)).mp hvalid
    have hmem : ∀ u w, P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ w)) ∈ P.SFamily G k₀ := by
      intro u w
      rw [hmerge u w]
      exact Params.SFamily.mono P hk0 ((validRep_iff_thetaSet P G k hp _).mp (hval_uw u w))
    have hinj : Function.Injective (fun q : Fin M₀ × Fin M₀ =>
        P.thetaSet G (mergeTuple part c₀ (ξ q.1) (ζ q.2))) := by
      have hX_eq : ∀ u₁ w₁ u₂ w₂,
          P.thetaSet G (mergeTuple part c₀ (ξ u₁) (ζ w₁)) =
            P.thetaSet G (mergeTuple part c₀ (ξ u₂) (ζ w₂)) ↔
          (s p).EqRep P G k (wTuple H.grid p iv (f u₁ w₁)) (wTuple H.grid p iv (f u₂ w₂)) := by
        intro u₁ w₁ u₂ w₂
        rw [hmerge, hmerge, eqRep_iff_thetaSet P G k hp]
        simp [hval_uw, wArg]
      exact injective_of_order_invariant_and_axes hM0
        (fun u w => P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ w)))
        (fun u₁ u₂ u₁' u₂' w₁ w₂ w₁' w₂' hu12 hu21 hw12 hw21 => by
          rw [hX_eq, hX_eq]
          exact H.hom_eq p iv iv iv iv _ _ _ _
            (sameOrderType_appendK_diag (sameOrderType_refl iv))
            (hjoint u₁ u₂ u₁' u₂' w₁ w₂ w₁' w₂' hu12 hu21 hw12 hw21))
        (fun u₁ u₂ w hu heq =>
          not_eqRep_of_colActive_gap H p ha (hgap1 u₁ u₂ w hu) ((hX_eq _ _ _ _).mp heq))
        (fun u w₁ w₂ hw heq =>
          not_eqRep_of_colActive_gap H p hb (hgap2 u w₁ w₂ hw) ((hX_eq _ _ _ _).mp heq))
    exact hNoCodG part c₀ ξ ζ hmem hinj

/-- **Two-Slot (TS), Cross-Axis:** If both row `r` and column `q` are active in a valid pattern,
some coordinate `c : Fin K` carries both `iv c = r` and `jv c = q`. -/
private theorem two_slot_cross {P : Params} {k k₀ M₀ ℓ n N_hom : ℕ}
    (hk0 : k₀ ≤ k) (hM0 : 3 ≤ M₀) (h2K : 2 * P.K ≤ N_hom) (hKN : P.K + M₀ ≤ N_hom)
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (hNoCodG : ∀ (part : IdxPart P) (c₀ : P.Idx → Fin n) (ξ ζ : Fin M₀ → P.Idx → Fin n),
      (∀ u v : Fin M₀, P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ v)) ∈ P.SFamily G k₀) →
      ¬ Function.Injective (fun p : Fin M₀ × Fin M₀ =>
          P.thetaSet G (mergeTuple part c₀ (ξ p.1) (ζ p.2))))
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    {iv jv : Fin P.K → Fin N_hom}
    (hvalid : (s p).ValidRep P G k (wTuple H.grid p iv jv))
    {r q : Fin N_hom}
    (hr : RowActive H p iv jv r) (hq : ColActive H p iv jv q) :
    ∃ c : Fin P.K, iv c = r ∧ jv c = q := by
  by_cases hp : s p = .p0
  · exact ⟨⟨0, by have := P.two_le_K; omega⟩,
      (rowActive_eq_zero_of_p0 H p hp hvalid hr).symm,
      (colActive_eq_zero_of_p0 H p hp hvalid hq).symm⟩
  · by_contra hdisj
    push Not at hdisj
    obtain ⟨fI, hotpI, hconstI, hgapI, hjointI⟩ :=
      exists_expand_one (by omega) hKN iv r hr.1
    obtain ⟨fJ, hotpJ, hconstJ, hgapJ, hjointJ⟩ :=
      exists_expand_one (by omega) hKN jv q hq.1
    let z0 : Fin M₀ := ⟨0, by omega⟩
    let part : IdxPart P := fun idx =>
      let c := P.idxEquiv.symm idx
      if iv c = r then 1 else if jv c = q then 2 else 0
    let wArg (u w : Fin M₀) : P.Idx → Fin n :=
      toThetaArg P (wTuple H.grid p (fI u) (fJ w)) hp
    let c₀ : P.Idx → Fin n := wArg z0 z0
    let ξ : Fin M₀ → P.Idx → Fin n := fun u => wArg u z0
    let ζ : Fin M₀ → P.Idx → Fin n := fun w => wArg z0 w
    have hmerge : ∀ u w, mergeTuple part c₀ (ξ u) (ζ w) = wArg u w := by
      intro u w
      funext idx
      have hfin : (⟨(P.idxEquiv.symm idx).val,
          lt_of_lt_of_le (by cases hs : s p <;> simp_all [HostSort3.arity])
            ((s p).arity_le_K P)⟩ : Fin P.K) = P.idxEquiv.symm idx := Fin.ext rfl
      by_cases hcr : iv (P.idxEquiv.symm idx) = r
      · rw [mergeTuple_one (by simp [part, hcr])]
        simp only [ξ, wArg, toThetaArg, wTuple, hfin]
        rw [hconstJ _ (hdisj _ hcr) z0 w]
      · by_cases hcq : jv (P.idxEquiv.symm idx) = q
        · rw [mergeTuple_two (by simp [part, hcr, hcq])]
          simp only [ζ, wArg, toThetaArg, wTuple, hfin]
          rw [hconstI _ hcr z0 u]
        · rw [mergeTuple_zero (by simp [part, hcr, hcq])]
          simp only [c₀, wArg, toThetaArg, wTuple, hfin]
          rw [hconstI _ hcr z0 u, hconstJ _ hcq z0 w]
    have hval_uw : ∀ u w, (s p).ValidRep P G k (wTuple H.grid p (fI u) (fJ w)) := fun u w =>
      (H.validRep_of_sameOrderType p (hotpI u) (hotpJ w)).mp hvalid
    have hmem : ∀ u w, P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ w)) ∈ P.SFamily G k₀ := by
      intro u w
      rw [hmerge u w]
      exact Params.SFamily.mono P hk0 ((validRep_iff_thetaSet P G k hp _).mp (hval_uw u w))
    have hinj : Function.Injective (fun t : Fin M₀ × Fin M₀ =>
        P.thetaSet G (mergeTuple part c₀ (ξ t.1) (ζ t.2))) := by
      have hX_eq : ∀ u₁ w₁ u₂ w₂,
          P.thetaSet G (mergeTuple part c₀ (ξ u₁) (ζ w₁)) =
            P.thetaSet G (mergeTuple part c₀ (ξ u₂) (ζ w₂)) ↔
          (s p).EqRep P G k (wTuple H.grid p (fI u₁) (fJ w₁)) (wTuple H.grid p (fI u₂) (fJ w₂)) := by
        intro u₁ w₁ u₂ w₂
        rw [hmerge, hmerge, eqRep_iff_thetaSet P G k hp]
        simp [hval_uw, wArg]
      exact injective_of_order_invariant_and_axes hM0
        (fun u w => P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ w)))
        (fun u₁ u₂ u₁' u₂' w₁ w₂ w₁' w₂' hu12 hu21 hw12 hw21 => by
          rw [hX_eq, hX_eq]
          exact H.hom_eq p _ _ _ _ _ _ _ _
            (hjointI u₁ u₂ u₁' u₂' hu12 hu21)
            (hjointJ w₁ w₂ w₁' w₂' hw12 hw21))
        (fun u₁ u₂ w hu heq => by
          have hr' : RowActive H p iv (fJ w) r :=
            (rowActive_of_sameOrderType H h2K p (sameOrderType_refl iv) (hotpJ w)
              (fun _ => Iff.rfl)).mp hr
          exact not_eqRep_of_rowActive_gap H p hr' (hgapI u₁ u₂ hu) ((hX_eq _ _ _ _).mp heq))
        (fun u w₁ w₂ hw heq => by
          have hq' : ColActive H p (fI u) jv q :=
            (colActive_of_sameOrderType H h2K p (hotpI u) (sameOrderType_refl jv)
              (fun _ => Iff.rfl)).mp hq
          exact not_eqRep_of_colActive_gap H p hq' (hgapJ w₁ w₂ hw) ((hX_eq _ _ _ _).mp heq))
    exact hNoCodG part c₀ ξ ζ hmem hinj

/-- A slid axis tuple `v` with optional distinguished middle value `opt` in `[K, N - K)`, where
every other entry lies in `[0, K) ∪ [N - K, N)`. -/
private def SlidAxis (K N : ℕ) (v : Fin K → Fin N) (opt : Option (Fin N)) : Prop :=
  (∀ α, opt = some α → K ≤ α.val ∧ α.val < N - K) ∧
  ∀ c, (∀ α, opt = some α → v c ≠ α) → (v c).val < K ∨ N - K ≤ (v c).val

/-- Unique optional active row of `(iv, jv)` at level `p`, lying in `[K, N_hom - K)`. -/
private def OptRowActive {P : Params} {k ℓ n N_hom : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {G : PRGraph (Fin n)} (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    (iv jv : Fin P.K → Fin N_hom) (opt : Option (Fin N_hom)) : Prop :=
  (∀ α, opt = some α → P.K ≤ α.val ∧ α.val < N_hom - P.K ∧ RowActive H p iv jv α) ∧
  ∀ r, RowActive H p iv jv r → opt = some r

/-- Unique optional active column of `(iv, jv)` at level `p`, lying in `[K, N_hom - K)`. -/
private def OptColActive {P : Params} {k ℓ n N_hom : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {G : PRGraph (Fin n)} (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    (iv jv : Fin P.K → Fin N_hom) (opt : Option (Fin N_hom)) : Prop :=
  (∀ β, opt = some β → P.K ≤ β.val ∧ β.val < N_hom - P.K ∧ ColActive H p iv jv β) ∧
  ∀ q, ColActive H p iv jv q → opt = some q

/-- Helper for `(IC)`: independently vary optional middle values `opt₁ ≠ opt₂` of two slid
tuples `v₁, v₂` over disjoint `R`-blocks inside `[K, N - K)`. -/
private theorem exists_vary_axis {K N R : ℕ} (hR : 2 * K + 2 * R ≤ N)
    (v₁ v₂ : Fin K → Fin N) (opt₁ opt₂ : Option (Fin N))
    (h1 : SlidAxis K N v₁ opt₁) (h2 : SlidAxis K N v₂ opt₂)
    (hdisj : ∀ α₁ α₂, opt₁ = some α₁ → opt₂ = some α₂ → α₁ ≠ α₂) :
    ∃ (f₁ f₂ : Fin R → Fin K → Fin N),
      (∀ u v : Fin R, SameOrderType (appendK v₁ v₂) (appendK (f₁ u) (f₂ v))) ∧
      (∀ α₁, opt₁ = some α₁ → ∀ u₁ u₂ : Fin R, u₁ < u₂ →
        SameOrderTypeWithGap v₁ (f₁ u₁) (f₁ u₂) α₁) ∧
      (∀ α₂, opt₂ = some α₂ → ∀ w₁ w₂ : Fin R, w₁ < w₂ →
        SameOrderTypeWithGap v₂ (f₂ w₁) (f₂ w₂) α₂) := by
  have hmid_cmp : ∀ (x y : Fin N),
      (x.val < K ∨ N - K ≤ x.val) → K ≤ y.val → y.val < N - K →
      (x ≤ y ↔ x.val < K) ∧ (y ≤ x ↔ N - K ≤ x.val) := by
    intro x y hx hy1 hy2
    rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
    rcases hx with hx | hx <;> constructor <;> omega
  have hrep_otp : ∀ (v : Fin K → Fin N) (α β : Fin N),
      K ≤ α.val → α.val < N - K → K ≤ β.val → β.val < N - K →
      (∀ c, v c ≠ α → (v c).val < K ∨ N - K ≤ (v c).val) →
      SameOrderType v (replaceVal v α β) := by
    intro v α β hα1 hα2 hβ1 hβ2 hout s t
    by_cases hs : v s = α <;> by_cases ht : v t = α
    · simp [replaceVal, hs, ht]
    · simp only [replaceVal, hs, ht, ↓reduceIte]
      rw [(hmid_cmp (v t) α (hout t ht) hα1 hα2).2, (hmid_cmp (v t) β (hout t ht) hβ1 hβ2).2]
    · simp only [replaceVal, hs, ht, ↓reduceIte]
      rw [(hmid_cmp (v s) α (hout s hs) hα1 hα2).1, (hmid_cmp (v s) β (hout s hs) hβ1 hβ2).1]
    · simp [replaceVal, hs, ht]
  have hrep_gap : ∀ (v : Fin K → Fin N) (α β₁ β₂ : Fin N),
      K ≤ α.val → α.val < N - K → K ≤ β₁.val → β₁.val < N - K →
      K ≤ β₂.val → β₂.val < N - K → β₁ < β₂ →
      (∀ c, v c ≠ α → (v c).val < K ∨ N - K ≤ (v c).val) →
      SameOrderTypeWithGap v (replaceVal v α β₁) (replaceVal v α β₂) α := by
    intro v α β₁ β₂ hα1 hα2 h1a h1b h2a h2b hlt hout
    refine ⟨hrep_otp v α β₁ hα1 hα2 h1a h1b hout, hrep_otp v α β₂ hα1 hα2 h2a h2b hout,
      fun c hc => by simp [replaceVal, hc], fun c hc => by simp [replaceVal, hc, hlt]⟩
  cases opt₁ with
  | none =>
    have hout1 : ∀ c, (v₁ c).val < K ∨ N - K ≤ (v₁ c).val :=
      fun c => h1.2 c (fun _ h => by cases h)
    cases opt₂ with
    | none =>
      exact ⟨fun _ => v₁, fun _ => v₂, fun _ _ => sameOrderType_refl _,
        (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | some α₂ =>
      obtain ⟨hα2a, hα2b⟩ := h2.1 α₂ rfl
      have hout2 : ∀ c, v₂ c ≠ α₂ → (v₂ c).val < K ∨ N - K ≤ (v₂ c).val :=
        fun c hc => h2.2 c (fun α h => by injection h with h; exact h ▸ hc)
      let f₂ : Fin R → Fin K → Fin N := fun w =>
        replaceVal v₂ α₂ ⟨K + w.val, by have := w.isLt; omega⟩
      refine ⟨fun _ => v₁, f₂, fun u w => ?_, (fun _ h => by cases h), fun α h w₁ w₂ hw => ?_⟩
      · refine sameOrderType_appendK (sameOrderType_refl v₁)
          (hrep_otp v₂ α₂ _ hα2a hα2b (by dsimp; omega) (by dsimp; have := w.isLt; omega) hout2)
          (fun s t => by
            by_cases ht : v₂ t = α₂
            · simp only [f₂, replaceVal, ht, ↓reduceIte]
              rw [(hmid_cmp (v₁ s) α₂ (hout1 s) hα2a hα2b).1,
                  (hmid_cmp (v₁ s) _ (hout1 s) (by dsimp; omega) (by dsimp; have := w.isLt; omega)).1]
            · simp [f₂, replaceVal, ht])
          (fun s t => by
            by_cases hs : v₂ s = α₂
            · simp only [f₂, replaceVal, hs, ↓reduceIte]
              rw [(hmid_cmp (v₁ t) α₂ (hout1 t) hα2a hα2b).2,
                  (hmid_cmp (v₁ t) _ (hout1 t) (by dsimp; omega) (by dsimp; have := w.isLt; omega)).2]
            · simp [f₂, replaceVal, hs])
      · injection h with h; subst h
        exact hrep_gap v₂ α₂ _ _ hα2a hα2b (by dsimp; omega) (by dsimp; have := w₁.isLt; omega)
          (by dsimp; omega) (by dsimp; have := w₂.isLt; omega)
          (by rw [Fin.lt_def] at hw ⊢; dsimp; omega) hout2
  | some α₁ =>
    obtain ⟨hα1a, hα1b⟩ := h1.1 α₁ rfl
    have hout1 : ∀ c, v₁ c ≠ α₁ → (v₁ c).val < K ∨ N - K ≤ (v₁ c).val :=
      fun c hc => h1.2 c (fun α h => by injection h with h; exact h ▸ hc)
    cases opt₂ with
    | none =>
      have hout2 : ∀ c, (v₂ c).val < K ∨ N - K ≤ (v₂ c).val :=
        fun c => h2.2 c (fun _ h => by cases h)
      let f₁ : Fin R → Fin K → Fin N := fun u =>
        replaceVal v₁ α₁ ⟨K + u.val, by have := u.isLt; omega⟩
      refine ⟨f₁, fun _ => v₂, fun u w => ?_, fun α h u₁ u₂ hu => ?_, (fun _ h => by cases h)⟩
      · refine sameOrderType_appendK
          (hrep_otp v₁ α₁ _ hα1a hα1b (by dsimp; omega) (by dsimp; have := u.isLt; omega) hout1)
          (sameOrderType_refl v₂)
          (fun s t => by
            by_cases hs : v₁ s = α₁
            · simp only [f₁, replaceVal, hs, ↓reduceIte]
              rw [(hmid_cmp (v₂ t) α₁ (hout2 t) hα1a hα1b).2,
                  (hmid_cmp (v₂ t) _ (hout2 t) (by dsimp; omega) (by dsimp; have := u.isLt; omega)).2]
            · simp [f₁, replaceVal, hs])
          (fun s t => by
            by_cases ht : v₁ t = α₁
            · simp only [f₁, replaceVal, ht, ↓reduceIte]
              rw [(hmid_cmp (v₂ s) α₁ (hout2 s) hα1a hα1b).1,
                  (hmid_cmp (v₂ s) _ (hout2 s) (by dsimp; omega) (by dsimp; have := u.isLt; omega)).1]
            · simp [f₁, replaceVal, ht])
      · injection h with h; subst h
        exact hrep_gap v₁ α₁ _ _ hα1a hα1b (by dsimp; omega) (by dsimp; have := u₁.isLt; omega)
          (by dsimp; omega) (by dsimp; have := u₂.isLt; omega)
          (by rw [Fin.lt_def] at hu ⊢; dsimp; omega) hout1
    | some α₂ =>
      obtain ⟨hα2a, hα2b⟩ := h2.1 α₂ rfl
      have hout2 : ∀ c, v₂ c ≠ α₂ → (v₂ c).val < K ∨ N - K ≤ (v₂ c).val :=
        fun c hc => h2.2 c (fun α h => by injection h with h; exact h ▸ hc)
      have hne : α₁ ≠ α₂ := hdisj α₁ α₂ rfl rfl
      by_cases hlt : α₁ < α₂
      · let f₁ : Fin R → Fin K → Fin N := fun u =>
          replaceVal v₁ α₁ ⟨K + u.val, by have := u.isLt; omega⟩
        let f₂ : Fin R → Fin K → Fin N := fun w =>
          replaceVal v₂ α₂ ⟨K + R + w.val, by have := w.isLt; omega⟩
        refine ⟨f₁, f₂, fun u w => ?_, fun α h u₁ u₂ hu => ?_, fun α h w₁ w₂ hw => ?_⟩
        · refine sameOrderType_appendK
            (hrep_otp v₁ α₁ _ hα1a hα1b (by dsimp; omega) (by dsimp; have := u.isLt; omega) hout1)
            (hrep_otp v₂ α₂ _ hα2a hα2b (by dsimp; omega) (by dsimp; have := w.isLt; omega) hout2)
            (fun s t => by
              by_cases hs : v₁ s = α₁ <;> by_cases ht : v₂ t = α₂ <;>
              simp only [f₁, f₂, replaceVal, hs, ht, ↓reduceIte]
              · have hu' := u.isLt; have hw' := w.isLt
                have hle_lhs : α₁ ≤ α₂ := le_of_lt hlt
                have hle_rhs : (⟨K + u.val, by omega⟩ : Fin N) ≤ ⟨K + R + w.val, by omega⟩ :=
                  Fin.le_iff_val_le_val.mpr (by dsimp; omega)
                exact ⟨fun _ => hle_rhs, fun _ => hle_lhs⟩
              · rw [(hmid_cmp (v₂ t) α₁ (hout2 t ht) hα1a hα1b).2,
                    (hmid_cmp (v₂ t) _ (hout2 t ht) (by dsimp; omega) (by dsimp; have := u.isLt; omega)).2]
              · rw [(hmid_cmp (v₁ s) α₂ (hout1 s hs) hα2a hα2b).1,
                    (hmid_cmp (v₁ s) _ (hout1 s hs) (by dsimp; omega) (by dsimp; have := w.isLt; omega)).1])
            (fun s t => by
              by_cases hs : v₂ s = α₂ <;> by_cases ht : v₁ t = α₁ <;>
              simp only [f₁, f₂, replaceVal, hs, ht, ↓reduceIte]
              · have hu' := u.isLt; have hw' := w.isLt
                have hnle_lhs : ¬ α₂ ≤ α₁ := not_le_of_gt hlt
                have hnle_rhs : ¬ (⟨K + R + w.val, by omega⟩ : Fin N) ≤ ⟨K + u.val, by omega⟩ := by
                  rw [Fin.le_iff_val_le_val]; dsimp; omega
                exact ⟨fun h => absurd h hnle_lhs, fun h => absurd h hnle_rhs⟩
              · rw [(hmid_cmp (v₁ t) α₂ (hout1 t ht) hα2a hα2b).2,
                    (hmid_cmp (v₁ t) _ (hout1 t ht) (by dsimp; omega) (by dsimp; have := w.isLt; omega)).2]
              · rw [(hmid_cmp (v₂ s) α₁ (hout2 s hs) hα1a hα1b).1,
                    (hmid_cmp (v₂ s) _ (hout2 s hs) (by dsimp; omega) (by dsimp; have := u.isLt; omega)).1])
        · injection h with h; subst h
          exact hrep_gap v₁ α₁ _ _ hα1a hα1b (by dsimp; omega) (by dsimp; have := u₁.isLt; omega)
            (by dsimp; omega) (by dsimp; have := u₂.isLt; omega)
            (by rw [Fin.lt_def] at hu ⊢; dsimp; omega) hout1
        · injection h with h; subst h
          exact hrep_gap v₂ α₂ _ _ hα2a hα2b (by dsimp; omega) (by dsimp; have := w₁.isLt; omega)
            (by dsimp; omega) (by dsimp; have := w₂.isLt; omega)
            (by rw [Fin.lt_def] at hw ⊢; dsimp; omega) hout2
      · have hgt : α₂ < α₁ := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        let f₁ : Fin R → Fin K → Fin N := fun u =>
          replaceVal v₁ α₁ ⟨K + R + u.val, by have := u.isLt; omega⟩
        let f₂ : Fin R → Fin K → Fin N := fun w =>
          replaceVal v₂ α₂ ⟨K + w.val, by have := w.isLt; omega⟩
        refine ⟨f₁, f₂, fun u w => ?_, fun α h u₁ u₂ hu => ?_, fun α h w₁ w₂ hw => ?_⟩
        · refine sameOrderType_appendK
            (hrep_otp v₁ α₁ _ hα1a hα1b (by dsimp; omega) (by dsimp; have := u.isLt; omega) hout1)
            (hrep_otp v₂ α₂ _ hα2a hα2b (by dsimp; omega) (by dsimp; have := w.isLt; omega) hout2)
            (fun s t => by
              by_cases hs : v₁ s = α₁ <;> by_cases ht : v₂ t = α₂ <;>
              simp only [f₁, f₂, replaceVal, hs, ht, ↓reduceIte]
              · have hu' := u.isLt; have hw' := w.isLt
                have hnle_lhs : ¬ α₁ ≤ α₂ := not_le_of_gt hgt
                have hnle_rhs : ¬ (⟨K + R + u.val, by omega⟩ : Fin N) ≤ ⟨K + w.val, by omega⟩ := by
                  rw [Fin.le_iff_val_le_val]; dsimp; omega
                exact ⟨fun h => absurd h hnle_lhs, fun h => absurd h hnle_rhs⟩
              · rw [(hmid_cmp (v₂ t) α₁ (hout2 t ht) hα1a hα1b).2,
                    (hmid_cmp (v₂ t) _ (hout2 t ht) (by dsimp; omega) (by dsimp; have := u.isLt; omega)).2]
              · rw [(hmid_cmp (v₁ s) α₂ (hout1 s hs) hα2a hα2b).1,
                    (hmid_cmp (v₁ s) _ (hout1 s hs) (by dsimp; omega) (by dsimp; have := w.isLt; omega)).1])
            (fun s t => by
              by_cases hs : v₂ s = α₂ <;> by_cases ht : v₁ t = α₁ <;>
              simp only [f₁, f₂, replaceVal, hs, ht, ↓reduceIte]
              · have hu' := u.isLt; have hw' := w.isLt
                have hle_lhs : α₂ ≤ α₁ := le_of_lt hgt
                have hle_rhs : (⟨K + w.val, by omega⟩ : Fin N) ≤ ⟨K + R + u.val, by omega⟩ :=
                  Fin.le_iff_val_le_val.mpr (by dsimp; omega)
                exact ⟨fun _ => hle_rhs, fun _ => hle_lhs⟩
              · rw [(hmid_cmp (v₁ t) α₂ (hout1 t ht) hα2a hα2b).2,
                    (hmid_cmp (v₁ t) _ (hout1 t ht) (by dsimp; omega) (by dsimp; have := w.isLt; omega)).2]
              · rw [(hmid_cmp (v₂ s) α₁ (hout2 s hs) hα1a hα1b).1,
                    (hmid_cmp (v₂ s) _ (hout2 s hs) (by dsimp; omega) (by dsimp; have := u.isLt; omega)).1])
        · injection h with h; subst h
          exact hrep_gap v₁ α₁ _ _ hα1a hα1b (by dsimp; omega) (by dsimp; have := u₁.isLt; omega)
            (by dsimp; omega) (by dsimp; have := u₂.isLt; omega)
            (by rw [Fin.lt_def] at hu ⊢; dsimp; omega) hout1
        · injection h with h; subst h
          exact hrep_gap v₂ α₂ _ _ hα2a hα2b (by dsimp; omega) (by dsimp; have := w₁.isLt; omega)
            (by dsimp; omega) (by dsimp; have := w₂.isLt; omega)
            (by rw [Fin.lt_def] at hw ⊢; dsimp; omega) hout2

/-- Slide a single tuple `(iv, jv)` so all inactive entries lie outside `[K, N_hom - K)`, while
preserving any unique active row `optR` and unique active column `optC` in `[K, N_hom - K)`. -/
private theorem slide_opt_pair {P : Params} {k ℓ n N_hom : ℕ}
    (hKN : 2 * P.K ≤ N_hom) {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)}
    (H : HomGrid P k ℓ s G N_hom) (p : Fin (ℓ + 1))
    (iv jv : Fin P.K → Fin N_hom)
    (hvalid : (s p).ValidRep P G k (wTuple H.grid p iv jv))
    (optR optC : Option (Fin N_hom))
    (hR : OptRowActive H p iv jv optR)
    (hC : OptColActive H p iv jv optC) :
    ∃ iv' jv' : Fin P.K → Fin N_hom,
      (s p).EqRep P G k (wTuple H.grid p iv jv) (wTuple H.grid p iv' jv') ∧
      OptRowActive H p iv' jv' optR ∧ SlidAxis P.K N_hom iv' optR ∧
      OptColActive H p iv' jv' optC ∧ SlidAxis P.K N_hom jv' optC := by
  have hrow_ex : ∃ iv' : Fin P.K → Fin N_hom, SameOrderType iv iv' ∧
      (∀ c, RowActive H p iv jv (iv c) → iv' c = iv c) ∧
      (∀ α, optR = some α → ∀ c, iv c = α ↔ iv' c = α) ∧
      SlidAxis P.K N_hom iv' optR := by
    cases optR with
    | none =>
      obtain ⟨iv', hotp, hlow⟩ := exists_pack_low (by omega) iv
      refine ⟨iv', hotp, (fun c hc => by cases hR.2 _ hc), (fun _ h => by cases h),
        ⟨(fun _ h => by cases h), fun c _ => Or.inl (hlow c)⟩⟩
    | some α =>
      obtain ⟨hα1, hα2, _⟩ := hR.1 α rfl
      obtain ⟨iv', hotp, hfixα, hout⟩ := exists_pack_around hKN iv α hα1 hα2
      have hiff : ∀ c, iv c = α ↔ iv' c = α := fun c =>
        ⟨hfixα c, fun hc' => by
          by_contra hne
          rcases hout c hne with hlt | hge <;> (rw [hc'] at *; omega)⟩
      refine ⟨iv', hotp, fun c hc => ?_, fun α' h => by injection h with h; exact h ▸ hiff, ?_⟩
      · have heq := hR.2 _ hc; injection heq with heq; exact (hfixα c heq.symm).trans heq
      · refine ⟨fun α' h => by injection h with h; exact h ▸ ⟨hα1, hα2⟩,
          fun c hc => hout c (fun h => hc α rfl (hfixα c h))⟩
  obtain ⟨iv', hotpI, hfixI, hiffR, hslidR⟩ := hrow_ex
  have heq1 : (s p).EqRep P G k (wTuple H.grid p iv jv) (wTuple H.grid p iv' jv) :=
    slide_rows H p iv iv' jv hvalid hotpI hfixI
  have hvalid1 : (s p).ValidRep P G k (wTuple H.grid p iv' jv) := heq1.2.1
  have hcol_ex : ∃ jv' : Fin P.K → Fin N_hom, SameOrderType jv jv' ∧
      (∀ c, ColActive H p iv' jv (jv c) → jv' c = jv c) ∧
      (∀ β, optC = some β → ∀ c, jv c = β ↔ jv' c = β) ∧
      SlidAxis P.K N_hom jv' optC := by
    cases optC with
    | none =>
      obtain ⟨jv', hotp, hlow⟩ := exists_pack_low (by omega) jv
      refine ⟨jv', hotp, fun c hc => ?_, (fun _ h => by cases h),
        ⟨(fun _ h => by cases h), fun c _ => Or.inl (hlow c)⟩⟩
      have hc' := (colActive_of_sameOrderType H hKN p hotpI (sameOrderType_refl jv)
        (fun _ => Iff.rfl)).mpr hc
      cases hC.2 _ hc'
    | some β =>
      obtain ⟨hβ1, hβ2, _⟩ := hC.1 β rfl
      obtain ⟨jv', hotp, hfixβ, hout⟩ := exists_pack_around hKN jv β hβ1 hβ2
      have hiff : ∀ c, jv c = β ↔ jv' c = β := fun c =>
        ⟨hfixβ c, fun hc' => by
          by_contra hne
          rcases hout c hne with hlt | hge <;> (rw [hc'] at *; omega)⟩
      refine ⟨jv', hotp, fun c hc => ?_, fun β' h => by injection h with h; exact h ▸ hiff, ?_⟩
      · have hc' := (colActive_of_sameOrderType H hKN p hotpI (sameOrderType_refl jv)
          (fun _ => Iff.rfl)).mpr hc
        have heq := hC.2 _ hc'; injection heq with heq; exact (hfixβ c heq.symm).trans heq
      · refine ⟨fun β' h => by injection h with h; exact h ▸ ⟨hβ1, hβ2⟩,
          fun c hc => hout c (fun h => hc β rfl (hfixβ c h))⟩
  obtain ⟨jv', hotpJ, hfixJ, hiffC, hslidC⟩ := hcol_ex
  have heq2 : (s p).EqRep P G k (wTuple H.grid p iv' jv) (wTuple H.grid p iv' jv') :=
    slide_cols H p iv' jv jv' hvalid1 hotpJ hfixJ
  refine ⟨iv', jv', eqRep_trans heq1 heq2, ?_, hslidR, ?_, hslidC⟩
  · refine ⟨fun α h => ?_, fun r hr => ?_⟩
    · obtain ⟨h1, h2, hact⟩ := hR.1 α h
      exact ⟨h1, h2, (rowActive_of_sameOrderType H hKN p hotpI hotpJ (hiffR α h)).mp hact⟩
    · rcases hr.1 with ⟨c, rfl⟩
      have hact0 : RowActive H p iv jv (iv c) :=
        (rowActive_of_sameOrderType H hKN p hotpI hotpJ
          (fun d => sameOrderType_eq_iff hotpI d c)).mpr hr
      have hopt := hR.2 (iv c) hact0
      have heq_c : iv' c = iv c := (hiffR (iv c) hopt c).mp rfl
      rwa [heq_c]
  · refine ⟨fun β h => ?_, fun q hq => ?_⟩
    · obtain ⟨h1, h2, hact⟩ := hC.1 β h
      exact ⟨h1, h2, (colActive_of_sameOrderType H hKN p hotpI hotpJ (hiffC β h)).mp hact⟩
    · rcases hq.1 with ⟨c, rfl⟩
      have hact0 : ColActive H p iv jv (jv c) :=
        (colActive_of_sameOrderType H hKN p hotpI hotpJ
          (fun d => sameOrderType_eq_iff hotpJ d c)).mpr hq
      have hopt := hC.2 (jv c) hact0
      have heq_c : jv' c = jv c := (hiffC (jv c) hopt c).mp rfl
      rwa [heq_c]

/-- **Index-Conservation (IC) (Theorem 4.3 Step 5):** Adjacent valid non-constant tuples at
consecutive levels `p` and `p + 1` (each with `≤ 1` active row and `≤ 1` active col in
`[K, N_hom - K)`) must share an active row or an active column. -/
private theorem index_conservation {P : Params} {k ℓ n N_hom : ℕ}
    (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (hR : 2 * P.K + 2 * hostBicliqueBound P k ≤ N_hom)
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    (H : HomGrid P k ℓ s G N_hom) (p : Fin ℓ)
    (iv₁ jv₁ iv₂ jv₂ : Fin P.K → Fin N_hom)
    (hadj : (s p.castSucc).AdjRep P G k (s p.succ)
      (wTuple H.grid p.castSucc iv₁ jv₁) (wTuple H.grid p.succ iv₂ jv₂))
    (optR₁ optC₁ optR₂ optC₂ : Option (Fin N_hom))
    (hR₁ : OptRowActive H p.castSucc iv₁ jv₁ optR₁)
    (hC₁ : OptColActive H p.castSucc iv₁ jv₁ optC₁)
    (hR₂ : OptRowActive H p.succ iv₂ jv₂ optR₂)
    (hC₂ : OptColActive H p.succ iv₂ jv₂ optC₂)
    (hne₁ : optR₁.isSome ∨ optC₁.isSome)
    (hne₂ : optR₂.isSome ∨ optC₂.isSome)
    (hdisjR : ∀ α₁ α₂, optR₁ = some α₁ → optR₂ = some α₂ → α₁ ≠ α₂)
    (hdisjC : ∀ β₁ β₂, optC₁ = some β₁ → optC₂ = some β₂ → β₁ ≠ β₂) :
    False := by
  let R := hostBicliqueBound P k
  by_cases hR0 : R = 0
  · exact hostSimp_biclique_free P hG hk1 hk2
      (fun i => Fin.elim0 (hR0 ▸ i)) (fun j => Fin.elim0 (hR0 ▸ j))
      (fun i => Fin.elim0 (hR0 ▸ i)) (fun j => Fin.elim0 (hR0 ▸ j))
      (fun i => Fin.elim0 (hR0 ▸ i)) (fun i => Fin.elim0 (hR0 ▸ i))
  have hRpos : 0 < R := Nat.pos_of_ne_zero hR0
  let z0 : Fin R := ⟨0, hRpos⟩
  have hvalid₁ : (s p.castSucc).ValidRep P G k (wTuple H.grid p.castSucc iv₁ jv₁) := hadj.1
  have hvalid₂ : (s p.succ).ValidRep P G k (wTuple H.grid p.succ iv₂ jv₂) := hadj.2.1
  obtain ⟨iv₁', jv₁', heq₁, hR₁', hslidR₁, hC₁', hslidC₁⟩ :=
    slide_opt_pair (by omega) H p.castSucc iv₁ jv₁ hvalid₁ optR₁ optC₁ hR₁ hC₁
  obtain ⟨iv₂', jv₂', heq₂, hR₂', hslidR₂, hC₂', hslidC₂⟩ :=
    slide_opt_pair (by omega) H p.succ iv₂ jv₂ hvalid₂ optR₂ optC₂ hR₂ hC₂
  have hadj' : (s p.castSucc).AdjRep P G k (s p.succ)
      (wTuple H.grid p.castSucc iv₁' jv₁') (wTuple H.grid p.succ iv₂' jv₂') :=
    adjRep_of_eqRep heq₁ heq₂ hadj
  obtain ⟨fR₁, fR₂, hR_otp, hR_gap1, hR_gap2⟩ :=
    exists_vary_axis (R := R) hR iv₁' iv₂' optR₁ optR₂ hslidR₁ hslidR₂ hdisjR
  obtain ⟨fC₁, fC₂, hC_otp, hC_gap1, hC_gap2⟩ :=
    exists_vary_axis (R := R) hR jv₁' jv₂' optC₁ optC₂ hslidC₁ hslidC₂ hdisjC
  let ivU (u : Fin R) : Fin P.K → Fin N_hom := if optR₁.isSome then fR₁ u else fR₁ z0
  let jvU (u : Fin R) : Fin P.K → Fin N_hom := if optR₁.isSome then fC₁ z0 else fC₁ u
  let ivV (w : Fin R) : Fin P.K → Fin N_hom := if optR₂.isSome then fR₂ w else fR₂ z0
  let jvV (w : Fin R) : Fin P.K → Fin N_hom := if optR₂.isSome then fC₂ z0 else fC₂ w
  have hadj_uv : ∀ u w : Fin R,
      (s p.castSucc).AdjRep P G k (s p.succ)
        (wTuple H.grid p.castSucc (ivU u) (jvU u))
        (wTuple H.grid p.succ (ivV w) (jvV w)) := by
    intro u w
    have hotpR : SameOrderType (appendK iv₁' iv₂') (appendK (ivU u) (ivV w)) := by
      dsimp only [ivU, ivV]; split_ifs <;> exact hR_otp _ _
    have hotpC : SameOrderType (appendK jv₁' jv₂') (appendK (jvU u) (jvV w)) := by
      dsimp only [jvU, jvV]; split_ifs <;> exact hC_otp _ _
    exact (H.hom_adj p iv₁' iv₂' (ivU u) (ivV w) jv₁' jv₂' (jvU u) (jvV w) hotpR hotpC).mp hadj'
  have hvalU : ∀ u : Fin R, (s p.castSucc).ValidRep P G k (wTuple H.grid p.castSucc (ivU u) (jvU u)) :=
    fun u => (hadj_uv u z0).1
  have hvalV : ∀ w : Fin R, (s p.succ).ValidRep P G k (wTuple H.grid p.succ (ivV w) (jvV w)) :=
    fun w => (hadj_uv z0 w).2.1
  let U : Fin R → HostVertex P G k := fun u =>
    (s p.castSucc).decode P G k (wTuple H.grid p.castSucc (ivU u) (jvU u)) (hvalU u)
  let V : Fin R → HostVertex P G k := fun w =>
    (s p.succ).decode P G k (wTuple H.grid p.succ (ivV w) (jvV w)) (hvalV w)
  have hU_adj_V : ∀ u w : Fin R, (hostSimp P G k).Adj (U u) (V w) := by
    intro u w; rcases hadj_uv u w with ⟨_, _, ha⟩; exact ha
  have hdisj_UV : ∀ u w : Fin R, U u ≠ V w := by
    intro u w heq; have ha := hU_adj_V u w; rw [heq] at ha; exact hostSimp_irrefl P G k (V w) ha
  have hU_inj : Function.Injective U := by
    suffices hlt : ∀ u₁ u₂ : Fin R, u₁ < u₂ → U u₁ ≠ U u₂ by
      intro u₁ u₂ heq
      rcases lt_trichotomy u₁ u₂ with h | h | h
      · exact (hlt u₁ u₂ h heq).elim
      · exact h
      · exact (hlt u₂ u₁ h heq.symm).elim
    intro u₁ u₂ hu heq
    have heqRep : (s p.castSucc).EqRep P G k
        (wTuple H.grid p.castSucc (ivU u₁) (jvU u₁))
        (wTuple H.grid p.castSucc (ivU u₂) (jvU u₂)) := ⟨hvalU u₁, hvalU u₂, heq⟩
    cases hoptR : optR₁ with
    | some α₁ =>
      simp only [ivU, jvU, hoptR, Option.isSome_some, ↓reduceIte] at heqRep
      have hact : RowActive H p.castSucc iv₁' jv₁' α₁ := (hR₁'.1 α₁ hoptR).2.2
      have hj_otp : SameOrderType jv₁' (fC₁ z0) := fun s t => by
        have := hC_otp z0 z0 ⟨s.val, by omega⟩ ⟨t.val, by omega⟩
        simpa [appendK, s.isLt, t.isLt] using this
      have hact' : RowActive H p.castSucc iv₁' (fC₁ z0) α₁ :=
        (rowActive_of_sameOrderType H (by omega) p.castSucc
          (sameOrderType_refl iv₁') hj_otp (fun _ => Iff.rfl)).mp hact
      exact not_eqRep_of_rowActive_gap H p.castSucc hact' (hR_gap1 α₁ hoptR u₁ u₂ hu) heqRep
    | none =>
      cases hoptC : optC₁ with
      | none => simp [hoptR, hoptC] at hne₁
      | some β₁ =>
        simp only [ivU, jvU, hoptR, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at heqRep
        have hact : ColActive H p.castSucc iv₁' jv₁' β₁ := (hC₁'.1 β₁ hoptC).2.2
        have hi_otp : SameOrderType iv₁' (fR₁ z0) := fun s t => by
          have := hR_otp z0 z0 ⟨s.val, by omega⟩ ⟨t.val, by omega⟩
          simpa [appendK, s.isLt, t.isLt] using this
        have hact' : ColActive H p.castSucc (fR₁ z0) jv₁' β₁ :=
          (colActive_of_sameOrderType H (by omega) p.castSucc
            hi_otp (sameOrderType_refl jv₁') (fun _ => Iff.rfl)).mp hact
        exact not_eqRep_of_colActive_gap H p.castSucc hact' (hC_gap1 β₁ hoptC u₁ u₂ hu) heqRep
  have hV_inj : Function.Injective V := by
    suffices hlt : ∀ w₁ w₂ : Fin R, w₁ < w₂ → V w₁ ≠ V w₂ by
      intro w₁ w₂ heq
      rcases lt_trichotomy w₁ w₂ with h | h | h
      · exact (hlt w₁ w₂ h heq).elim
      · exact h
      · exact (hlt w₂ w₁ h heq.symm).elim
    intro w₁ w₂ hw heq
    have heqRep : (s p.succ).EqRep P G k
        (wTuple H.grid p.succ (ivV w₁) (jvV w₁))
        (wTuple H.grid p.succ (ivV w₂) (jvV w₂)) := ⟨hvalV w₁, hvalV w₂, heq⟩
    cases hoptR : optR₂ with
    | some α₂ =>
      simp only [ivV, jvV, hoptR, Option.isSome_some, ↓reduceIte] at heqRep
      have hact : RowActive H p.succ iv₂' jv₂' α₂ := (hR₂'.1 α₂ hoptR).2.2
      have hj_otp : SameOrderType jv₂' (fC₂ z0) := fun s t => by
        have := hC_otp z0 z0 ⟨s.val + P.K, by omega⟩ ⟨t.val + P.K, by omega⟩
        have hs : ¬ (s.val + P.K < P.K) := by omega
        have ht : ¬ (t.val + P.K < P.K) := by omega
        simpa [appendK, hs, ht] using this
      have hact' : RowActive H p.succ iv₂' (fC₂ z0) α₂ :=
        (rowActive_of_sameOrderType H (by omega) p.succ
          (sameOrderType_refl iv₂') hj_otp (fun _ => Iff.rfl)).mp hact
      exact not_eqRep_of_rowActive_gap H p.succ hact' (hR_gap2 α₂ hoptR w₁ w₂ hw) heqRep
    | none =>
      cases hoptC : optC₂ with
      | none => simp [hoptR, hoptC] at hne₂
      | some β₂ =>
        simp only [ivV, jvV, hoptR, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at heqRep
        have hact : ColActive H p.succ iv₂' jv₂' β₂ := (hC₂'.1 β₂ hoptC).2.2
        have hi_otp : SameOrderType iv₂' (fR₂ z0) := fun s t => by
          have := hR_otp z0 z0 ⟨s.val + P.K, by omega⟩ ⟨t.val + P.K, by omega⟩
          have hs : ¬ (s.val + P.K < P.K) := by omega
          have ht : ¬ (t.val + P.K < P.K) := by omega
          simpa [appendK, hs, ht] using this
        have hact' : ColActive H p.succ (fR₂ z0) jv₂' β₂ :=
          (colActive_of_sameOrderType H (by omega) p.succ
            hi_otp (sameOrderType_refl jv₂') (fun _ => Iff.rfl)).mp hact
        exact not_eqRep_of_colActive_gap H p.succ hact' (hC_gap2 β₂ hoptC w₁ w₂ hw) heqRep
  exact hostSimp_biclique_free P hG hk1 hk2 U V hU_inj hV_inj hdisj_UV hU_adj_V

/-! ## 5. Bind_L (BL) and Subdivision Transduction Recovery (Theorem 4.3 Steps 5–6) -/

/-- **`Bind_L` Uniqueness (BL) (Theorem 4.3 Step 5):** If a valid level-`0` tuple `(iv, jv)` has
unique active row `α ∈ [K, N_hom - K)`, satisfies `BindMem (x u_idx) y`, and fails `BindMem` at
some other middle index `u'_idx ≠ u_idx`, then `α = u_idx`. -/
private theorem bind_L_unique {P : Params} {k ℓ n N_hom : ℕ}
    (hk_neq : P.M_neq ≤ k) (hL : 2 * P.K + max P.L_θ P.M_neq ≤ N_hom)
    {s : Fin (ℓ + 1) → HostSort3} {G : PRGraph (Fin n)} (hG : P.IsForbiddenFree G)
    (H : HomGrid P k ℓ s G N_hom)
    (iv jv : Fin P.K → Fin N_hom)
    (hvalid : (s 0).ValidRep P G k (wTuple H.grid 0 iv jv))
    (α u_idx u'_idx : Fin N_hom)
    (hα1 : P.K ≤ α.val) (hα2 : α.val < N_hom - P.K)
    (hu1 : P.K ≤ u_idx.val) (hu2 : u_idx.val < N_hom - P.K)
    (hu'1 : P.K ≤ u'_idx.val) (hu'2 : u'_idx.val < N_hom - P.K)
    (hne : u'_idx ≠ u_idx)
    (hact : OptRowActive H 0 iv jv (some α))
    (hmem : (s 0).BindMem P G (H.x u_idx) (wTuple H.grid 0 iv jv))
    (huniq : ¬ (s 0).BindMem P G (H.x u'_idx) (wTuple H.grid 0 iv jv)) :
    α = u_idx := by
  by_cases hs0 : s 0 = .p0
  · have hα_eq : α = iv ⟨0, by have := P.two_le_K; omega⟩ :=
      rowActive_eq_zero_of_p0 H 0 hs0 hvalid (hact.1 α rfl).2.2
    have hw_eq : wTuple H.grid 0 iv jv =
        H.grid.rep 0 (iv ⟨0, by have := P.two_le_K; omega⟩) (jv ⟨0, by have := P.two_le_K; omega⟩) := by
      funext c
      have har : (s 0).arity P = 1 := by rw [hs0]; rfl
      have hc0 : c.val = 0 := by have := c.isLt; omega
      have hidx : (⟨c.val, lt_of_lt_of_le c.isLt ((s 0).arity_le_K P)⟩ : Fin P.K) =
          ⟨0, by have := P.two_le_K; omega⟩ := Fin.ext hc0
      simp only [wTuple, hidx]
    rw [hw_eq, H.x_bind_self] at hmem
    exact hα_eq.trans hmem.symm
  · have hcol_none : OptColActive H 0 iv jv none :=
      ⟨(fun _ h => by cases h), fun q hq => absurd hq (not_colActive_zero H hvalid q)⟩
    obtain ⟨iv', jv', heq_slide, _, hslidR, _, _⟩ :=
      slide_opt_pair (by omega) H 0 iv jv hvalid (some α) none hact hcol_none
    have hvalid' : (s 0).ValidRep P G k (wTuple H.grid 0 iv' jv') := heq_slide.2.1
    have hout : ∀ c, iv' c ≠ α → (iv' c).val < P.K ∨ N_hom - P.K ≤ (iv' c).val :=
      fun c hc => hslidR.2 c (fun α' h => by injection h with h; exact h ▸ hc)
    have hmem' : (s 0).BindMem P G (H.x u_idx) (wTuple H.grid 0 iv' jv') :=
      (bindMem_of_eqRep heq_slide).mp hmem
    have huniq' : ¬ (s 0).BindMem P G (H.x u'_idx) (wTuple H.grid 0 iv' jv') :=
      fun h => huniq ((bindMem_of_eqRep heq_slide).mpr h)
    let ivAt (γ : Fin N_hom) : Fin P.K → Fin N_hom := replaceVal iv' α γ
    let B (i γ : Fin N_hom) : Prop := (s 0).BindMem P G (H.x i) (wTuple H.grid 0 (ivAt γ) jv')
    have hivAt_self : ivAt α = iv' := by
      funext c; by_cases h : iv' c = α <;> simp [ivAt, replaceVal, h]
    have hBu : B u_idx α := by simpa [B, hivAt_self] using hmem'
    have hBu' : ¬ B u'_idx α := by simpa [B, hivAt_self] using huniq'
    have hmid_cmp : ∀ (x y : Fin N_hom),
        (x.val < P.K ∨ N_hom - P.K ≤ x.val) → P.K ≤ y.val → y.val < N_hom - P.K →
        (x ≤ y ↔ x.val < P.K) ∧ (y ≤ x ↔ N_hom - P.K ≤ x.val) := by
      intro x y hx hy1 hy2
      rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
      rcases hx with hx | hx <;> constructor <;> omega
    have hivAt_otp : ∀ γ : Fin N_hom, P.K ≤ γ.val → γ.val < N_hom - P.K →
        SameOrderType iv' (ivAt γ) := by
      intro γ hγ1 hγ2 s t
      by_cases hs : iv' s = α <;> by_cases ht : iv' t = α
      · simp [ivAt, replaceVal, hs, ht]
      · simp only [ivAt, replaceVal, hs, ht, ↓reduceIte]
        rw [(hmid_cmp (iv' t) α (hout t ht) hα1 hα2).2, (hmid_cmp (iv' t) γ (hout t ht) hγ1 hγ2).2]
      · simp only [ivAt, replaceVal, hs, ht, ↓reduceIte]
        rw [(hmid_cmp (iv' s) α (hout s hs) hα1 hα2).1, (hmid_cmp (iv' s) γ (hout s hs) hγ1 hγ2).1]
      · simp [ivAt, replaceVal, hs, ht]
    have hB_inv : ∀ i₁ γ₁ i₂ γ₂ : Fin N_hom,
        P.K ≤ i₁.val → i₁.val < N_hom - P.K → P.K ≤ γ₁.val → γ₁.val < N_hom - P.K →
        P.K ≤ i₂.val → i₂.val < N_hom - P.K → P.K ≤ γ₂.val → γ₂.val < N_hom - P.K →
        (i₁ ≤ γ₁ ↔ i₂ ≤ γ₂) → (γ₁ ≤ i₁ ↔ γ₂ ≤ i₂) →
        (B i₁ γ₁ ↔ B i₂ γ₂) := by
      intro i₁ γ₁ i₂ γ₂ hi1a hi1b hγ1a hγ1b hi2a hi2b hγ2a hγ2b hle1 hle2
      have hjoint : SameOrderType (appendK (fun _ : Fin P.K => i₁) (ivAt γ₁))
          (appendK (fun _ : Fin P.K => i₂) (ivAt γ₂)) := by
        refine sameOrderType_appendK (fun _ _ => by simp)
          (sameOrderType_trans (sameOrderType_symm (hivAt_otp γ₁ hγ1a hγ1b)) (hivAt_otp γ₂ hγ2a hγ2b))
          (fun _ t => by
            by_cases ht : iv' t = α
            · simp only [ivAt, replaceVal, ht, ↓reduceIte]; exact hle1
            · simp only [ivAt, replaceVal, ht, ↓reduceIte]
              rw [(hmid_cmp (iv' t) i₁ (hout t ht) hi1a hi1b).2,
                  (hmid_cmp (iv' t) i₂ (hout t ht) hi2a hi2b).2])
          (fun s _ => by
            by_cases hs : iv' s = α
            · simp only [ivAt, replaceVal, hs, ↓reduceIte]; exact hle2
            · simp only [ivAt, replaceVal, hs, ↓reduceIte]
              rw [(hmid_cmp (iv' s) i₁ (hout s hs) hi1a hi1b).1,
                  (hmid_cmp (iv' s) i₂ (hout s hs) hi2a hi2b).1])
      exact H.hom_bind (fun _ => i₁) (ivAt γ₁) (fun _ => i₂) (ivAt γ₂) jv' jv' jv' jv'
        hjoint (sameOrderType_appendK_diag (sameOrderType_refl jv'))
    have hLθ4 : 4 ≤ P.L_θ := P.four_le_L_θ
    let p0 : Fin N_hom := ⟨P.K, by omega⟩
    let p1 : Fin N_hom := ⟨P.K + 1, by omega⟩
    have hp0_1 : P.K ≤ p0.val := by simp [p0]
    have hp0_2 : p0.val < N_hom - P.K := by simp [p0]; omega
    have hp1_1 : P.K ≤ p1.val := by simp [p1]
    have hp1_2 : p1.val < N_hom - P.K := by simp [p1]; omega
    have hp01 : p0 < p1 := by simp [Fin.lt_def, p0, p1]
    have hB_lt : ∀ i γ, P.K ≤ i.val → i.val < N_hom - P.K → P.K ≤ γ.val → γ.val < N_hom - P.K →
        i < γ → (B i γ ↔ B p0 p1) := fun i γ hi1 hi2 hγ1 hγ2 hlt =>
      hB_inv i γ p0 p1 hi1 hi2 hγ1 hγ2 hp0_1 hp0_2 hp1_1 hp1_2
        (by simp [le_of_lt hlt, le_of_lt hp01]) (by simp [not_le_of_gt hlt, not_le_of_gt hp01])
    have hB_gt : ∀ i γ, P.K ≤ i.val → i.val < N_hom - P.K → P.K ≤ γ.val → γ.val < N_hom - P.K →
        γ < i → (B i γ ↔ B p1 p0) := fun i γ hi1 hi2 hγ1 hγ2 hlt =>
      hB_inv i γ p1 p0 hi1 hi2 hγ1 hγ2 hp1_1 hp1_2 hp0_1 hp0_2
        (by simp [not_le_of_gt hlt, not_le_of_gt hp01]) (by simp [le_of_lt hlt, le_of_lt hp01])
    have hB_eq : ∀ i, P.K ≤ i.val → i.val < N_hom - P.K → (B i i ↔ B p0 p0) := fun i hi1 hi2 =>
      hB_inv i i p0 p0 hi1 hi2 hi1 hi2 hp0_1 hp0_2 hp0_1 hp0_2 (by simp) (by simp)
    -- Step 1: `B p0 p1 ↔ B p1 p0` via Lemma 3.2(1)
    let midL (t : Fin P.L_θ) : Fin N_hom := ⟨P.K + t.val, by have := t.isLt; omega⟩
    have hmidL_1 : ∀ t, P.K ≤ (midL t).val := fun t => by simp [midL]
    have hmidL_2 : ∀ t, (midL t).val < N_hom - P.K := fun t => by simp [midL]; have := t.isLt; omega
    have hmidL_lt : ∀ t₁ t₂ : Fin P.L_θ, t₁ < t₂ → midL t₁ < midL t₂ := fun t₁ t₂ h => by
      rw [Fin.lt_def] at h ⊢; simp [midL]; exact h
    have hsym : B p0 p1 ↔ B p1 p0 := by
      constructor
      · intro hlt
        by_contra hngt
        refine P.no_theta_offdiag_ladder_swapped hG
          (fun i => toThetaArg P (wTuple H.grid 0 (ivAt (midL i)) jv') hs0)
          (fun j => H.x (midL j)) ⟨?_, ?_⟩
        · intro i j hji
          rw [← bindMem_iff_thetaSet P G hs0]
          exact (hB_lt (midL j) (midL i) (hmidL_1 j) (hmidL_2 j) (hmidL_1 i) (hmidL_2 i)
            (hmidL_lt j i hji)).mpr hlt
        · intro i j hij hmem_ij
          rw [← bindMem_iff_thetaSet P G hs0] at hmem_ij
          exact hngt ((hB_gt (midL j) (midL i) (hmidL_1 j) (hmidL_2 j) (hmidL_1 i) (hmidL_2 i)
            (hmidL_lt i j hij)).mp hmem_ij)
      · intro hgt
        by_contra hnlt
        refine P.no_theta_offdiag_ladder hG
          (fun i => toThetaArg P (wTuple H.grid 0 (ivAt (midL i)) jv') hs0)
          (fun j => H.x (midL j)) ⟨?_, ?_⟩
        · intro i j hij
          rw [← bindMem_iff_thetaSet P G hs0]
          exact (hB_gt (midL j) (midL i) (hmidL_1 j) (hmidL_2 j) (hmidL_1 i) (hmidL_2 i)
            (hmidL_lt i j hij)).mpr hgt
        · intro i j hji hmem_ij
          rw [← bindMem_iff_thetaSet P G hs0] at hmem_ij
          exact hnlt ((hB_lt (midL j) (midL i) (hmidL_1 j) (hmidL_2 j) (hmidL_1 i) (hmidL_2 i)
            (hmidL_lt j i hji)).mp hmem_ij)
    -- Step 2: `¬ B p0 p1` (rules out both `(1, 1, 1)` by uniqueness and `(1, 0, 1)` by Lemma 3.1(2))
    have hnlt : ¬ B p0 p1 := by
      intro hlt
      have hgt : B p1 p0 := hsym.mp hlt
      by_cases heq : B p0 p0
      · apply hBu'
        rcases lt_trichotomy u'_idx α with h | h | h
        · exact (hB_lt u'_idx α hu'1 hu'2 hα1 hα2 h).mpr hlt
        · subst h; exact (hB_eq u'_idx hu'1 hu'2).mpr heq
        · exact (hB_gt u'_idx α hu'1 hu'2 hα1 hα2 h).mpr hgt
      · classical
        let midM (t : Fin P.M_neq) : Fin N_hom := ⟨P.K + t.val, by have := t.isLt; omega⟩
        have hmidM_1 : ∀ t, P.K ≤ (midM t).val := fun t => by simp [midM]
        have hmidM_2 : ∀ t, (midM t).val < N_hom - P.K := fun t => by simp [midM]; have := t.isLt; omega
        have hmidM_inj : Function.Injective midM := fun t₁ t₂ h => by
          have := congrArg Fin.val h; simp only [midM] at this; exact Fin.ext (by omega)
        let v : Fin P.M_neq → Fin n := fun t => H.x (midM t)
        have hv_inj : Function.Injective v := H.x_inj.comp hmidM_inj
        let Y : Finset (Fin n) := Finset.univ.image v
        have hY_card : Y.card = P.M_neq := by
          rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
        have hY1 : 1 ≤ Y.card := by rw [hY_card]; exact P.one_le_M_neq
        have hYk : Y.card ≤ k := by rw [hY_card]; exact hk_neq
        have hex_u : ∀ t : Fin P.M_neq, ∃ a : Fin n,
            ∀ y ∈ Y, G.Adj a y ↔
              y ∈ P.thetaSet G (toThetaArg P (wTuple H.grid 0 (ivAt (midM t)) jv') hs0) := by
          intro t
          have hvt : (s 0).ValidRep P G k (wTuple H.grid 0 (ivAt (midM t)) jv') :=
            (H.validRep_of_sameOrderType 0 (hivAt_otp (midM t) (hmidM_1 t) (hmidM_2 t))
              (sameOrderType_refl jv')).mp hvalid'
          have hS : P.thetaSet G (toThetaArg P (wTuple H.grid 0 (ivAt (midM t)) jv') hs0) ∈
              P.SFamily G k := (validRep_iff_thetaSet P G k hs0 _).mp hvt
          have hcard_le := hS.1.2 Y hY1 hYk
          have hpos : 0 < (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔
              y ∈ P.thetaSet G (toThetaArg P (wTuple H.grid 0 (ivAt (midM t)) jv') hs0))).card := by
            have := P.one_le_M_neq; omega
          obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
          exact ⟨a, (Finset.mem_filter.mp ha).2⟩
        choose u hu using hex_u
        refine P.no_coMatching_tuple hG u v (fun t₁ t₂ => ?_)
        rw [hu t₁ (v t₂) (Finset.mem_image_of_mem v (Finset.mem_univ t₂)),
            ← bindMem_iff_thetaSet P G hs0]
        change B (midM t₂) (midM t₁) ↔ t₁ ≠ t₂
        rcases lt_trichotomy t₂ t₁ with h | rfl | h
        · have hlt' : midM t₂ < midM t₁ := by rw [Fin.lt_def] at h ⊢; simp [midM]; exact h
          simp [(hB_lt _ _ (hmidM_1 t₂) (hmidM_2 t₂) (hmidM_1 t₁) (hmidM_2 t₁) hlt').mpr hlt, ne_of_gt h]
        · simp [(hB_eq _ (hmidM_1 t₂) (hmidM_2 t₂)).not.mpr heq]
        · have hgt' : midM t₁ < midM t₂ := by rw [Fin.lt_def] at h ⊢; simp [midM]; exact h
          simp [(hB_gt _ _ (hmidM_1 t₂) (hmidM_2 t₂) (hmidM_1 t₁) (hmidM_2 t₁) hgt').mpr hgt, ne_of_lt h]
    have hngt : ¬ B p1 p0 := fun h => hnlt (hsym.mpr h)
    -- Step 3: `B u_idx α` forces `α = u_idx`
    rcases lt_trichotomy u_idx α with h | h | h
    · exact absurd ((hB_lt u_idx α hu1 hu2 hα1 hα2 h).mp hBu) hnlt
    · exact h.symm
    · exact absurd ((hB_gt u_idx α hu1 hu2 hα1 hα2 h).mp hBu) hngt

/-- **Theorem 4.3 Steps 3–6 (Transducing All Simple Graphs from Arbitrarily Large Grids):**
If `C` is `(H_{t₀}, M̄_{t₀}, K_{c₀}^irrefl)`-free and admits `ProfileGrid`s of a fixed profile
`(ℓ, s)` (`2 ≤ ℓ`) at every size `N`, and `k ≥ max(k₀, Q₀ + L - 1, N₀ + 1)` with no-coding
bound `M₀ ≥ 3`, then `C` FO-transduces `allSimpleGraphs`. -/
theorem transduces_allSimpleGraphs_of_profileGrid (P : Params) {k k₀ M₀ : ℕ}
    (hk0 : k₀ ≤ k) (hk0_neq : P.M_neq ≤ k₀) (hM0 : 3 ≤ M₀)
    (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (C : GraphClass) (hCfree : ∀ n G, C n G → P.IsForbiddenFree G)
    (hNoCod : ∀ (n : ℕ) (G : PRGraph (Fin n)), C n G →
      ∀ (part : IdxPart P) (c₀ : P.Idx → Fin n) (ξ ζ : Fin M₀ → P.Idx → Fin n),
        (∀ u v : Fin M₀, P.thetaSet G (mergeTuple part c₀ (ξ u) (ζ v)) ∈ P.SFamily G k₀) →
        ¬ Function.Injective (fun p : Fin M₀ × Fin M₀ =>
            P.thetaSet G (mergeTuple part c₀ (ξ p.1) (ζ p.2))))
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3)
    (hgrid : ∀ N : ℕ, ∃ (n : ℕ) (G : PRGraph (Fin n)), C n G ∧
      Nonempty (ProfileGrid P k ℓ s G N)) :
    Transduces C allSimpleGraphs := by
  have hk_pos : 1 ≤ k := by have := P.two_le_L; have := P.L_add_one_le_N₀; omega
  obtain ⟨T, hT⟩ := exists_profile_transduction P k hk_pos ℓ hℓ s
  refine ⟨T, fun m F₀ hF0 => ?_⟩
  classical
  let k_mid : ℕ := ℓ / 2
  have hk_mid : 1 ≤ k_mid := by omega
  let L_sub : ℕ := 2 * k_mid + 2
  have hL_sub : 2 ≤ L_sub := by omega
  let F : SimpleGraph (SubdivVertex F₀ L_sub) := subdivGraph F₀ L_sub hL_sub
  let V_L : Finset (SubdivVertex F₀ L_sub) := Finset.univ.filter (fun x => x.isLeft = true)
  let V_R : Finset (SubdivVertex F₀ L_sub) := Finset.univ.filter (fun x => x.isLeft = false)
  let m_F : ℕ := max V_L.card V_R.card
  let R : ℕ := hostBicliqueBound P k
  let N_mid : ℕ := max (max (max m_F (2 * R + 2)) (2 * M₀)) (max P.L_θ P.M_neq)
  let N_hom : ℕ := N_mid + 2 * P.K
  have hVL_le : V_L.card ≤ N_mid :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hVR_le : V_R.card ≤ N_mid :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hR_le : 2 * R + 2 ≤ N_mid :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hM0_le : 2 * M₀ ≤ N_mid := (le_max_right _ _).trans (le_max_left _ _)
  have hLθ_le : P.L_θ ≤ N_mid := (le_max_left _ _).trans (le_max_right _ _)
  have hMneq_le : P.M_neq ≤ N_mid := (le_max_right _ _).trans (le_max_right _ _)
  have hNmid_two : 2 ≤ N_mid := by omega
  obtain ⟨n, G, hCG, ⟨H⟩⟩ := extract_homGrid P (hk0_neq.trans hk0) s C hCfree hgrid N_hom
  have hG : P.IsForbiddenFree G := hCfree n G hCG
  have hNoCodG := hNoCod n G hCG
  -- Middle-block embeddings `ι_L` and `ι_R`
  let midEmb (t : Fin N_mid) : Fin N_hom := ⟨P.K + t.val, by have := t.isLt; omega⟩
  have hmidEmb_inj : Function.Injective midEmb := fun a b h => by
    have := congrArg Fin.val h; simp only [midEmb] at this; exact Fin.ext (by omega)
  have hmidEmb_in : ∀ t, P.K ≤ (midEmb t).val ∧ (midEmb t).val < N_hom - P.K := fun t => by
    simp only [midEmb]; have := t.isLt; omega
  let ι_L (z : SubdivVertex F₀ L_sub) (hz : z.isLeft = true) : Fin N_hom :=
    midEmb ⟨(V_L.equivFin ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩).val,
      lt_of_lt_of_le (V_L.equivFin _).isLt hVL_le⟩
  let ι_R (z : SubdivVertex F₀ L_sub) (hz : z.isLeft = false) : Fin N_hom :=
    midEmb ⟨(V_R.equivFin ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩).val,
      lt_of_lt_of_le (V_R.equivFin _).isLt hVR_le⟩
  have hιL_in : ∀ z hz, P.K ≤ (ι_L z hz).val ∧ (ι_L z hz).val < N_hom - P.K :=
    fun z hz => hmidEmb_in _
  have hιR_in : ∀ z hz, P.K ≤ (ι_R z hz).val ∧ (ι_R z hz).val < N_hom - P.K :=
    fun z hz => hmidEmb_in _
  have hιL_inj : ∀ z₁ hz₁ z₂ hz₂, ι_L z₁ hz₁ = ι_L z₂ hz₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := congrArg Fin.val (hmidEmb_inj heq)
    have h2 : V_L.equivFin ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ z₁, hz₁⟩⟩ =
        V_L.equivFin ⟨z₂, Finset.mem_filter.mpr ⟨Finset.mem_univ z₂, hz₂⟩⟩ :=
      Fin.ext h1
    exact congrArg Subtype.val (V_L.equivFin.injective h2)
  have hιR_inj : ∀ z₁ hz₁ z₂ hz₂, ι_R z₁ hz₁ = ι_R z₂ hz₂ → z₁ = z₂ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := congrArg Fin.val (hmidEmb_inj heq)
    have h2 : V_R.equivFin ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ z₁, hz₁⟩⟩ =
        V_R.equivFin ⟨z₂, Finset.mem_filter.mpr ⟨Finset.mem_univ z₂, hz₂⟩⟩ :=
      Fin.ext h1
    exact congrArg Subtype.val (V_R.equivFin.injective h2)
  have hιL_eq : ∀ z₁ z₂ hz₁ hz₂, z₁ = z₂ → ι_L z₁ hz₁ = ι_L z₂ hz₂ := by
    rintro z _ _ _ rfl; rfl
  let mid0 : Fin N_hom := midEmb ⟨0, by omega⟩
  have hmid0_in : P.K ≤ mid0.val ∧ mid0.val < N_hom - P.K := hmidEmb_in _
  have horig_left : ∀ v : Fin (m + 2), (SubdivVertex.orig v : SubdivVertex F₀ L_sub).isLeft = true :=
    fun _ => rfl
  -- Profile coloring `pc` (Step 5)
  let pc : ProfileColoring P ℓ s (Fin n) :=
    { uX := { y | ∃ v : Fin (m + 2), y = H.x (ι_L (.orig v) (horig_left v)) }
      uOut := { y | ∃ v : Fin m, y = H.x (ι_L (.orig (Fin.castAdd 2 v)) (horig_left _)) }
      aLayer := fun t c =>
        { y | ∃ (z : SubdivVertex F₀ L_sub) (hz : z.layer = 2 * t.val),
            y = H.grid.rep 0 (ι_L z (by simp [SubdivVertex.isLeft, hz])) mid0 c }
      bLayer := fun t c =>
        { y | ∃ (z : SubdivVertex F₀ L_sub) (hz : z.layer = 2 * t.val + 1),
            y = H.grid.rep ⟨ℓ, Nat.lt_succ_self ℓ⟩ mid0 (ι_R z (by simp [SubdivVertex.isLeft, hz])) c }
      wLayer := fun p c =>
        { y | ∃ (u v : SubdivVertex F₀ L_sub) (hu : u.isLeft = true) (hv : v.isLeft = false),
            F.Adj u v ∧ y = H.grid.rep ⟨p.val + 1, by omega⟩ (ι_L u hu) (ι_R v hv) c }
      rLayer := fun p c =>
        { y | ∃ (i j : Fin N_hom), i.val < P.K ∧ j.val < P.K ∧ y = H.grid.rep p i j c } }
  -- Helper: every genuine middle node satisfies `SemNonConst`
  have hgenuine_nonConst : ∀ (p : Fin (ℓ + 1)) (i j : Fin N_hom),
      P.K ≤ i.val → P.K ≤ j.val → SemNonConst P k ℓ s G pc p (H.grid.rep p i j) := by
    intro p i j hi hj ⟨d, hd_mem, heq⟩
    have hex : ∀ c : Fin ((s p).arity P), ∃ ij : Fin N_hom × Fin N_hom,
        ij.1.val < P.K ∧ ij.2.val < P.K ∧ d c = H.grid.rep p ij.1 ij.2 c := by
      intro c
      rcases hd_mem c with ⟨ic, jc, hic, hjc, hdc⟩
      exact ⟨(ic, jc), hic, hjc, hdc⟩
    choose ij hij using hex
    let iv' : Fin P.K → Fin N_hom := fun c =>
      if h : c.val < (s p).arity P then (ij ⟨c.val, h⟩).1 else ⟨0, by have := P.two_le_K; omega⟩
    let jv' : Fin P.K → Fin N_hom := fun c =>
      if h : c.val < (s p).arity P then (ij ⟨c.val, h⟩).2 else ⟨0, by have := P.two_le_K; omega⟩
    have hiv'_lt : ∀ c, (iv' c).val < P.K := fun c => by
      by_cases h : c.val < (s p).arity P
      · simp only [iv', h, ↓reduceDIte]; exact (hij ⟨c.val, h⟩).1
      · simp only [iv', h, ↓reduceDIte]; have := P.two_le_K; omega
    have hjv'_lt : ∀ c, (jv' c).val < P.K := fun c => by
      by_cases h : c.val < (s p).arity P
      · simp only [jv', h, ↓reduceDIte]; exact (hij ⟨c.val, h⟩).2.1
      · simp only [jv', h, ↓reduceDIte]; have := P.two_le_K; omega
    have hd_eq : d = wTuple H.grid p iv' jv' := by
      funext c
      simp only [wTuple, iv', jv', c.isLt, ↓reduceDIte]
      exact (hij c).2.2
    rw [hd_eq, ← wTuple_const] at heq
    have hconst_cmp : ∀ (a : Fin N_hom) (v : Fin P.K → Fin N_hom),
        P.K ≤ a.val → (∀ c, (v c).val < P.K) →
        ∀ (a' : Fin N_hom), P.K ≤ a'.val →
        SameOrderType (appendK (fun _ : Fin P.K => a) v) (appendK (fun _ : Fin P.K => a') v) := by
      intro a v ha hv a' ha'
      refine sameOrderType_appendK (fun _ _ => by simp) (sameOrderType_refl v)
        (fun _ t => by
          have := hv t
          rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; omega)
        (fun s _ => by
          have := hv s
          rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]; omega)
    let a0 : Fin N_hom := midEmb ⟨0, by omega⟩
    let a1 : Fin N_hom := midEmb ⟨1, by omega⟩
    have heq0 : (s p).EqRep P G k (wTuple H.grid p (fun _ => a0) (fun _ => a0))
        (wTuple H.grid p iv' jv') :=
      (H.hom_eq p _ _ _ _ _ _ _ _
        (hconst_cmp i iv' hi hiv'_lt a0 (hmidEmb_in _).1)
        (hconst_cmp j jv' hj hjv'_lt a0 (hmidEmb_in _).1)).mp heq
    have heq1 : (s p).EqRep P G k (wTuple H.grid p (fun _ => a1) (fun _ => a1))
        (wTuple H.grid p iv' jv') :=
      (H.hom_eq p _ _ _ _ _ _ _ _
        (hconst_cmp i iv' hi hiv'_lt a1 (hmidEmb_in _).1)
        (hconst_cmp j jv' hj hjv'_lt a1 (hmidEmb_in _).1)).mp heq
    have heq01 := eqRep_trans heq0 (eqRep_symm heq1)
    rcases heq01 with ⟨_, _, hdec⟩
    have hne01 : a0 ≠ a1 := fun h => by
      have := congrArg Fin.val (hmidEmb_inj h); simp at this
    exact H.grid.cross_disj p p a0 a1 a0 a1 hne01 hne01 hdec
  -- Helper: a valid `SemNonConst` tuple must have at least one active row or column
  have hnonConst_has_active : ∀ (p : Fin (ℓ + 1)) (iv jv : Fin P.K → Fin N_hom),
      (s p).ValidRep P G k (wTuple H.grid p iv jv) →
      SemNonConst P k ℓ s G pc p (wTuple H.grid p iv jv) →
      (∃ r, RowActive H p iv jv r) ∨ (∃ q, ColActive H p iv jv q) := by
    intro p iv jv hvalid hnc
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hnoR, hnoC⟩
    obtain ⟨iv', hotpI, hlowI⟩ := exists_pack_low (by omega) iv
    obtain ⟨jv', hotpJ, hlowJ⟩ := exists_pack_low (by omega) jv
    have heq1 := slide_rows H p iv iv' jv hvalid hotpI (fun c hc => absurd hc (hnoR _))
    have hnoC' : ∀ q, ¬ ColActive H p iv' jv q := fun q hq =>
      hnoC q ((colActive_of_sameOrderType H (by omega) p hotpI (sameOrderType_refl jv)
        (fun _ => Iff.rfl)).mpr hq)
    have heq2 := slide_cols H p iv' jv jv' heq1.2.1 hotpJ (fun c hc => absurd hc (hnoC' _))
    refine hnc ⟨wTuple H.grid p iv' jv', fun c => ?_, eqRep_trans heq1 heq2⟩
    exact ⟨iv' _, jv' _, hlowI _, hlowJ _, rfl⟩
  -- Layer extraction: `aLayer`
  have haLayer_active : ∀ (t : Fin (k_mid + 1)) (y : Fin ((s 0).arity P) → Fin n),
      (∀ c, y c ∈ pc.aLayer t c) → (s 0).ValidRep P G k y → SemNonConst P k ℓ s G pc 0 y →
      ∃ (iv jv : Fin P.K → Fin N_hom) (z : SubdivVertex F₀ L_sub) (hz : z.layer = 2 * t.val),
        y = wTuple H.grid 0 iv jv ∧
        OptRowActive H 0 iv jv (some (ι_L z (by simp [SubdivVertex.isLeft, hz]))) ∧
        OptColActive H 0 iv jv none := by
    intro t y hy hvalid hnc
    have hex : ∀ c : Fin ((s 0).arity P), ∃ z : SubdivVertex F₀ L_sub,
        ∃ hz : z.layer = 2 * t.val,
          y c = H.grid.rep 0 (ι_L z (by simp [SubdivVertex.isLeft, hz])) mid0 c := by
      intro c; exact hy c
    choose zc hzc hyc using hex
    let c0 : Fin ((s 0).arity P) := ⟨0, HostSort3.zero_lt_arity P (s 0)⟩
    let zExt (c : Fin P.K) : SubdivVertex F₀ L_sub :=
      if h : c.val < (s 0).arity P then zc ⟨c.val, h⟩ else zc c0
    have hzExt_layer : ∀ c, (zExt c).layer = 2 * t.val := fun c => by
      by_cases h : c.val < (s 0).arity P <;> simp [zExt, h, hzc]
    have hzExt_left : ∀ c, (zExt c).isLeft = true := fun c => by
      simp [SubdivVertex.isLeft, hzExt_layer c]
    let iv : Fin P.K → Fin N_hom := fun c => ι_L (zExt c) (hzExt_left c)
    let jv : Fin P.K → Fin N_hom := fun _ => mid0
    have hy_eq : y = wTuple H.grid 0 iv jv := by
      funext c
      simp only [wTuple, iv, jv, zExt, c.isLt, ↓reduceDIte]
      exact hyc c
    rw [hy_eq] at hvalid hnc
    have hnoC : ∀ q, ¬ ColActive H 0 iv jv q := not_colActive_zero H hvalid
    rcases hnonConst_has_active 0 iv jv hvalid hnc with ⟨r, hr⟩ | ⟨q, hq⟩
    · rcases hr.1 with ⟨c, rfl⟩
      refine ⟨iv, jv, zExt c, hzExt_layer c, hy_eq, ?_,
        ⟨(fun _ h => by cases h), fun q hq => absurd hq (hnoC q)⟩⟩
      refine ⟨fun α hα => ?_, fun r' hr' => ?_⟩
      · injection hα with hα; subst hα
        exact ⟨(hιL_in (zExt c) (hzExt_left c)).1, (hιL_in (zExt c) (hzExt_left c)).2, hr⟩
      · congr 1
        exact two_slot_rows hk0 hM0 (by omega) hNoCodG H 0 hvalid hr hr'
    · exact absurd hq (hnoC q)
  -- Layer extraction: `bLayer`
  have hbLayer_active : ∀ (t : Fin (k_mid + 1)) (y : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Fin n),
      (∀ c, y c ∈ pc.bLayer t c) →
      (s ⟨ℓ, Nat.lt_succ_self ℓ⟩).ValidRep P G k y →
      SemNonConst P k ℓ s G pc ⟨ℓ, Nat.lt_succ_self ℓ⟩ y →
      ∃ (iv jv : Fin P.K → Fin N_hom) (z : SubdivVertex F₀ L_sub) (hz : z.layer = 2 * t.val + 1),
        y = wTuple H.grid ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv ∧
        OptRowActive H ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv none ∧
        OptColActive H ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv (some (ι_R z (by simp [SubdivVertex.isLeft, hz]))) := by
    intro t y hy hvalid hnc
    have hex : ∀ c : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P), ∃ z : SubdivVertex F₀ L_sub,
        ∃ hz : z.layer = 2 * t.val + 1,
          y c = H.grid.rep ⟨ℓ, Nat.lt_succ_self ℓ⟩ mid0 (ι_R z (by simp [SubdivVertex.isLeft, hz])) c := by
      intro c; exact hy c
    choose zc hzc hyc using hex
    let c0 : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) := ⟨0, HostSort3.zero_lt_arity P _⟩
    let zExt (c : Fin P.K) : SubdivVertex F₀ L_sub :=
      if h : c.val < (s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P then zc ⟨c.val, h⟩ else zc c0
    have hzExt_layer : ∀ c, (zExt c).layer = 2 * t.val + 1 := fun c => by
      by_cases h : c.val < (s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P <;> simp [zExt, h, hzc]
    have hzExt_right : ∀ c, (zExt c).isLeft = false := fun c => by
      simp [SubdivVertex.isLeft, hzExt_layer c]
    let iv : Fin P.K → Fin N_hom := fun _ => mid0
    let jv : Fin P.K → Fin N_hom := fun c => ι_R (zExt c) (hzExt_right c)
    have hy_eq : y = wTuple H.grid ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv := by
      funext c
      simp only [wTuple, iv, jv, zExt, c.isLt, ↓reduceDIte]
      exact hyc c
    rw [hy_eq] at hvalid hnc
    have hnoR : ∀ r, ¬ RowActive H ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv r := not_rowActive_last H hvalid
    rcases hnonConst_has_active ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv hvalid hnc with ⟨r, hr⟩ | ⟨q, hq⟩
    · exact absurd hr (hnoR r)
    · rcases hq.1 with ⟨c, rfl⟩
      refine ⟨iv, jv, zExt c, hzExt_layer c, hy_eq,
        ⟨(fun _ h => by cases h), fun r hr => absurd hr (hnoR r)⟩, ?_⟩
      refine ⟨fun β hβ => ?_, fun q' hq' => ?_⟩
      · injection hβ with hβ; subst hβ
        exact ⟨(hιR_in (zExt c) (hzExt_right c)).1, (hιR_in (zExt c) (hzExt_right c)).2, hq⟩
      · congr 1
        exact two_slot_cols hk0 hM0 (by omega) hNoCodG H ⟨ℓ, Nat.lt_succ_self ℓ⟩ hvalid hq hq'
  -- Layer extraction: `wLayer`
  have hwLayer_active : ∀ (p : Fin (ℓ - 1)) (y : Fin ((s ⟨p.val + 1, by omega⟩).arity P) → Fin n),
      (∀ c, y c ∈ pc.wLayer p c) →
      (s ⟨p.val + 1, by omega⟩).ValidRep P G k y →
      SemNonConst P k ℓ s G pc ⟨p.val + 1, by omega⟩ y →
      ∃ (iv jv : Fin P.K → Fin N_hom)
        (optL : Option {z : SubdivVertex F₀ L_sub // z.isLeft = true})
        (optR : Option {z : SubdivVertex F₀ L_sub // z.isLeft = false}),
        y = wTuple H.grid ⟨p.val + 1, by omega⟩ iv jv ∧
        OptRowActive H ⟨p.val + 1, by omega⟩ iv jv (optL.map (fun z => ι_L z.1 z.2)) ∧
        OptColActive H ⟨p.val + 1, by omega⟩ iv jv (optR.map (fun z => ι_R z.1 z.2)) ∧
        (optL.isSome ∨ optR.isSome) ∧
        (∀ u v, optL = some u → optR = some v → F.Adj u.1 v.1) := by
    intro p y hy hvalid hnc
    have hex : ∀ c : Fin ((s ⟨p.val + 1, by omega⟩).arity P),
        ∃ uv : {z : SubdivVertex F₀ L_sub // z.isLeft = true} ×
               {z : SubdivVertex F₀ L_sub // z.isLeft = false},
          F.Adj uv.1.1 uv.2.1 ∧
          y c = H.grid.rep ⟨p.val + 1, by omega⟩ (ι_L uv.1.1 uv.1.2) (ι_R uv.2.1 uv.2.2) c := by
      intro c
      rcases hy c with ⟨u, v, hu, hv, hadj, hyc⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj, hyc⟩
    choose uv huv using hex
    let c0 : Fin ((s ⟨p.val + 1, by omega⟩).arity P) := ⟨0, HostSort3.zero_lt_arity P _⟩
    let uExt (c : Fin P.K) : {z : SubdivVertex F₀ L_sub // z.isLeft = true} :=
      if h : c.val < (s ⟨p.val + 1, by omega⟩).arity P then (uv ⟨c.val, h⟩).1 else (uv c0).1
    let vExt (c : Fin P.K) : {z : SubdivVertex F₀ L_sub // z.isLeft = false} :=
      if h : c.val < (s ⟨p.val + 1, by omega⟩).arity P then (uv ⟨c.val, h⟩).2 else (uv c0).2
    have huv_adj : ∀ c : Fin P.K, F.Adj (uExt c).1 (vExt c).1 := fun c => by
      by_cases h : c.val < (s ⟨p.val + 1, by omega⟩).arity P
      · simp only [uExt, vExt, h, ↓reduceDIte]; exact (huv ⟨c.val, h⟩).1
      · simp only [uExt, vExt, h, ↓reduceDIte]; exact (huv c0).1
    let iv : Fin P.K → Fin N_hom := fun c => ι_L (uExt c).1 (uExt c).2
    let jv : Fin P.K → Fin N_hom := fun c => ι_R (vExt c).1 (vExt c).2
    have hy_eq : y = wTuple H.grid ⟨p.val + 1, by omega⟩ iv jv := by
      funext c
      simp only [wTuple, iv, jv, uExt, vExt, c.isLt, ↓reduceDIte]
      exact (huv c).2
    rw [hy_eq] at hvalid hnc
    let optL : Option {z : SubdivVertex F₀ L_sub // z.isLeft = true} :=
      if h : ∃ c : Fin P.K, RowActive H ⟨p.val + 1, by omega⟩ iv jv (iv c) then
        some (uExt (Classical.choose h))
      else none
    let optR : Option {z : SubdivVertex F₀ L_sub // z.isLeft = false} :=
      if h : ∃ c : Fin P.K, ColActive H ⟨p.val + 1, by omega⟩ iv jv (jv c) then
        some (vExt (Classical.choose h))
      else none
    have hOptL : OptRowActive H ⟨p.val + 1, by omega⟩ iv jv (optL.map (fun z => ι_L z.1 z.2)) := by
      by_cases h : ∃ c : Fin P.K, RowActive H ⟨p.val + 1, by omega⟩ iv jv (iv c)
      · have hact_c : RowActive H ⟨p.val + 1, by omega⟩ iv jv (iv (Classical.choose h)) :=
          Classical.choose_spec h
        simp only [optL, h, ↓reduceDIte, Option.map_some]
        refine ⟨fun α hα => ?_, fun r hr => ?_⟩
        · injection hα with hα; subst hα
          exact ⟨(hιL_in _ (uExt (Classical.choose h)).2).1,
                 (hιL_in _ (uExt (Classical.choose h)).2).2, hact_c⟩
        · congr 1
          exact two_slot_rows hk0 hM0 (by omega) hNoCodG H ⟨p.val + 1, by omega⟩ hvalid hact_c hr
      · simp only [optL, h, ↓reduceDIte, Option.map_none]
        refine ⟨(fun _ h' => by cases h'), fun r hr => ?_⟩
        rcases hr.1 with ⟨c, rfl⟩
        exact absurd ⟨c, hr⟩ h
    have hOptR : OptColActive H ⟨p.val + 1, by omega⟩ iv jv (optR.map (fun z => ι_R z.1 z.2)) := by
      by_cases h : ∃ c : Fin P.K, ColActive H ⟨p.val + 1, by omega⟩ iv jv (jv c)
      · have hact_c : ColActive H ⟨p.val + 1, by omega⟩ iv jv (jv (Classical.choose h)) :=
          Classical.choose_spec h
        simp only [optR, h, ↓reduceDIte, Option.map_some]
        refine ⟨fun β hβ => ?_, fun q hq => ?_⟩
        · injection hβ with hβ; subst hβ
          exact ⟨(hιR_in _ (vExt (Classical.choose h)).2).1,
                 (hιR_in _ (vExt (Classical.choose h)).2).2, hact_c⟩
        · congr 1
          exact two_slot_cols hk0 hM0 (by omega) hNoCodG H ⟨p.val + 1, by omega⟩ hvalid hact_c hq
      · simp only [optR, h, ↓reduceDIte, Option.map_none]
        refine ⟨(fun _ h' => by cases h'), fun q hq => ?_⟩
        rcases hq.1 with ⟨c, rfl⟩
        exact absurd ⟨c, hq⟩ h
    have hne : optL.isSome ∨ optR.isSome := by
      rcases hnonConst_has_active ⟨p.val + 1, by omega⟩ iv jv hvalid hnc with ⟨r, hr⟩ | ⟨q, hq⟩
      · left; rcases hr.1 with ⟨c, rfl⟩
        have h : ∃ c, RowActive H ⟨p.val + 1, by omega⟩ iv jv (iv c) := ⟨c, hr⟩
        simp [optL, h]
      · right; rcases hq.1 with ⟨c, rfl⟩
        have h : ∃ c, ColActive H ⟨p.val + 1, by omega⟩ iv jv (jv c) := ⟨c, hq⟩
        simp [optR, h]
    have hcross : ∀ u v, optL = some u → optR = some v → F.Adj u.1 v.1 := by
      intro u v hu hv
      have hactL : RowActive H ⟨p.val + 1, by omega⟩ iv jv (ι_L u.1 u.2) :=
        (hOptL.1 _ (by rw [hu]; rfl)).2.2
      have hactR : ColActive H ⟨p.val + 1, by omega⟩ iv jv (ι_R v.1 v.2) :=
        (hOptR.1 _ (by rw [hv]; rfl)).2.2
      obtain ⟨c, hci, hcj⟩ :=
        two_slot_cross hk0 hM0 (by omega) (by omega) hNoCodG H ⟨p.val + 1, by omega⟩ hvalid hactL hactR
      have hu_eq : (uExt c).1 = u.1 := hιL_inj _ (uExt c).2 _ u.2 hci
      have hv_eq : (vExt c).1 = v.1 := hιR_inj _ (vExt c).2 _ v.2 hcj
      rw [← hu_eq, ← hv_eq]
      exact huv_adj c
    exact ⟨iv, jv, optL, optR, hy_eq, hOptL, hOptR, hne, hcross⟩
  -- `SemPsiStep` yields a walk in `F` of length `≤ 2 * k_mid - 1`
  have hpsi_walk : ∀ {c0 : Fin ((s 0).arity P) → Fin n}
      {cL : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Fin n}
      {iv0 jv0 ivL jvL : Fin P.K → Fin N_hom}
      {zL zR : SubdivVertex F₀ L_sub} (hzL : zL.isLeft = true) (hzR : zR.isLeft = false),
      c0 = wTuple H.grid 0 iv0 jv0 →
      cL = wTuple H.grid ⟨ℓ, Nat.lt_succ_self ℓ⟩ ivL jvL →
      OptRowActive H 0 iv0 jv0 (some (ι_L zL hzL)) →
      OptColActive H 0 iv0 jv0 none →
      OptRowActive H ⟨ℓ, Nat.lt_succ_self ℓ⟩ ivL jvL none →
      OptColActive H ⟨ℓ, Nat.lt_succ_self ℓ⟩ ivL jvL (some (ι_R zR hzR)) →
      SemPsiStep P k ℓ hℓ s G pc c0 cL →
      ∃ w : F.Walk zL zR, w.length ≤ 2 * k_mid - 1 := by
    intro c0 cL iv0 jv0 ivL jvL zL zR hzL hzR hc0 hcL hR0 hC0 hRL hCL hpsi
    rcases hpsi with ⟨mid, hmid_props, hadj0, hadj_mid, hadjL⟩
    have hmid_valid : ∀ p : Fin (ℓ - 1), (s ⟨p.val + 1, by omega⟩).ValidRep P G k (mid p) := by
      intro p
      by_cases hp0 : p.val = 0
      · have hp : p = ⟨0, by omega⟩ := Fin.ext hp0
        rw [hp]; exact hadj0.2.1
      · let q : Fin (ℓ - 2) := ⟨p.val - 1, by omega⟩
        have hq := hadj_mid q
        have hidx : (⟨q.val + 1, by omega⟩ : Fin (ℓ - 1)) = p := Fin.ext (by simp [q]; omega)
        have hidx2 : (⟨q.val + 2, by omega⟩ : Fin (ℓ + 1)) = ⟨p.val + 1, by omega⟩ :=
          Fin.ext (by simp [q]; omega)
        have h2 := hq.2.1
        clear hq
        revert h2
        have : ∀ (a b : Fin (ℓ - 1)) (h : a = b) (ha : a.val + 1 < ℓ + 1) (hb : b.val + 1 < ℓ + 1),
            (s ⟨a.val + 1, ha⟩).ValidRep P G k (mid a) → (s ⟨b.val + 1, hb⟩).ValidRep P G k (mid b) := by
          rintro a _ rfl _ _; exact id
        exact this ⟨q.val + 1, by omega⟩ p hidx (by simp [q]; omega) (by omega)
    -- Extract grid representations and optional active vertices at all levels `0 .. ℓ`
    have hmid_ext : ∀ p : Fin (ℓ - 1),
        ∃ (iv jv : Fin P.K → Fin N_hom)
          (optL : Option {z : SubdivVertex F₀ L_sub // z.isLeft = true})
          (optR : Option {z : SubdivVertex F₀ L_sub // z.isLeft = false}),
          mid p = wTuple H.grid ⟨p.val + 1, by omega⟩ iv jv ∧
          OptRowActive H ⟨p.val + 1, by omega⟩ iv jv (optL.map (fun z => ι_L z.1 z.2)) ∧
          OptColActive H ⟨p.val + 1, by omega⟩ iv jv (optR.map (fun z => ι_R z.1 z.2)) ∧
          (optL.isSome ∨ optR.isSome) ∧
          (∀ u v, optL = some u → optR = some v → F.Adj u.1 v.1) := fun p =>
      hwLayer_active p (mid p) (hmid_props p).1 (hmid_valid p) (hmid_props p).2
    choose ivM jvM optLM optRM hM_eq hM_R hM_C hM_ne hM_adj using hmid_ext
    -- Uniform level indexing `p : Fin (ℓ + 1)`
    let ivAll (p : Fin (ℓ + 1)) : Fin P.K → Fin N_hom :=
      if hp0 : p.val = 0 then iv0
      else if hpL : p.val = ℓ then ivL
      else ivM ⟨p.val - 1, by omega⟩
    let jvAll (p : Fin (ℓ + 1)) : Fin P.K → Fin N_hom :=
      if hp0 : p.val = 0 then jv0
      else if hpL : p.val = ℓ then jvL
      else jvM ⟨p.val - 1, by omega⟩
    let optLAll (p : Fin (ℓ + 1)) : Option {z : SubdivVertex F₀ L_sub // z.isLeft = true} :=
      if hp0 : p.val = 0 then some ⟨zL, hzL⟩
      else if hpL : p.val = ℓ then none
      else optLM ⟨p.val - 1, by omega⟩
    let optRAll (p : Fin (ℓ + 1)) : Option {z : SubdivVertex F₀ L_sub // z.isLeft = false} :=
      if hp0 : p.val = 0 then none
      else if hpL : p.val = ℓ then some ⟨zR, hzR⟩
      else optRM ⟨p.val - 1, by omega⟩
    have htrR : ∀ (a b : Fin (ℓ + 1)), a = b → ∀ iv jv opt,
        OptRowActive H a iv jv opt → OptRowActive H b iv jv opt := by
      rintro a _ rfl _ _ _; exact id
    have htrC : ∀ (a b : Fin (ℓ + 1)), a = b → ∀ iv jv opt,
        OptColActive H a iv jv opt → OptColActive H b iv jv opt := by
      rintro a _ rfl _ _ _; exact id
    have hAll_R : ∀ p : Fin (ℓ + 1),
        OptRowActive H p (ivAll p) (jvAll p) ((optLAll p).map (fun z => ι_L z.1 z.2)) := by
      intro p
      by_cases hp0 : p.val = 0
      · have hp : p = 0 := Fin.ext hp0; subst hp; simpa [ivAll, jvAll, optLAll] using hR0
      · by_cases hpL : p.val = ℓ
        · have hp : p = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext hpL; subst hp
          have hne0 : ¬ (ℓ = 0) := by omega
          simpa [ivAll, jvAll, optLAll, hne0] using hRL
        · simp only [ivAll, jvAll, optLAll, hp0, hpL, ↓reduceDIte]
          have hpeq : (⟨(⟨p.val - 1, by omega⟩ : Fin (ℓ - 1)).val + 1, by omega⟩ : Fin (ℓ + 1)) = p :=
            Fin.ext (by dsimp; omega)
          exact htrR _ p hpeq _ _ _ (hM_R ⟨p.val - 1, by omega⟩)
    have hAll_C : ∀ p : Fin (ℓ + 1),
        OptColActive H p (ivAll p) (jvAll p) ((optRAll p).map (fun z => ι_R z.1 z.2)) := by
      intro p
      by_cases hp0 : p.val = 0
      · have hp : p = 0 := Fin.ext hp0; subst hp; simpa [ivAll, jvAll, optRAll] using hC0
      · by_cases hpL : p.val = ℓ
        · have hp : p = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext hpL; subst hp
          have hne0 : ¬ (ℓ = 0) := by omega
          simpa [ivAll, jvAll, optRAll, hne0] using hCL
        · simp only [ivAll, jvAll, optRAll, hp0, hpL, ↓reduceDIte]
          have hpeq : (⟨(⟨p.val - 1, by omega⟩ : Fin (ℓ - 1)).val + 1, by omega⟩ : Fin (ℓ + 1)) = p :=
            Fin.ext (by dsimp; omega)
          exact htrC _ p hpeq _ _ _ (hM_C ⟨p.val - 1, by omega⟩)
    have hAll_ne : ∀ p : Fin (ℓ + 1),
        ((optLAll p).map (fun z => ι_L z.1 z.2)).isSome ∨
        ((optRAll p).map (fun z => ι_R z.1 z.2)).isSome := by
      intro p
      by_cases hp0 : p.val = 0
      · left; dsimp only [optLAll]; split_ifs; rfl
      · by_cases hpL : p.val = ℓ
        · right; dsimp only [optRAll]; split_ifs; rfl
        · simp only [optLAll, optRAll, hp0, hpL, ↓reduceDIte, Option.isSome_map]
          exact hM_ne ⟨p.val - 1, by omega⟩
    have hAll_adj : ∀ p : Fin ℓ,
        (s p.castSucc).AdjRep P G k (s p.succ)
          (wTuple H.grid p.castSucc (ivAll p.castSucc) (jvAll p.castSucc))
          (wTuple H.grid p.succ (ivAll p.succ) (jvAll p.succ)) := by
      rintro ⟨pv, hplt⟩
      by_cases hp0 : pv = 0
      · subst hp0
        have h1_0 : ¬ (1 = 0) := by omega
        have h1_L : ¬ (1 = ℓ) := by omega
        have hcs : (⟨0, hplt⟩ : Fin ℓ).castSucc = 0 := rfl
        have hsc : (⟨0, hplt⟩ : Fin ℓ).succ = ⟨1, by omega⟩ := rfl
        rw [hcs, hsc]
        simp only [ivAll, jvAll, Fin.val_zero, h1_0, h1_L, ↓reduceDIte]
        rw [← hc0, ← hM_eq ⟨0, by omega⟩]
        exact hadj0
      · by_cases hpL : pv = ℓ - 1
        · subst hpL
          have h1 : ¬ ((ℓ - 2) + 1 = 0) := by omega
          have h2 : ¬ ((ℓ - 2) + 1 = ℓ) := by omega
          have h3 : ¬ (ℓ = 0) := by omega
          have hsc : (⟨ℓ - 1, hplt⟩ : Fin ℓ).succ = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by dsimp; omega)
          have hcs : (⟨ℓ - 1, hplt⟩ : Fin ℓ).castSucc = ⟨(ℓ - 2) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hcs, hsc]
          simp only [ivAll, jvAll, h1, h2, h3, ↓reduceDIte]
          have hsub : (⟨(ℓ - 2) + 1 - 1, by omega⟩ : Fin (ℓ - 1)) = ⟨ℓ - 2, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel (ℓ - 2) 1)
          have heqM : mid ⟨ℓ - 2, by omega⟩ =
              wTuple H.grid ⟨(ℓ - 2) + 1, by omega⟩ (ivM ⟨ℓ - 2, by omega⟩) (jvM ⟨ℓ - 2, by omega⟩) :=
            hM_eq ⟨ℓ - 2, by omega⟩
          rw [hsub, ← heqM, ← hcL]
          exact hadjL
        · let q : Fin (ℓ - 2) := ⟨pv - 1, by omega⟩
          have hcs : (⟨pv, hplt⟩ : Fin ℓ).castSucc = ⟨q.val + 1, by omega⟩ := Fin.ext (by simp [q]; omega)
          have hsc : (⟨pv, hplt⟩ : Fin ℓ).succ = ⟨q.val + 2, by omega⟩ := Fin.ext (by simp [q]; omega)
          rw [hcs, hsc]
          have h1a : ¬ (q.val + 1 = 0) := by omega
          have h1b : ¬ (q.val + 1 = ℓ) := by omega
          have h2a : ¬ (q.val + 2 = 0) := by omega
          have h2b : ¬ (q.val + 2 = ℓ) := by omega
          simp only [ivAll, jvAll, h1a, h1b, h2a, h2b, ↓reduceDIte]
          have hsub1 : (⟨q.val + 1 - 1, by omega⟩ : Fin (ℓ - 1)) = ⟨q.val, by omega⟩ :=
            Fin.ext (Nat.add_sub_cancel q.val 1)
          have hsub2 : (⟨q.val + 2 - 1, by omega⟩ : Fin (ℓ - 1)) = ⟨q.val + 1, by omega⟩ :=
            Fin.ext (by show q.val + 2 - 1 = q.val + 1; omega)
          rw [hsub1, hsub2, ← hM_eq ⟨q.val, by omega⟩, ← hM_eq ⟨q.val + 1, by omega⟩]
          exact hadj_mid q
    -- Active vertex membership predicate at each level `p : Fin (ℓ + 1)`
    let inActive (p : Fin (ℓ + 1)) (z : SubdivVertex F₀ L_sub) : Prop :=
      (∃ hz, optLAll p = some ⟨z, hz⟩) ∨ (∃ hz, optRAll p = some ⟨z, hz⟩)
    -- Apply `(IC)` at every step `p : Fin ℓ` to extract a shared active vertex `vStep p`
    have hstep_shared : ∀ p : Fin ℓ, ∃ z : SubdivVertex F₀ L_sub,
        inActive p.castSucc z ∧ inActive p.succ z := by
      intro p
      by_contra hno
      push Not at hno
      refine index_conservation hk1 hk2 (by omega) hG H p
        (ivAll p.castSucc) (jvAll p.castSucc) (ivAll p.succ) (jvAll p.succ) (hAll_adj p)
        ((optLAll p.castSucc).map (fun z => ι_L z.1 z.2))
        ((optRAll p.castSucc).map (fun z => ι_R z.1 z.2))
        ((optLAll p.succ).map (fun z => ι_L z.1 z.2))
        ((optRAll p.succ).map (fun z => ι_R z.1 z.2))
        (hAll_R p.castSucc) (hAll_C p.castSucc) (hAll_R p.succ) (hAll_C p.succ)
        (hAll_ne p.castSucc) (hAll_ne p.succ) ?_ ?_
      · intro α₁ α₂ h1 h2 heq
        rcases Option.map_eq_some_iff.mp h1 with ⟨⟨u₁, hu₁⟩, hopt1, rfl⟩
        rcases Option.map_eq_some_iff.mp h2 with ⟨⟨u₂, hu₂⟩, hopt2, hα⟩
        have hu_eq : u₁ = u₂ := hιL_inj u₁ hu₁ u₂ hu₂ (heq.trans hα.symm)
        subst hu_eq
        exact hno u₁ (Or.inl ⟨hu₁, hopt1⟩) (Or.inl ⟨hu₂, hopt2⟩)
      · intro β₁ β₂ h1 h2 heq
        rcases Option.map_eq_some_iff.mp h1 with ⟨⟨v₁, hv₁⟩, hopt1, rfl⟩
        rcases Option.map_eq_some_iff.mp h2 with ⟨⟨v₂, hv₂⟩, hopt2, hβ⟩
        have hv_eq : v₁ = v₂ := hιR_inj v₁ hv₁ v₂ hv₂ (heq.trans hβ.symm)
        subst hv_eq
        exact hno v₁ (Or.inr ⟨hv₁, hopt1⟩) (Or.inr ⟨hv₂, hopt2⟩)
    choose vStep hvStep using hstep_shared
    have hvStep0 : vStep ⟨0, by omega⟩ = zL := by
      rcases (hvStep ⟨0, by omega⟩).1 with ⟨_, h⟩ | ⟨_, h⟩
      · simp only [Fin.castSucc_mk, optLAll, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
        exact h.symm
      · simp [optRAll] at h
    have hvStepL : vStep ⟨ℓ - 1, by omega⟩ = zR := by
      have hsc : (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by dsimp; omega)
      have h2 := (hvStep ⟨ℓ - 1, by omega⟩).2
      rw [hsc] at h2
      have hne0 : ¬ (ℓ = 0) := by omega
      rcases h2 with ⟨_, h⟩ | ⟨_, h⟩
      · simp [optLAll, hne0] at h
      · simp only [optRAll, hne0, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
        exact h.symm
    -- Each internal level `p : Fin (ℓ - 1)` has diameter `≤ 1` on `inActive ⟨p.val + 1, _⟩`
    have hdiam1 : ∀ (p : Fin (ℓ - 1)) (x y : SubdivVertex F₀ L_sub),
        inActive ⟨p.val + 1, by omega⟩ x → inActive ⟨p.val + 1, by omega⟩ y →
        x = y ∨ F.Adj x y := by
      intro p x y hx hy
      have hne0 : ¬ (p.val + 1 = 0) := by omega
      have hneL : ¬ (p.val + 1 = ℓ) := by omega
      have hsub : (⟨p.val + 1 - 1, by omega⟩ : Fin (ℓ - 1)) = p :=
        Fin.ext (Nat.add_sub_cancel p.val 1)
      simp only [inActive, optLAll, optRAll, hne0, hneL, ↓reduceDIte, hsub] at hx hy
      rcases hx with ⟨hxL, hoptx⟩ | ⟨hxR, hoptx⟩ <;> rcases hy with ⟨hyL, hopty⟩ | ⟨hyR, hopty⟩
      · left; have := hoptx.symm.trans hopty; injection this with h; exact congrArg Subtype.val h
      · right; exact hM_adj p ⟨x, hxL⟩ ⟨y, hyR⟩ hoptx hopty
      · right; exact F.symm.symm _ _ (hM_adj p ⟨y, hyL⟩ ⟨x, hxR⟩ hopty hoptx)
      · left; have := hoptx.symm.trans hopty; injection this with h; exact congrArg Subtype.val h
    -- Build walk of length `≤ t` from `vStep 0` to `vStep t` by induction on `t`
    have hwalk_upto : ∀ t : ℕ, (ht : t < ℓ) →
        ∃ w : F.Walk (vStep ⟨0, by omega⟩) (vStep ⟨t, ht⟩), w.length ≤ t := by
      intro t
      induction t with
      | zero => intro _; exact ⟨SimpleGraph.Walk.nil, le_rfl⟩
      | succ t ih =>
        intro ht
        obtain ⟨w, hw⟩ := ih (by omega)
        have hx : inActive ⟨t + 1, by omega⟩ (vStep ⟨t, by omega⟩) := (hvStep ⟨t, by omega⟩).2
        have hy : inActive ⟨t + 1, by omega⟩ (vStep ⟨t + 1, ht⟩) := (hvStep ⟨t + 1, ht⟩).1
        rcases hdiam1 ⟨t, by omega⟩ _ _ hx hy with heq | hadj
        · exact ⟨w.copy rfl heq, by simp; omega⟩
        · exact ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), by simp; omega⟩
    obtain ⟨w0, hw0⟩ := hwalk_upto (ℓ - 1) (by omega)
    let w : F.Walk zL zR := w0.copy hvStep0 hvStepL
    have hw_len : w.length ≤ ℓ - 1 := by simpa [w] using hw0
    have hw_odd : Odd w.length := subdivGraph_walk_odd_of_opposite F₀ k_mid hk_mid hzL hzR w
    rcases hw_odd with ⟨r, hr⟩
    exact ⟨w, by omega⟩
  -- Forward direction: every oriented edge of `F₀` satisfies `SemEtaDir`
  have hforward_dir : ∀ e : OrientedEdge F₀,
      SemEtaDir P k ℓ hℓ s G pc
        (H.x (ι_L (.orig (Fin.castAdd 2 e.val.1)) (horig_left _)))
        (H.x (ι_L (.orig (Fin.castAdd 2 e.val.2)) (horig_left _))) := by
    intro e
    obtain ⟨z, hz0, hzL, hzSub, hzAdj⟩ := subdivGraph_forward_chain F₀ k_mid hk_mid e
    have hz_layer_even : ∀ t : Fin (k_mid + 1), (z ⟨2 * t.val, by omega⟩).layer = 2 * t.val := by
      intro t
      by_cases ht : t.val = 0
      · have h0 : (⟨2 * t.val, by omega⟩ : Fin (L_sub + 1)) = 0 := Fin.ext (by simp [ht])
        rw [h0, hz0]; simp [SubdivVertex.layer, ht]
      · have hsub := hzSub ⟨2 * t.val - 1, by omega⟩
        have hidx : (⟨(⟨2 * t.val - 1, by omega⟩ : Fin (L_sub - 1)).val + 1, by omega⟩ : Fin (L_sub + 1)) =
            ⟨2 * t.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [← hidx, hsub]; simp [SubdivVertex.layer]; omega
    have hz_layer_odd : ∀ t : Fin (k_mid + 1), (z ⟨2 * t.val + 1, by omega⟩).layer = 2 * t.val + 1 := by
      intro t
      have hsub := hzSub ⟨2 * t.val, by omega⟩
      have hidx : (⟨(⟨2 * t.val, by omega⟩ : Fin (L_sub - 1)).val + 1, by omega⟩ : Fin (L_sub + 1)) =
          ⟨2 * t.val + 1, by omega⟩ := Fin.ext rfl
      rw [← hidx, hsub]; simp [SubdivVertex.layer]
    have hz_even_left : ∀ t : Fin (k_mid + 2), (z ⟨2 * t.val, by omega⟩).isLeft = true := by
      intro t
      by_cases ht : t.val = k_mid + 1
      · have hL' : (⟨2 * t.val, by omega⟩ : Fin (L_sub + 1)) = ⟨L_sub, by omega⟩ :=
          Fin.ext (by dsimp [L_sub]; omega)
        rw [hL', hzL]; rfl
      · have hl := hz_layer_even ⟨t.val, by omega⟩
        simp [SubdivVertex.isLeft, hl]
    have hz_odd_right : ∀ t : Fin (k_mid + 1), (z ⟨2 * t.val + 1, by omega⟩).isLeft = false := by
      intro t
      have hl := hz_layer_odd t
      simp [SubdivVertex.isLeft, hl]
    let a : Fin (k_mid + 2) → Fin ((s 0).arity P) → Fin n := fun t =>
      H.grid.rep 0 (ι_L (z ⟨2 * t.val, by omega⟩) (hz_even_left t)) mid0
    let b : Fin (k_mid + 1) → Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Fin n := fun t =>
      H.grid.rep ⟨ℓ, Nat.lt_succ_self ℓ⟩ mid0 (ι_R (z ⟨2 * t.val + 1, by omega⟩) (hz_odd_right t))
    -- Helper: `SemPsiStep` for any adjacent pair `(u_L, v_R)` in `F`
    have hpsi_of_adj : ∀ (uL vR : SubdivVertex F₀ L_sub) (huL : uL.isLeft = true) (hvR : vR.isLeft = false),
        F.Adj uL vR →
        SemPsiStep P k ℓ hℓ s G pc (H.grid.rep 0 (ι_L uL huL) mid0)
          (H.grid.rep ⟨ℓ, Nat.lt_succ_self ℓ⟩ mid0 (ι_R vR hvR)) := by
      intro uL vR huL hvR hadj
      let mid : (p : Fin (ℓ - 1)) → Fin ((s ⟨p.val + 1, by omega⟩).arity P) → Fin n := fun p =>
        H.grid.rep ⟨p.val + 1, by omega⟩ (ι_L uL huL) (ι_R vR hvR)
      refine ⟨mid, fun p => ⟨fun c => ⟨uL, vR, huL, hvR, hadj, rfl⟩,
        hgenuine_nonConst _ _ _ (hιL_in uL huL).1 (hιR_in vR hvR).1⟩, ?_, ?_, ?_⟩
      · rw [H.grid.left_indep (ι_L uL huL) mid0 (ι_R vR hvR)]
        exact H.grid.step_adj ⟨0, by omega⟩ (ι_L uL huL) (ι_R vR hvR)
      · intro p
        exact H.grid.step_adj ⟨p.val + 1, by omega⟩ (ι_L uL huL) (ι_R vR hvR)
      · rw [H.grid.right_indep mid0 (ι_L uL huL) (ι_R vR hvR)]
        have hstep := H.grid.step_adj ⟨ℓ - 1, by omega⟩ (ι_L uL huL) (ι_R vR hvR)
        have hcs : (⟨ℓ - 1, by omega⟩ : Fin ℓ).castSucc = ⟨(ℓ - 2) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hsc : (⟨ℓ - 1, by omega⟩ : Fin ℓ).succ = ⟨ℓ, Nat.lt_succ_self ℓ⟩ :=
          Fin.ext (by dsimp; omega)
        have hmid_eq : mid ⟨ℓ - 2, by omega⟩ =
            H.grid.rep ⟨(ℓ - 2) + 1, by omega⟩ (ι_L uL huL) (ι_R vR hvR) := rfl
        rw [hmid_eq]
        have htr : ∀ (a₁ b₁ a₂ b₂ : Fin (ℓ + 1)), a₁ = a₂ → b₁ = b₂ →
            (s a₁).AdjRep P G k (s b₁) (H.grid.rep a₁ (ι_L uL huL) (ι_R vR hvR))
              (H.grid.rep b₁ (ι_L uL huL) (ι_R vR hvR)) →
            (s a₂).AdjRep P G k (s b₂) (H.grid.rep a₂ (ι_L uL huL) (ι_R vR hvR))
              (H.grid.rep b₂ (ι_L uL huL) (ι_R vR hvR)) := by
          rintro a b _ _ rfl rfl; exact id
        exact htr _ _ _ _ hcs hsc hstep
    -- Helper: `SemBindL` for genuine `orig v`
    have hbind_orig : ∀ (v : Fin (m + 2)),
        SemBindL P ℓ s G pc (H.x (ι_L (.orig v) (horig_left v)))
          (H.grid.rep 0 (ι_L (.orig v) (horig_left v)) mid0) := by
      intro v
      refine ⟨⟨v, rfl⟩, (H.x_bind_self _ _ _).mpr rfl, ?_⟩
      rintro _ ⟨v', rfl⟩ hbm
      have heq := (H.x_bind_self _ _ _).mp hbm
      rw [heq]
    have ha0 : a 0 = H.grid.rep 0 (ι_L (.orig (Fin.castAdd 2 e.val.1)) (horig_left _)) mid0 := by
      dsimp only [a]
      exact congrArg (fun i => H.grid.rep 0 i mid0)
        (hιL_eq _ _ (hz_even_left 0) (horig_left _) hz0)
    have haL : a ⟨k_mid + 1, by omega⟩ =
        H.grid.rep 0 (ι_L (.orig (Fin.castAdd 2 e.val.2)) (horig_left _)) mid0 := by
      dsimp only [a]
      have hidx : (⟨2 * (k_mid + 1), by omega⟩ : Fin (L_sub + 1)) = ⟨L_sub, by omega⟩ :=
        Fin.ext (by dsimp [L_sub]; omega)
      exact congrArg (fun i => H.grid.rep 0 i mid0)
        (hιL_eq _ _ (hz_even_left ⟨k_mid + 1, by omega⟩) (horig_left _) (by rw [hidx, hzL]))
    refine ⟨a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha0]; exact hbind_orig _
    · rw [haL]; exact hbind_orig _
    · intro t
      refine ⟨fun c => ⟨z ⟨2 * t.val, by omega⟩, hz_layer_even t, rfl⟩,
        hgenuine_nonConst 0 _ _ (hιL_in _ (hz_even_left t.castSucc)).1 hmid0_in.1⟩
    · intro c
      rw [haL]
      exact ⟨.orig (Fin.castAdd 2 e.val.2), rfl, rfl⟩
    · rw [haL]; exact hgenuine_nonConst 0 _ _ (hιL_in _ (horig_left _)).1 hmid0_in.1
    · intro t
      refine ⟨fun c => ⟨z ⟨2 * t.val + 1, by omega⟩, hz_layer_odd t, rfl⟩,
        hgenuine_nonConst ⟨ℓ, Nat.lt_succ_self ℓ⟩ _ _ hmid0_in.1 (hιR_in _ (hz_odd_right t)).1, ?_, ?_⟩
      · exact hpsi_of_adj _ _ (hz_even_left t.castSucc) (hz_odd_right t) (hzAdj ⟨2 * t.val, by omega⟩)
      · have hadj_rev : F.Adj (z ⟨2 * t.val + 1, by omega⟩) (z ⟨2 * (t.val + 1), by omega⟩) := by
          have := hzAdj ⟨2 * t.val + 1, by omega⟩
          have hsc : (⟨2 * t.val + 1, by omega⟩ : Fin L_sub).succ =
              ⟨2 * (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [hsc] at this
        exact hpsi_of_adj _ _ (hz_even_left t.succ) (hz_odd_right t) (F.symm.symm _ _ hadj_rev)
  -- Backward direction: `SemEtaDir` implies oriented edge `(u, v)` of `F₀`
  have hbackward_dir : ∀ (u v : Fin m),
      SemEtaDir P k ℓ hℓ s G pc
        (H.x (ι_L (.orig (Fin.castAdd 2 u)) (horig_left _)))
        (H.x (ι_L (.orig (Fin.castAdd 2 v)) (horig_left _))) →
      u < v ∧ F₀.Adj u v := by
    intro u v hdir
    rcases hdir with ⟨a, b, hbind0, hbindL, ha_mid, ha_end_mem, ha_end_nc, hb_all⟩
    have ha_ext : ∀ t : Fin (k_mid + 1),
        ∃ (iv jv : Fin P.K → Fin N_hom) (z : SubdivVertex F₀ L_sub) (hz : z.layer = 2 * t.val),
          a t.castSucc = wTuple H.grid 0 iv jv ∧
          OptRowActive H 0 iv jv (some (ι_L z (by simp [SubdivVertex.isLeft, hz]))) ∧
          OptColActive H 0 iv jv none := by
      intro t
      have hval : (s 0).ValidRep P G k (a t.castSucc) := (hb_all t).2.2.1.choose_spec.2.1.1
      exact haLayer_active t (a t.castSucc) (ha_mid t).1 hval (ha_mid t).2
    choose ivA jvA zA hzA ha_eq hRA hCA using ha_ext
    have ha_end_val : (s 0).ValidRep P G k (a ⟨k_mid + 1, by omega⟩) := by
      have hpsi := (hb_all ⟨k_mid, by omega⟩).2.2.2
      have hsc : (⟨k_mid, by omega⟩ : Fin (k_mid + 1)).succ = ⟨k_mid + 1, by omega⟩ :=
        Fin.ext rfl
      rw [hsc] at hpsi
      exact hpsi.choose_spec.2.1.1
    obtain ⟨ivE, jvE, zE, hzE, haE_eq, hRE, hCE⟩ :=
      haLayer_active 0 (a ⟨k_mid + 1, by omega⟩) ha_end_mem ha_end_val ha_end_nc
    have hb_ext : ∀ t : Fin (k_mid + 1),
        ∃ (iv jv : Fin P.K → Fin N_hom) (z : SubdivVertex F₀ L_sub) (hz : z.layer = 2 * t.val + 1),
          b t = wTuple H.grid ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv ∧
          OptRowActive H ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv none ∧
          OptColActive H ⟨ℓ, Nat.lt_succ_self ℓ⟩ iv jv (some (ι_R z (by simp [SubdivVertex.isLeft, hz]))) := by
      intro t
      have hval : (s ⟨ℓ, Nat.lt_succ_self ℓ⟩).ValidRep P G k (b t) :=
        (hb_all t).2.2.1.choose_spec.2.2.2.2.1
      exact hbLayer_active t (b t) (hb_all t).1 hval (hb_all t).2.1
    choose ivB jvB zB hzB hb_eq hRB hCB using hb_ext
    -- Pin `zA 0 = .orig (castAdd 2 u)` and `zE = .orig (castAdd 2 v)` via `(BL)`
    have hpin : ∀ (w : Fin m) (y : Fin ((s 0).arity P) → Fin n) (iv jv : Fin P.K → Fin N_hom)
        (z : SubdivVertex F₀ L_sub) (hz : z.layer = 0),
        y = wTuple H.grid 0 iv jv →
        (s 0).ValidRep P G k y →
        OptRowActive H 0 iv jv (some (ι_L z (by simp [SubdivVertex.isLeft, hz]))) →
        SemBindL P ℓ s G pc (H.x (ι_L (.orig (Fin.castAdd 2 w)) (horig_left _))) y →
        z = .orig (Fin.castAdd 2 w) := by
      intro w y iv jv z hz hy hval hopt hbl
      -- Pick a distinct vertex `w' : Fin (m + 2)` (`m + 2 ≥ 2`)
      let w0 : Fin (m + 2) := Fin.castAdd 2 w
      let w' : Fin (m + 2) := ⟨m, by omega⟩
      have hw'_ne : w' ≠ w0 := fun h => by
        have := congrArg Fin.val h; simp only [w', w0, Fin.val_castAdd] at this
        have := w.isLt; omega
      have hidx_ne : ι_L (.orig w') (horig_left w') ≠ ι_L (.orig w0) (horig_left w0) :=
        fun h => hw'_ne (SubdivVertex.orig.inj (hιL_inj _ (horig_left w') _ (horig_left w0) h))
      have huniq' : ¬ (s 0).BindMem P G (H.x (ι_L (.orig w') (horig_left w'))) (wTuple H.grid 0 iv jv) := by
        intro hbm
        have hx_eq := hbl.2.2 _ ⟨w', rfl⟩ (hy ▸ hbm)
        exact hidx_ne (H.x_inj hx_eq)
      have hzL : z.isLeft = true := by simp [SubdivVertex.isLeft, hz]
      have hα_eq := bind_L_unique (hk0_neq.trans hk0) (by omega) hG H iv jv (hy ▸ hval)
        (ι_L z hzL)
        (ι_L (.orig w0) (horig_left w0))
        (ι_L (.orig w') (horig_left w'))
        (hιL_in z hzL).1 (hιL_in z hzL).2
        (hιL_in (.orig w0) (horig_left w0)).1 (hιL_in (.orig w0) (horig_left w0)).2
        (hιL_in (.orig w') (horig_left w')).1 (hιL_in (.orig w') (horig_left w')).2
        hidx_ne hopt (hy ▸ hbl.2.1) huniq'
      exact hιL_inj z hzL (.orig w0) (horig_left w0) hα_eq
    have hzA0 : zA 0 = .orig (Fin.castAdd 2 u) :=
      hpin u (a 0) (ivA 0) (jvA 0) (zA 0) (hzA 0) (ha_eq 0)
        (hb_all 0).2.2.1.choose_spec.2.1.1 (hRA 0) hbind0
    have hzE_eq : zE = .orig (Fin.castAdd 2 v) :=
      hpin v (a ⟨k_mid + 1, by omega⟩) ivE jvE zE hzE haE_eq ha_end_val hRE hbindL
    -- Assemble vertex sequence `zSeq : Fin (2 * k_mid + 3) → SubdivVertex F₀ L_sub`
    let zSeq (j : Fin (2 * k_mid + 3)) : SubdivVertex F₀ L_sub :=
      if hj : j.val = 2 * k_mid + 2 then zE
      else if j.val % 2 = 0 then zA ⟨j.val / 2, by omega⟩
      else zB ⟨j.val / 2, by omega⟩
    refine subdivGraph_recover_edge F₀ k_mid hk_mid zSeq ?_ ?_ ?_ ?_
    · simp only [zSeq, Fin.val_zero, show ¬ (0 = 2 * k_mid + 2) by omega, ↓reduceDIte,
        Nat.zero_mod, ↓reduceIte, Nat.zero_div]
      exact hzA0
    · simp only [zSeq, ↓reduceDIte]
      exact hzE_eq
    · intro t
      have hne : ¬ (t.val + 1 = 2 * k_mid + 2) := by have := t.isLt; omega
      by_cases hev : (t.val + 1) % 2 = 0
      · simp only [zSeq, hne, ↓reduceDIte, hev, ↓reduceIte]
        rw [hzA ⟨(t.val + 1) / 2, by omega⟩]; dsimp; omega
      · simp only [zSeq, hne, ↓reduceDIte, hev, ↓reduceIte]
        rw [hzB ⟨(t.val + 1) / 2, by omega⟩]; dsimp; omega
    · intro t
      by_cases hev : t.val % 2 = 0
      · let r : Fin (k_mid + 1) := ⟨t.val / 2, by have := t.isLt; omega⟩
        have h1 : zSeq t.castSucc = zA r := by
          have hne : ¬ (t.val = 2 * k_mid + 2) := by have := t.isLt; omega
          simp [zSeq, hne, hev, r]
        have h2 : zSeq t.succ = zB r := by
          have hne : ¬ (t.val + 1 = 2 * k_mid + 2) := by have := t.isLt; omega
          have hodd : ¬ ((t.val + 1) % 2 = 0) := by omega
          have hdiv : (t.val + 1) / 2 = t.val / 2 := by omega
          simp only [zSeq, Fin.val_succ, hne, ↓reduceDIte, hodd, ↓reduceIte, hdiv, r]
        rw [h1, h2]
        exact hpsi_walk (by simp [SubdivVertex.isLeft, hzA r])
          (by simp [SubdivVertex.isLeft, hzB r]) (ha_eq r) (hb_eq r)
          (hRA r) (hCA r) (hRB r) (hCB r) (hb_all r).2.2.1
      · let r : Fin (k_mid + 1) := ⟨t.val / 2, by have := t.isLt; omega⟩
        have h1 : zSeq t.castSucc = zB r := by
          have hne : ¬ (t.val = 2 * k_mid + 2) := by have := t.isLt; omega
          simp [zSeq, hne, hev, r]
        rw [h1]
        by_cases hlast : t.val + 1 = 2 * k_mid + 2
        · have h2 : zSeq t.succ = zE := by simp [zSeq, hlast]
          rw [h2]
          have hr_last : r = ⟨k_mid, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          have hpsi := (hb_all r).2.2.2
          have hsc : r.succ = ⟨k_mid + 1, by omega⟩ := Fin.ext (by simp [hr_last])
          rw [hsc] at hpsi
          obtain ⟨w, hw⟩ := hpsi_walk (by simp [SubdivVertex.isLeft, hzE])
            (by simp [SubdivVertex.isLeft, hzB r]) haE_eq (hb_eq r) hRE hCE (hRB r) (hCB r) hpsi
          exact ⟨w.reverse, by simpa using hw⟩
        · have hev2 : (t.val + 1) % 2 = 0 := by omega
          let r' : Fin (k_mid + 1) := ⟨(t.val + 1) / 2, by have := t.isLt; omega⟩
          have h2 : zSeq t.succ = zA r' := by
            simp only [zSeq, Fin.val_succ, hlast, ↓reduceDIte, hev2, ↓reduceIte, r']
          rw [h2]
          have hsc : r.succ = r'.castSucc := Fin.ext (by dsimp [r, r']; omega)
          have hpsi := (hb_all r).2.2.2
          rw [hsc] at hpsi
          obtain ⟨w, hw⟩ := hpsi_walk (by simp [SubdivVertex.isLeft, hzA r'])
            (by simp [SubdivVertex.isLeft, hzB r]) (ha_eq r') (hb_eq r)
            (hRA r') (hCA r') (hRB r) (hCB r) hpsi
          exact ⟨w.reverse, by simpa using hw⟩
  -- Assemble the `RealizesTransduction` witness
  obtain ⟨col, hdom, hedge⟩ := hT n G pc
  let fEmb : Fin m ↪ Fin n :=
    ⟨fun v => H.x (ι_L (.orig (Fin.castAdd 2 v)) (horig_left _)),
     fun u v h => Fin.ext (by
       dsimp only at h
       have hcast : Fin.castAdd 2 u = Fin.castAdd 2 v :=
         SubdivVertex.orig.inj (hιL_inj _ (horig_left _) _ (horig_left _) (H.x_inj h))
       exact congrArg (fun x : Fin (m + 2) => x.val) hcast)⟩
  refine ⟨n, G, hCG, col, fEmb, ?_, ?_⟩
  · intro x
    rw [hdom x]
    constructor
    · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
  · intro u v
    rw [hedge (fEmb u) (fEmb v)]
    constructor
    · intro hadj
      have hne : u ≠ v := fun h => hF0 u (h ▸ hadj)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (hforward_dir ⟨(u, v), hlt, hadj⟩)
      · exact Or.inr (hforward_dir ⟨(v, u), hgt, F₀.symm hadj⟩)
    · rintro (hdir | hdir)
      · exact (hbackward_dir u v hdir).2
      · exact F₀.symm (hbackward_dir v u hdir).2

/-- **Theorem 4.3 (Direct Nowhere-Denseness of the 4-Sort Host Class):**
For every `(H_{t₀}, M̄_{t₀}, K_{c₀}^irrefl)`-free monadically dependent class `C`, there exists
a single threshold `k* ≥ max(Q₀ + L - 1, N₀ + 1)` such that `hostClassRefl P k* C` is
nowhere dense. -/
theorem exists_nowhereDense_hostClassRefl (P : Params) (C : GraphClass)
    (hCfree : ∀ n G, C n G → P.IsForbiddenFree G)
    (hMD : MonadicallyDependent C) :
    ∃ k : ℕ, P.Q₀ + P.L - 1 ≤ k ∧ P.N₀ + 1 ≤ k ∧ NowhereDense (hostClassRefl P k C) := by
  obtain ⟨k₀, M₀, hk0_neq, hM0, hNoCod⟩ := no_coding P C hCfree hMD
  let k : ℕ := max k₀ (max (P.Q₀ + P.L - 1) (P.N₀ + 1))
  have hk0 : k₀ ≤ k := le_max_left _ _
  have hk1 : P.Q₀ + P.L - 1 ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk2 : P.N₀ + 1 ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨k, hk1, hk2, ?_⟩
  by_contra hNotND
  obtain ⟨ℓ, hℓ, s, hgrid⟩ :=
    exists_fixed_profile_of_not_nowhereDense P hk1 hk2 C hCfree hNotND
  exact hMD (transduces_allSimpleGraphs_of_profileGrid P hk0 hk0_neq hM0 hk1 hk2 C hCfree hNoCod
    ℓ hℓ s hgrid)

end MS2601Conj16
