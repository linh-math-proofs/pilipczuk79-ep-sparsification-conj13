module

public import Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Subdivision: The `(L_sub - 1)`-Subdivision `F` and Exact Edge Recovery via Distance Bounds

Pure graph-theoretic core of Theorem 4.3 (Steps 3 and 6):
given a finite simple graph `F₀` on `Fin m` and parameter `k_mid ≥ 1` (`D = 2 * k_mid - 1`,
`L_sub = 2 * k_mid + 2`), define `F₀⁺ = F₀ ⊔ K̄₂`, orient each undirected edge `e` of `F₀`, form the
`(L_sub - 1)`-subdivision `F` with layers `C₀, C₁, ..., C_{L_sub - 1}` and bipartition `(V_L, V_R)`,
and prove that any sequence `z₀, z₁, ..., z_{L_sub}` with `z₀ = u ∈ C₀`, `z_{L_sub} = v ∈ C₀`,
`z_k ∈ C_k`, and `dist_F(z_k, z_{k+1}) ≤ D` forces `(u, v)` to be an oriented edge of `F₀`.
-/

namespace MS2601Conj16

/-- Oriented edges of a simple graph `F₀` on `Fin m`: ordered pairs `(u, v)` with `u < v` and
`F₀.Adj u v`. -/
abbrev OrientedEdge {m : ℕ} (F₀ : PRGraph (Fin m)) : Type :=
  {p : Fin m × Fin m // p.1 < p.2 ∧ F₀.Adj p.1 p.2}

/-- Vertices of the `(L_sub - 1)`-subdivision `F` of `F₀⁺ = F₀ ⊔ K̄₂`:
- `orig v` for `v : Fin (m + 2)` (layer `C₀`, where `Fin m` embeds as `Fin.castAdd 2`),
- `sub e k` for an oriented edge `e` and internal position `k : Fin (L_sub - 1)` (representing
  layer `k.val + 1 ∈ {1, ..., L_sub - 1}`). -/
inductive SubdivVertex {m : ℕ} (F₀ : PRGraph (Fin m)) (L_sub : ℕ) : Type
  | orig (v : Fin (m + 2)) : SubdivVertex F₀ L_sub
  | sub (e : OrientedEdge F₀) (k : Fin (L_sub - 1)) : SubdivVertex F₀ L_sub
  deriving DecidableEq

/-- Layer index in `{0, 1, ..., L_sub - 1}` of a vertex in `F`. -/
def SubdivVertex.layer {m : ℕ} {F₀ : PRGraph (Fin m)} {L_sub : ℕ} :
    SubdivVertex F₀ L_sub → ℕ
  | .orig _ => 0
  | .sub _ k => k.val + 1

/-- Left side `V_L` of the bipartition of `F`: vertices in even layers. -/
def SubdivVertex.isLeft {m : ℕ} {F₀ : PRGraph (Fin m)} {L_sub : ℕ}
    (x : SubdivVertex F₀ L_sub) : Bool :=
  x.layer % 2 == 0

/-- The `(L_sub - 1)`-subdivision simple graph `F` of `F₀⁺` (requires `L_sub ≥ 2`). -/
def subdivGraph {m : ℕ} (F₀ : PRGraph (Fin m)) (L_sub : ℕ) (hL : 2 ≤ L_sub) :
    SimpleGraph (SubdivVertex F₀ L_sub) where
  Adj x y :=
    (∃ e : OrientedEdge F₀,
      (x = .orig (Fin.castAdd 2 e.val.1) ∧ y = .sub e ⟨0, by omega⟩) ∨
      (y = .orig (Fin.castAdd 2 e.val.1) ∧ x = .sub e ⟨0, by omega⟩) ∨
      (x = .sub e ⟨L_sub - 2, by omega⟩ ∧ y = .orig (Fin.castAdd 2 e.val.2)) ∨
      (y = .sub e ⟨L_sub - 2, by omega⟩ ∧ x = .orig (Fin.castAdd 2 e.val.2)) ∨
      (∃ k₁ k₂ : Fin (L_sub - 1), x = .sub e k₁ ∧ y = .sub e k₂ ∧
        (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val)))
  symm := ⟨by
    intro x y ⟨e, h⟩
    refine ⟨e, ?_⟩
    rcases h with h | h | h | h | ⟨k₁, k₂, rfl, rfl, hk⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k₂, k₁, rfl, rfl, hk.symm⟩)))⟩
  loopless := ⟨by
    intro x ⟨e, h⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨k₁, k₂, h1, h2, hk⟩
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact absurd (h1.symm.trans h2) (by simp)
    · exact absurd (h1.symm.trans h2) (by simp)
    · have : k₁ = k₂ := by
        have h' := h1.symm.trans h2
        injection h'
      subst this
      omega⟩

/-! ## Finiteness, Bipartition, and Forward Chain -/

instance instFintypeSubdivVertex {m : ℕ} (F₀ : PRGraph (Fin m)) (L_sub : ℕ)
    [DecidableRel F₀.Adj] : Fintype (SubdivVertex F₀ L_sub) :=
  Fintype.ofEquiv (Fin (m + 2) ⊕ (OrientedEdge F₀ × Fin (L_sub - 1)))
    { toFun := Sum.elim SubdivVertex.orig (fun p => SubdivVertex.sub p.1 p.2)
      invFun := fun
        | .orig v => Sum.inl v
        | .sub e k => Sum.inr (e, k)
      left_inv := by rintro (v | ⟨e, k⟩) <;> rfl
      right_inv := by rintro (v | ⟨e, k⟩) <;> rfl }

/-- Adjacent vertices in `F` lie on opposite sides of the bipartition `(V_L, V_R)` when `L_sub`
is even. -/
theorem subdivGraph_bipartite {m : ℕ} (F₀ : PRGraph (Fin m)) (k_mid : ℕ) (hk : 1 ≤ k_mid)
    {x y : SubdivVertex F₀ (2 * k_mid + 2)}
    (hadj : (subdivGraph F₀ (2 * k_mid + 2) (by omega)).Adj x y) :
    x.isLeft ≠ y.isLeft := by
  rcases hadj with ⟨e, h⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, k₂, rfl, rfl, hk'⟩
  · simp [SubdivVertex.isLeft, SubdivVertex.layer]
  · simp [SubdivVertex.isLeft, SubdivVertex.layer]
  · intro heq
    simp only [SubdivVertex.isLeft, SubdivVertex.layer, Nat.zero_mod, beq_self_eq_true,
      beq_iff_eq] at heq
    omega
  · intro heq
    simp only [SubdivVertex.isLeft, SubdivVertex.layer, Nat.zero_mod, beq_self_eq_true,
      eq_comm (a := true), beq_iff_eq] at heq
    omega
  · intro heq
    simp only [SubdivVertex.isLeft, SubdivVertex.layer] at heq
    have hiff : (k₁.val + 1) % 2 = 0 ↔ (k₂.val + 1) % 2 = 0 := by
      simpa using congrArg (· = true) heq
    omega

/-- Parity invariant of walks in `F`: endpoints lie on the same side of `(V_L, V_R)` iff the
walk has even length. -/
private lemma subdivGraph_walk_parity {m : ℕ} (F₀ : PRGraph (Fin m)) (k_mid : ℕ) (hk : 1 ≤ k_mid)
    {x y : SubdivVertex F₀ (2 * k_mid + 2)}
    (w : (subdivGraph F₀ (2 * k_mid + 2) (by omega)).Walk x y) :
    (x.isLeft = y.isLeft) ↔ Even w.length := by
  induction w with
  | nil => simp
  | @cons u v z huv p ih =>
    have hne := subdivGraph_bipartite F₀ k_mid hk huv
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    cases hu : u.isLeft <;> cases hv : v.isLeft <;> cases hz : z.isLeft <;> simp_all

/-- Every walk in `F` between a vertex in `V_L` and a vertex in `V_R` has odd length. -/
theorem subdivGraph_walk_odd_of_opposite {m : ℕ} (F₀ : PRGraph (Fin m)) (k_mid : ℕ) (hk : 1 ≤ k_mid)
    {x y : SubdivVertex F₀ (2 * k_mid + 2)}
    (hx : x.isLeft = true) (hy : y.isLeft = false)
    (w : (subdivGraph F₀ (2 * k_mid + 2) (by omega)).Walk x y) :
    Odd w.length := by
  rw [← Nat.not_even_iff_odd, ← subdivGraph_walk_parity F₀ k_mid hk w, hx, hy]
  simp

/-- Forward path witness: every oriented edge `e = (u → v)` of `F₀` has a sequence of vertices
`z 0 = orig u`, `z k = sub e (k-1)` (`1 ≤ k < L_sub`), `z L_sub = orig v` with consecutive vertices
adjacent in `F`. -/
theorem subdivGraph_forward_chain {m : ℕ} (F₀ : PRGraph (Fin m)) (k_mid : ℕ) (hk : 1 ≤ k_mid)
    (e : OrientedEdge F₀) :
    let L_sub := 2 * k_mid + 2
    let F := subdivGraph F₀ L_sub (by omega)
    ∃ z : Fin (L_sub + 1) → SubdivVertex F₀ L_sub,
      z 0 = .orig (Fin.castAdd 2 e.val.1) ∧
      z ⟨L_sub, by omega⟩ = .orig (Fin.castAdd 2 e.val.2) ∧
      (∀ k : Fin (L_sub - 1), z ⟨k.val + 1, by omega⟩ = .sub e k) ∧
      (∀ k : Fin L_sub, F.Adj (z k.castSucc) (z k.succ)) := by
  intro L_sub F
  let z : Fin (L_sub + 1) → SubdivVertex F₀ L_sub := fun i =>
    if h0 : i.val = 0 then .orig (Fin.castAdd 2 e.val.1)
    else if hL : i.val = L_sub then .orig (Fin.castAdd 2 e.val.2)
    else .sub e ⟨i.val - 1, by omega⟩
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · simp [z]
  · have hL0 : L_sub ≠ 0 := by omega
    simp [z, hL0]
  · intro k
    have h1 : k.val + 1 ≠ 0 := by omega
    have h2 : k.val + 1 ≠ L_sub := by omega
    simp only [z, h1, h2, ↓reduceDIte]
    exact congrArg (SubdivVertex.sub e) (Fin.ext (by simp))
  · intro k
    refine ⟨e, ?_⟩
    by_cases hk0 : k.val = 0
    · left
      have h1 : k.val + 1 ≠ 0 := by omega
      have h2 : k.val + 1 ≠ L_sub := by omega
      refine ⟨?_, ?_⟩
      · simp only [z, Fin.val_castSucc, hk0, ↓reduceDIte]
      · simp only [z, Fin.val_succ, h1, h2, ↓reduceDIte]
        exact congrArg (SubdivVertex.sub e) (Fin.ext (by dsimp; omega))
    · by_cases hkL : k.val = L_sub - 1
      · right; right; left
        have h1 : k.val ≠ L_sub := by omega
        have h3 : k.val + 1 = L_sub := by omega
        have hL0 : L_sub ≠ 0 := by omega
        refine ⟨?_, ?_⟩
        · simp only [z, Fin.val_castSucc, hk0, h1, ↓reduceDIte]
          exact congrArg (SubdivVertex.sub e) (Fin.ext (by dsimp; omega))
        · simp only [z, Fin.val_succ, h3, hL0, ↓reduceDIte]
      · right; right; right; right
        have h1 : k.val ≠ L_sub := by omega
        have h2 : k.val + 1 ≠ 0 := by omega
        have h3 : k.val + 1 ≠ L_sub := by omega
        refine ⟨⟨k.val - 1, by omega⟩, ⟨k.val, by omega⟩, ?_, ?_, Or.inl (by dsimp; omega)⟩
        · simp only [z, Fin.val_castSucc, hk0, h1, ↓reduceDIte]
        · simp only [z, Fin.val_succ, h2, h3, ↓reduceDIte]
          exact congrArg (SubdivVertex.sub e) (Fin.ext (by simp))

/-! ## 1-Lipschitz Potentials and Exact Distance Edge Recovery (Theorem 4.3 Step 6) -/

/-- Any `1`-Lipschitz potential `φ : V → ℕ` increases by at most `w.length` along a walk `w`. -/
private lemma lipschitz_walk_le {V : Type*} {G : SimpleGraph V} (φ : V → ℕ)
    (hlip : ∀ a b, G.Adj a b → φ b ≤ φ a + 1)
    {x y : V} (w : G.Walk x y) :
    φ y ≤ φ x + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 := hlip a b hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- `1`-Lipschitz potential measuring distance in `F` from `orig (castAdd 2 u)` (capped at `L_sub`). -/
private def endpointPot {m : ℕ} {F₀ : PRGraph (Fin m)} (L_sub : ℕ) (u : Fin m) :
    SubdivVertex F₀ L_sub → ℕ
  | .orig v => if v = Fin.castAdd 2 u then 0 else L_sub
  | .sub e k =>
      min (if e.val.1 = u then k.val + 1 else L_sub)
          (if e.val.2 = u then L_sub - (k.val + 1) else L_sub)

private lemma endpointPot_lipschitz {m : ℕ} {F₀ : PRGraph (Fin m)} {L_sub : ℕ} (hL : 2 ≤ L_sub)
    (u : Fin m) (a b : SubdivVertex F₀ L_sub)
    (hab : (subdivGraph F₀ L_sub hL).Adj a b) :
    endpointPot L_sub u b ≤ endpointPot L_sub u a + 1 := by
  rcases hab with ⟨e, h⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k₁, k₂, rfl, rfl, hk⟩
  · simp only [endpointPot, Fin.castAdd_inj]
    split_ifs <;> omega
  · simp only [endpointPot, Fin.castAdd_inj]
    split_ifs <;> omega
  · simp only [endpointPot, Fin.castAdd_inj]
    split_ifs <;> omega
  · simp only [endpointPot, Fin.castAdd_inj]
    split_ifs <;> omega
  · simp only [endpointPot]
    split_ifs <;> omega

/-- **Lemma A (Entry):** A walk of length `≤ 2 * k_mid - 1` from `orig u` to `sub e 0` forces
`e.val.1 = u`. -/
private lemma entry_endpoint_eq {m : ℕ} {F₀ : PRGraph (Fin m)} {k_mid : ℕ} (hk : 1 ≤ k_mid)
    {u : Fin m} {e : OrientedEdge F₀}
    (w : (subdivGraph F₀ (2 * k_mid + 2) (by omega)).Walk
      (.orig (Fin.castAdd 2 u)) (.sub e ⟨0, by omega⟩))
    (hw : w.length ≤ 2 * k_mid - 1) :
    e.val.1 = u := by
  have hle := lipschitz_walk_le (endpointPot (2 * k_mid + 2) u)
    (endpointPot_lipschitz (by omega) u) w
  simp only [endpointPot, ↓reduceIte] at hle
  by_contra hne
  simp only [hne, ↓reduceIte] at hle
  split_ifs at hle <;> omega

/-- **Lemma B (Exit):** A walk of length `≤ 2 * k_mid - 1` from `sub e (2 * k_mid)` to `orig v`
forces `e.val.2 = v`. -/
private lemma exit_endpoint_eq {m : ℕ} {F₀ : PRGraph (Fin m)} {k_mid : ℕ} (hk : 1 ≤ k_mid)
    {v : Fin m} {e : OrientedEdge F₀}
    (w : (subdivGraph F₀ (2 * k_mid + 2) (by omega)).Walk
      (.sub e ⟨2 * k_mid, by omega⟩) (.orig (Fin.castAdd 2 v)))
    (hw : w.length ≤ 2 * k_mid - 1) :
    e.val.2 = v := by
  have hle := lipschitz_walk_le (endpointPot (2 * k_mid + 2) v)
    (endpointPot_lipschitz (by omega) v) w.reverse
  rw [SimpleGraph.Walk.length_reverse] at hle
  simp only [endpointPot, ↓reduceIte] at hle
  by_contra hne
  simp only [hne, ↓reduceIte] at hle
  split_ifs at hle <;> omega

/-- Value on `orig` vertices of the `1`-Lipschitz transition potential centered at `sub e k`. -/
private def transPotOrig {m : ℕ} {F₀ : PRGraph (Fin m)} (L_sub : ℕ)
    (e : OrientedEdge F₀) (k : Fin (L_sub - 1)) (w : Fin (m + 2)) : ℕ :=
  if w = Fin.castAdd 2 e.val.1 then k.val + 1
  else if w = Fin.castAdd 2 e.val.2 then L_sub - (k.val + 1)
  else L_sub

private lemma transPotOrig_le {m : ℕ} {F₀ : PRGraph (Fin m)} (L_sub : ℕ)
    (e : OrientedEdge F₀) (k : Fin (L_sub - 1)) (w : Fin (m + 2)) :
    transPotOrig L_sub e k w ≤ L_sub := by
  unfold transPotOrig
  split_ifs <;> omega

/-- `1`-Lipschitz transition potential centered at `sub e k` (`transPot ... (sub e k) = 0`). -/
private def transPot {m : ℕ} {F₀ : PRGraph (Fin m)} (L_sub : ℕ)
    (e : OrientedEdge F₀) (k : Fin (L_sub - 1)) : SubdivVertex F₀ L_sub → ℕ
  | .orig w => transPotOrig L_sub e k w
  | .sub e' j =>
      if e' = e then
        if k.val ≤ j.val then j.val - k.val else k.val - j.val
      else
        min (transPotOrig L_sub e k (Fin.castAdd 2 e'.val.1) + (j.val + 1))
            (transPotOrig L_sub e k (Fin.castAdd 2 e'.val.2) + (L_sub - (j.val + 1)))

private lemma transPot_lipschitz {m : ℕ} {F₀ : PRGraph (Fin m)} {L_sub : ℕ} (hL : 2 ≤ L_sub)
    (e : OrientedEdge F₀) (k : Fin (L_sub - 1)) (a b : SubdivVertex F₀ L_sub)
    (hab : (subdivGraph F₀ L_sub hL).Adj a b) :
    transPot L_sub e k b ≤ transPot L_sub e k a + 1 := by
  rcases hab with ⟨e', h⟩
  have he_ne : Fin.castAdd 2 e.val.1 ≠ Fin.castAdd 2 e.val.2 := by
    intro heq
    have h12 : e.val.1 = e.val.2 := Fin.castAdd_inj.mp heq
    exact ne_of_lt e.property.1 h12
  have hd1 : transPotOrig L_sub e k (Fin.castAdd 2 e'.val.1) ≤ L_sub :=
    transPotOrig_le L_sub e k _
  have hd2 : transPotOrig L_sub e k (Fin.castAdd 2 e'.val.2) ≤ L_sub :=
    transPotOrig_le L_sub e k _
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j₁, j₂, rfl, rfl, hj⟩
  · by_cases hee : e' = e
    · subst hee
      simp only [transPot, ↓reduceIte, transPotOrig]
      split_ifs <;> omega
    · simp only [transPot, hee, ↓reduceIte]
      omega
  · by_cases hee : e' = e
    · subst hee
      simp only [transPot, ↓reduceIte, transPotOrig]
      split_ifs <;> omega
    · simp only [transPot, hee, ↓reduceIte]
      omega
  · by_cases hee : e' = e
    · subst hee
      simp only [transPot, ↓reduceIte, transPotOrig, he_ne.symm]
      split_ifs <;> omega
    · simp only [transPot, hee, ↓reduceIte]
      omega
  · by_cases hee : e' = e
    · subst hee
      simp only [transPot, ↓reduceIte, transPotOrig, he_ne.symm]
      split_ifs <;> omega
    · simp only [transPot, hee, ↓reduceIte]
      omega
  · by_cases hee : e' = e
    · subst hee
      simp only [transPot, ↓reduceIte]
      split_ifs <;> omega
    · simp only [transPot, hee, ↓reduceIte]
      omega

/-- **Lemma C (Transition):** A walk of length `≤ 2 * k_mid - 1` from `sub e k` to `sub e' (k + 1)`
with `e' ≠ e` must be either a tail-switch (`e'.val.1 = e.val.1 ∧ k.val + 1 < k_mid`) or a
head-switch (`e'.val.2 = e.val.2 ∧ k_mid + 1 ≤ k.val`). -/
private lemma transition_switch {m : ℕ} {F₀ : PRGraph (Fin m)} {k_mid : ℕ} (hk : 1 ≤ k_mid)
    {e e' : OrientedEdge F₀} (hne : e' ≠ e)
    {k k' : Fin (2 * k_mid + 1)} (hkk : k'.val = k.val + 1)
    (w : (subdivGraph F₀ (2 * k_mid + 2) (by omega)).Walk (.sub e k) (.sub e' k'))
    (hw : w.length ≤ 2 * k_mid - 1) :
    (e'.val.1 = e.val.1 ∧ k.val + 1 < k_mid) ∨ (e'.val.2 = e.val.2 ∧ k_mid + 1 ≤ k.val) := by
  have hk'_lt : k'.val < 2 * k_mid + 1 := k'.isLt
  have hle := lipschitz_walk_le (transPot (2 * k_mid + 2) e k)
    (transPot_lipschitz (L_sub := 2 * k_mid + 2) (by omega) e k) w
  have hzero : transPot (2 * k_mid + 2) e k (.sub e k) = 0 := by
    simp [transPot]
  rw [hzero, zero_add] at hle
  simp only [transPot, hne, ↓reduceIte, hkk] at hle
  rcases min_le_iff.mp (le_trans hle hw) with hleft | hright
  · left
    unfold transPotOrig at hleft
    simp only [Fin.castAdd_inj] at hleft
    split_ifs at hleft with h1 h2
    · exact ⟨h1, by omega⟩
    · omega
    · omega
  · right
    unfold transPotOrig at hright
    simp only [Fin.castAdd_inj] at hright
    split_ifs at hright with h1 h2
    · omega
    · exact ⟨h2, by omega⟩
    · omega

/-- A vertex in positive layer `k + 1` must be an internal subdivision vertex `sub e k`. -/
private lemma eq_sub_of_layer {m : ℕ} {F₀ : PRGraph (Fin m)} {L_sub : ℕ}
    {x : SubdivVertex F₀ L_sub} {k : Fin (L_sub - 1)} (h : x.layer = k.val + 1) :
    ∃ e : OrientedEdge F₀, x = .sub e k := by
  cases x with
  | orig v => simp [SubdivVertex.layer] at h
  | sub e j =>
    simp only [SubdivVertex.layer] at h
    exact ⟨e, by congr; exact Fin.ext (by omega)⟩

/-- **Exact Edge Recovery via Distance Bounds (Theorem 4.3 Step 6).**
Given `k_mid ≥ 1`, `L_sub = 2 * k_mid + 2`, `D = 2 * k_mid - 1`, if `z : Fin (L_sub + 1) → V(F)`
starts at `orig u`, ends at `orig v`, visits layer `k` at step `k` (`1 ≤ k < L_sub`), and every
consecutive pair `(z k, z (k + 1))` is joined by a walk of length `≤ D` in `F`, then `(u, v)` is
an oriented edge of `F₀` (hence `F₀.Adj u v`). -/
theorem subdivGraph_recover_edge {m : ℕ} (F₀ : PRGraph (Fin m)) (k_mid : ℕ) (hk : 1 ≤ k_mid)
    {u v : Fin m}
    (z : Fin (2 * k_mid + 3) → SubdivVertex F₀ (2 * k_mid + 2))
    (hz0 : z 0 = .orig (Fin.castAdd 2 u))
    (hzL : z ⟨2 * k_mid + 2, by omega⟩ = .orig (Fin.castAdd 2 v))
    (hlayer : ∀ k : Fin (2 * k_mid + 1), (z ⟨k.val + 1, by omega⟩).layer = k.val + 1)
    (hstep : ∀ k : Fin (2 * k_mid + 2),
      ∃ w : (subdivGraph F₀ (2 * k_mid + 2) (by omega)).Walk (z k.castSucc) (z k.succ),
        w.length ≤ 2 * k_mid - 1) :
    u < v ∧ F₀.Adj u v := by
  have hex : ∀ r : Fin (2 * k_mid + 1),
      ∃ e : OrientedEdge F₀, z ⟨r.val + 1, by omega⟩ = .sub e r :=
    fun r => eq_sub_of_layer (hlayer r)
  choose edge hedge using hex
  -- Step 1: Entry at layer 0 -> 1 forces `(edge 0).val.1 = u`.
  have hstart : (edge ⟨0, by omega⟩).val.1 = u := by
    obtain ⟨w, hw⟩ := hstep ⟨0, by omega⟩
    have h0 : z (⟨0, by omega⟩ : Fin (2 * k_mid + 2)).castSucc = .orig (Fin.castAdd 2 u) := hz0
    have h1 : z (⟨0, by omega⟩ : Fin (2 * k_mid + 2)).succ = .sub (edge ⟨0, by omega⟩) ⟨0, by omega⟩ :=
      hedge ⟨0, by omega⟩
    exact entry_endpoint_eq hk (w.copy h0 h1) (by rw [SimpleGraph.Walk.length_copy]; exact hw)
  -- Step 2: Exit at layer (2*k_mid + 1) -> (2*k_mid + 2) forces `(edge (2*k_mid)).val.2 = v`.
  have hend : (edge ⟨2 * k_mid, by omega⟩).val.2 = v := by
    obtain ⟨w, hw⟩ := hstep ⟨2 * k_mid + 1, by omega⟩
    have h0 : z (⟨2 * k_mid + 1, by omega⟩ : Fin (2 * k_mid + 2)).castSucc =
        .sub (edge ⟨2 * k_mid, by omega⟩) ⟨2 * k_mid, by omega⟩ :=
      hedge ⟨2 * k_mid, by omega⟩
    have h1 : z (⟨2 * k_mid + 1, by omega⟩ : Fin (2 * k_mid + 2)).succ =
        .orig (Fin.castAdd 2 v) := hzL
    exact exit_endpoint_eq hk (w.copy h0 h1) (by rw [SimpleGraph.Walk.length_copy]; exact hw)
  -- Step 3: Upward induction preserves the start endpoint up to `k_mid`.
  have hup : ∀ r : ℕ, (hr : r ≤ k_mid) → (edge ⟨r, by omega⟩).val.1 = u := by
    intro r
    induction r with
    | zero => intro _; exact hstart
    | succ r ih =>
      intro hr
      have hprev := ih (by omega)
      by_cases heq : edge ⟨r + 1, by omega⟩ = edge ⟨r, by omega⟩
      · rw [heq, hprev]
      · obtain ⟨w, hw⟩ := hstep ⟨r + 1, by omega⟩
        have h0 : z (⟨r + 1, by omega⟩ : Fin (2 * k_mid + 2)).castSucc =
            .sub (edge ⟨r, by omega⟩) ⟨r, by omega⟩ := hedge ⟨r, by omega⟩
        have h1 : z (⟨r + 1, by omega⟩ : Fin (2 * k_mid + 2)).succ =
            .sub (edge ⟨r + 1, by omega⟩) ⟨r + 1, by omega⟩ := hedge ⟨r + 1, by omega⟩
        have htr := transition_switch hk heq rfl (w.copy h0 h1)
          (by rw [SimpleGraph.Walk.length_copy]; exact hw)
        rcases htr with ⟨h1eq, _⟩ | ⟨_, hge⟩
        · rw [h1eq, hprev]
        · dsimp at hge; omega
  -- Step 4: Downward induction preserves the end endpoint down to `k_mid`.
  have hdown : ∀ d : ℕ, (hd : d ≤ k_mid) → (edge ⟨2 * k_mid - d, by omega⟩).val.2 = v := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hend
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      let r := 2 * k_mid - (d + 1)
      have hr1 : r + 1 = 2 * k_mid - d := by omega
      have hnext' : (edge ⟨r + 1, by omega⟩).val.2 = v := by
        simpa [hr1] using hnext
      by_cases heq : edge ⟨r + 1, by omega⟩ = edge ⟨r, by omega⟩
      · rw [← heq, hnext']
      · obtain ⟨w, hw⟩ := hstep ⟨r + 1, by omega⟩
        have h0 : z (⟨r + 1, by omega⟩ : Fin (2 * k_mid + 2)).castSucc =
            .sub (edge ⟨r, by omega⟩) ⟨r, by omega⟩ := hedge ⟨r, by omega⟩
        have h1 : z (⟨r + 1, by omega⟩ : Fin (2 * k_mid + 2)).succ =
            .sub (edge ⟨r + 1, by omega⟩) ⟨r + 1, by omega⟩ := hedge ⟨r + 1, by omega⟩
        have htr := transition_switch hk heq rfl (w.copy h0 h1)
          (by rw [SimpleGraph.Walk.length_copy]; exact hw)
        rcases htr with ⟨_, hlt⟩ | ⟨h2eq, _⟩
        · dsimp at hlt; omega
        · rw [← h2eq, hnext']
  -- Step 5: Combine at the middle layer `k_mid`.
  have hmid1 : (edge ⟨k_mid, by omega⟩).val.1 = u := hup k_mid (le_refl _)
  have hmid2 : (edge ⟨k_mid, by omega⟩).val.2 = v := by
    simpa [show 2 * k_mid - k_mid = k_mid by omega] using hdown k_mid (le_refl _)
  have hprop := (edge ⟨k_mid, by omega⟩).property
  rwa [hmid1, hmid2] at hprop

end MS2601Conj16
