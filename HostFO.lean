module

public import Defs
public import FOBuilder
public import CNFPoset
public import HostGraph

@[expose] public section

/-!
# HostFO: First-Order Encoding of the 4-Sort Host Profile Transduction

Encodes the FO formulas used in Theorem 4.3 (Steps 2 and 6):
- `HostSort3`: the three non-loop sorts `{P₀, P_S, P_top}`, their arities (`1` or `K`),
  validity predicate `ValidRep`, decoding `decode`, equality `EqRep`, and adjacency `AdjRep`.
- `ProfileColoring`: structured color sets `(U_X, U_out, A_{2m,c}, B_{2m+1,c}, W_{p,c}, R_{p,c})`.
- Pure semantic predicates `SemNonConst`, `SemBindL`, `SemPsiStep`, `SemEtaDir`, `SemEtaTr`.
- `exists_profile_transduction`: packages the explicit `GraphTransduction` `(ν_tr, η_tr)` over
  `coloredGraphLanguage` whose realization matches `pc.uOut` and `SemEtaTr` on every `G`.
-/

namespace MS2601Conj16

/-- The three non-loop sorts `{P₀, P_S, P_top}` appearing on path profiles in Theorem 4.3. -/
inductive HostSort3 : Type
  | p0 : HostSort3
  | pS : HostSort3
  | pTop : HostSort3
  deriving DecidableEq

instance instFintypeHostSort3 : Fintype HostSort3 where
  elems := {.p0, .pS, .pTop}
  complete := fun x => by cases x <;> simp

namespace HostSort3

/-- Representative tuple arity `k_p`: `1` for `P₀`, `K` for `P_S` and `P_top`. -/
noncomputable def arity (P : Params) : HostSort3 → ℕ
  | .p0 => 1
  | .pS => P.K
  | .pTop => P.K

/-- Whether a `k_p`-tuple `c` is a valid representative of a vertex in sort `s`. -/
def ValidRep (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) :
    (s : HostSort3) → (Fin (s.arity P) → Fin n) → Prop
  | .p0, _ => True
  | .pS, c => P.thetaSet G (c ∘ P.idxEquiv.symm) ∈ P.SFamily G k
  | .pTop, c => P.thetaSet G (c ∘ P.idxEquiv.symm) ∈ P.SFamily G k

/-- Decode a valid representative tuple `c` of sort `s` to its `HostVertex`. -/
noncomputable def decode (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) :
    (s : HostSort3) → (c : Fin (s.arity P) → Fin n) → s.ValidRep P G k c → HostVertex P G k
  | .p0, c, _ => .vtx (c ⟨0, by simp [arity]⟩)
  | .pS, c, h => .set ⟨P.thetaSet G (c ∘ P.idxEquiv.symm), h⟩
  | .pTop, c, h => .top ⟨P.thetaSet G (c ∘ P.idxEquiv.symm), h⟩

/-- Semantic sort equality `Eq_s(c, c')`. -/
def EqRep (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) (s : HostSort3)
    (c c' : Fin (s.arity P) → Fin n) : Prop :=
  ∃ (h : s.ValidRep P G k c) (h' : s.ValidRep P G k c'),
    s.decode P G k c h = s.decode P G k c' h'

/-- Semantic sort adjacency `Adj_{s, s'}(c, c')` in `hostSimp P G k`. -/
def AdjRep (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) (s s' : HostSort3)
    (c : Fin (s.arity P) → Fin n) (c' : Fin (s'.arity P) → Fin n) : Prop :=
  ∃ (h : s.ValidRep P G k c) (h' : s'.ValidRep P G k c'),
    (hostSimp P G k).Adj (s.decode P G k c h) (s'.decode P G k c' h')

/-- Semantic membership `x ∈ [y]_{s₀}` used by `Bind_L`: `y 0 = x` if `s₀ = P₀`, or
`x ∈ θ(G; y)` if `s₀ ∈ {P_S, P_top}`. -/
def BindMem (P : Params) {n : ℕ} (G : PRGraph (Fin n)) :
    (s : HostSort3) → Fin n → (Fin (s.arity P) → Fin n) → Prop
  | .p0, x, y => y ⟨0, by simp [arity]⟩ = x
  | .pS, x, y => x ∈ P.thetaSet G (y ∘ P.idxEquiv.symm)
  | .pTop, x, y => x ∈ P.thetaSet G (y ∘ P.idxEquiv.symm)

end HostSort3

/-- Structured family of unary color predicates for a fixed profile `(ℓ, s)` in Theorem 4.3. -/
structure ProfileColoring (P : Params) (ℓ : ℕ) (s : Fin (ℓ + 1) → HostSort3) (V : Type*) where
  uX : Set V
  uOut : Set V
  aLayer : Fin (ℓ / 2 + 1) → Fin ((s 0).arity P) → Set V
  bLayer : Fin (ℓ / 2 + 1) → Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Set V
  wLayer : (p : Fin (ℓ - 1)) → Fin ((s ⟨p.val + 1, by omega⟩).arity P) → Set V
  rLayer : (p : Fin (ℓ + 1)) → Fin ((s p).arity P) → Set V

/-- Semantic `NonConst_p(c)`: no reserve tuple `d ∈ ∏_c R_{p, c}` satisfies `Eq_{s_p}(c, d)`. -/
def SemNonConst (P : Params) (k ℓ : ℕ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (p : Fin (ℓ + 1)) (c : Fin ((s p).arity P) → Fin n) : Prop :=
  ¬ ∃ d : Fin ((s p).arity P) → Fin n,
      (∀ i, d i ∈ pc.rLayer p i) ∧ (s p).EqRep P G k c d

/-- Semantic `Bind_L(x, y)`: `x ∈ U_X`, `BindMem (s 0) x y`, and `x` is the unique element of
`U_X` satisfying `BindMem (s 0) · y`. -/
def SemBindL (P : Params) (ℓ : ℕ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (x : Fin n) (y : Fin ((s 0).arity P) → Fin n) : Prop :=
  x ∈ pc.uX ∧ (s 0).BindMem P G x y ∧
    ∀ x' : Fin n, x' ∈ pc.uX → (s 0).BindMem P G x' y → x' = x

/-- Semantic `Ψ_step(c⁰, c^ℓ)`: existence of valid non-constant intermediate tuples `c¹, ..., c^{ℓ-1}`
in `∏_c W_{p, c}` forming an `Adj`-chain from `c⁰` to `c^ℓ`. -/
def SemPsiStep (P : Params) (k ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (c0 : Fin ((s 0).arity P) → Fin n)
    (cL : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Fin n) : Prop :=
  ∃ mid : (p : Fin (ℓ - 1)) → Fin ((s ⟨p.val + 1, by omega⟩).arity P) → Fin n,
    (∀ p : Fin (ℓ - 1),
      (∀ i, mid p i ∈ pc.wLayer p i) ∧
      SemNonConst P k ℓ s G pc ⟨p.val + 1, by omega⟩ (mid p)) ∧
    (s 0).AdjRep P G k (s ⟨1, by omega⟩) c0 (mid ⟨0, by omega⟩) ∧
    (∀ p : Fin (ℓ - 2),
      (s ⟨p.val + 1, by omega⟩).AdjRep P G k (s ⟨p.val + 2, by omega⟩)
        (mid ⟨p.val, by omega⟩) (mid ⟨p.val + 1, by omega⟩)) ∧
    (s ⟨(ℓ - 2) + 1, by omega⟩).AdjRep P G k (s ⟨ℓ, Nat.lt_succ_self ℓ⟩)
      (mid ⟨ℓ - 2, by omega⟩) cL

/-- Semantic `η_dir(x, y)` for `k_mid = ℓ / 2`, `L_sub = 2 * k_mid + 2` (Theorem 4.3 Step 6). -/
def SemEtaDir (P : Params) (k ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (x y : Fin n) : Prop :=
  ∃ (a : Fin (ℓ / 2 + 2) → Fin ((s 0).arity P) → Fin n)
    (b : Fin (ℓ / 2 + 1) → Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Fin n),
    SemBindL P ℓ s G pc x (a 0) ∧
    SemBindL P ℓ s G pc y (a ⟨ℓ / 2 + 1, by omega⟩) ∧
    (∀ m : Fin (ℓ / 2 + 1),
      (∀ i, a m.castSucc i ∈ pc.aLayer m i) ∧
      SemNonConst P k ℓ s G pc 0 (a m.castSucc)) ∧
    (∀ i, a ⟨ℓ / 2 + 1, by omega⟩ i ∈ pc.aLayer 0 i) ∧
    SemNonConst P k ℓ s G pc 0 (a ⟨ℓ / 2 + 1, by omega⟩) ∧
    (∀ m : Fin (ℓ / 2 + 1),
      (∀ i, b m i ∈ pc.bLayer m i) ∧
      SemNonConst P k ℓ s G pc ⟨ℓ, Nat.lt_succ_self ℓ⟩ (b m) ∧
      SemPsiStep P k ℓ hℓ s G pc (a m.castSucc) (b m) ∧
      SemPsiStep P k ℓ hℓ s G pc (a m.succ) (b m))

/-- Semantic symmetrized edge formula `η_tr(x, y) ↔ η_dir(x, y) ∨ η_dir(y, x)`. -/
def SemEtaTr (P : Params) (k ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (x y : Fin n) : Prop :=
  SemEtaDir P k ℓ hℓ s G pc x y ∨ SemEtaDir P k ℓ hℓ s G pc y x

/-! ## First-Order Encoding of Host Relations and Profile Transduction -/

section ProfileColorPacking

/-- Finite index type packing all unary predicates of `ProfileColoring P ℓ s`. -/
private inductive ProfileColorIdx (P : Params) (ℓ : ℕ) (s : Fin (ℓ + 1) → HostSort3) : Type
  | uX
  | uOut
  | aLayer (m : Fin (ℓ / 2 + 1)) (i : Fin ((s 0).arity P))
  | bLayer (m : Fin (ℓ / 2 + 1)) (i : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P))
  | wLayer (p : Fin (ℓ - 1)) (i : Fin ((s ⟨p.val + 1, by omega⟩).arity P))
  | rLayer (p : Fin (ℓ + 1)) (i : Fin ((s p).arity P))

private noncomputable instance instFintypeProfileColorIdx (P : Params) (ℓ : ℕ)
    (s : Fin (ℓ + 1) → HostSort3) : Fintype (ProfileColorIdx P ℓ s) := by
  let e : ProfileColorIdx P ℓ s ≃
      (Unit ⊕ Unit) ⊕
        ((Fin (ℓ / 2 + 1) × Fin ((s 0).arity P)) ⊕
         (Fin (ℓ / 2 + 1) × Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P))) ⊕
        ((Σ p : Fin (ℓ - 1), Fin ((s ⟨p.val + 1, by omega⟩).arity P)) ⊕
         (Σ p : Fin (ℓ + 1), Fin ((s p).arity P))) :=
    { toFun
        | .uX => .inl (.inl ())
        | .uOut => .inl (.inr ())
        | .aLayer m i => .inr (.inl (.inl (m, i)))
        | .bLayer m i => .inr (.inl (.inr (m, i)))
        | .wLayer p i => .inr (.inr (.inl ⟨p, i⟩))
        | .rLayer p i => .inr (.inr (.inr ⟨p, i⟩))
      invFun
        | .inl (.inl ()) => .uX
        | .inl (.inr ()) => .uOut
        | .inr (.inl (.inl (m, i))) => .aLayer m i
        | .inr (.inl (.inr (m, i))) => .bLayer m i
        | .inr (.inr (.inl ⟨p, i⟩)) => .wLayer p i
        | .inr (.inr (.inr ⟨p, i⟩)) => .rLayer p i
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with (⟨⟩ | ⟨⟩) | ((⟨m, i⟩ | ⟨m, i⟩) | (⟨p, i⟩ | ⟨p, i⟩)) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Total number of unary color predicates for a fixed profile `(ℓ, s)`. -/
private noncomputable def numProfileColors (P : Params) (ℓ : ℕ)
    (s : Fin (ℓ + 1) → HostSort3) : ℕ :=
  Fintype.card (ProfileColorIdx P ℓ s)

/-- Canonical numbering of `ProfileColorIdx P ℓ s` by `Fin (numProfileColors P ℓ s)`. -/
private noncomputable def profileColorEquiv (P : Params) (ℓ : ℕ)
    (s : Fin (ℓ + 1) → HostSort3) :
    ProfileColorIdx P ℓ s ≃ Fin (numProfileColors P ℓ s) :=
  Fintype.equivFin (ProfileColorIdx P ℓ s)

/-- Evaluate a `ProfileColoring` at a structured `ProfileColorIdx`. -/
private def evalProfileColorIdx {P : Params} {ℓ : ℕ} {s : Fin (ℓ + 1) → HostSort3} {V : Type*}
    (pc : ProfileColoring P ℓ s V) : ProfileColorIdx P ℓ s → Set V
  | .uX => pc.uX
  | .uOut => pc.uOut
  | .aLayer m i => pc.aLayer m i
  | .bLayer m i => pc.bLayer m i
  | .wLayer p i => pc.wLayer p i
  | .rLayer p i => pc.rLayer p i

/-- Pack a `ProfileColoring` into a flat `Fin (numProfileColors P ℓ s) → Set V` coloring. -/
private noncomputable def packProfileColoring {P : Params} {ℓ : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {V : Type*} (pc : ProfileColoring P ℓ s V) :
    Fin (numProfileColors P ℓ s) → Set V :=
  fun c => evalProfileColorIdx pc ((profileColorEquiv P ℓ s).symm c)

@[simp]
private theorem packProfileColoring_apply {P : Params} {ℓ : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {V : Type*} (pc : ProfileColoring P ℓ s V) (idx : ProfileColorIdx P ℓ s) :
    packProfileColoring pc (profileColorEquiv P ℓ s idx) = evalProfileColorIdx pc idx := by
  simp [packProfileColoring]

end ProfileColorPacking

section HostRelationFormulas

private theorem HostSort3.arity_pos (P : Params) (s : HostSort3) : 0 < s.arity P := by
  cases s with
  | p0 => simp [HostSort3.arity]
  | pS => have := P.two_le_K; simp [HostSort3.arity]; omega
  | pTop => have := P.two_le_K; simp [HostSort3.arity]; omega

private theorem thetaSet_mem_SFamily_iff {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    (z : P.Idx → Fin n) :
    P.thetaSet G z ∈ P.SFamily G k ↔ Params.RealK G k (P.thetaSet G z) :=
  ⟨fun h => h.1, fun h => ⟨h, z, rfl⟩⟩

private theorem mem_SFamily_iff_exists_finK {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    (X : Finset (Fin n)) :
    X ∈ P.SFamily G k ↔
      ∃ z : Fin P.K → Fin n,
        Params.RealK G k (P.thetaSet G (z ∘ P.idxEquiv.symm)) ∧
        P.thetaSet G (z ∘ P.idxEquiv.symm) = X := by
  constructor
  · rintro ⟨hR, z', rfl⟩
    refine ⟨z' ∘ P.idxEquiv, ?_, ?_⟩
    · simpa [Function.comp_assoc] using hR
    · simp [Function.comp_assoc]
  · rintro ⟨z, hR, rfl⟩
    exact ⟨hR, z ∘ P.idxEquiv.symm, rfl⟩

/-- Bounded formula for `y ∈ θ(G; z)`. -/
private noncomputable def thetaBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params)
    (y : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  finAnd (fun r : Fin P.Q₀ =>
    finOr (fun i : Fin (P.L - 1) => adjBF (z (P.idxEquiv.symm (r, i))) y))

private theorem realize_thetaBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (y : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (thetaBF P y z).Realize v xs ↔
      y.realize (Sum.elim v xs) ∈
        P.thetaSet G ((fun j => (z j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm) := by
  let _ := coloredGraphStructure G col
  simp only [thetaBF, realize_finAnd, realize_finOr, realize_adjBF, Params.mem_thetaSet,
    Function.comp_apply]

/-- Bounded formula `σ_k(z)` expressing `Real_k(θ(G; z))` (for `k ≥ 1`). -/
private noncomputable def sigmaBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) (k : ℕ)
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  exN 1 (thetaBF P (newVar 0) (fun j => liftTerm 1 (z j))) ⊓
  allN k (exN k (
    finAnd (fun i : Fin k => finAnd (fun j : Fin k =>
      if i < j then (eqBF (newVar i) (newVar j)).not else ⊤)) ⊓
    finAnd (fun i : Fin k => finAnd (fun s : Fin k =>
      (adjBF (newVar i) (liftTerm k (newVar s))).iff
        (thetaBF P (liftTerm k (newVar s)) (fun j => liftTerm k (liftTerm k (z j))))))))

private theorem realize_sigmaBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (sigmaBF P k z).Realize v xs ↔
      Params.RealK G k (P.thetaSet G ((fun j => (z j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm)) := by
  let _ := coloredGraphStructure G col
  set X : Finset (Fin n) :=
    P.thetaSet G ((fun j => (z j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm)
  have hlt_inj : ∀ as : Fin k → Fin n,
      (∀ i j : Fin k, (if i < j then ¬ as i = as j else True)) ↔ Function.Injective as := by
    intro as
    constructor
    · intro h i j hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact absurd hij (by simpa [hlt] using h i j)
      · exact heq
      · exact absurd hij.symm (by simpa [hgt] using h j i)
    · intro hinj i j
      split_ifs with hlt
      intro heq
      exact hlt.ne (hinj heq)
  simp only [sigmaBF, Params.RealK, FirstOrder.Language.BoundedFormula.realize_inf, realize_exN,
    realize_allN, realize_finAnd, FirstOrder.Language.BoundedFormula.realize_iff, realize_adjBF,
    realize_thetaBF, realize_liftTerm, realize_newVar]
  have hpart1 :
      (∃ ys : Fin 1 → Fin n, ys 0 ∈ X) ↔ X.Nonempty := by
    constructor
    · rintro ⟨ys, hys⟩; exact ⟨ys 0, hys⟩
    · rintro ⟨y, hy⟩; exact ⟨fun _ => y, hy⟩
  have hpart2 :
      (∀ ys : Fin k → Fin n, ∃ as : Fin k → Fin n,
        (∀ i j : Fin k, (if i < j then (eqBF (k := N_col) (α := α) (n := m + k + k)
          (newVar i) (newVar j)).not else ⊤).Realize v
            (Fin.append (Fin.append xs ys) as)) ∧
        ∀ i s : Fin k, G.Adj (as i) (ys s) ↔ ys s ∈ X) ↔
      (∀ Y : Finset (Fin n), 1 ≤ Y.card → Y.card ≤ k →
        k ≤ (by classical exact (Finset.univ.filter
          (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X)).card)) := by
    have hneq_simp : ∀ (ys as : Fin k → Fin n),
        (∀ i j : Fin k, (if i < j then (eqBF (k := N_col) (α := α) (n := m + k + k)
          (newVar i) (newVar j)).not else ⊤).Realize v
            (Fin.append (Fin.append xs ys) as)) ↔ Function.Injective as := by
      intro ys as
      rw [← hlt_inj as]
      refine forall₂_congr fun i j => ?_
      split_ifs with hij
      · simp [FirstOrder.Language.BoundedFormula.realize_not, realize_eqBF]
      · simp
    constructor
    · intro h Y hY1 hYk
      classical
      have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
      rcases hYne with ⟨y₀, hy₀⟩
      let e : Y ≃ Fin Y.card := Fintype.equivFinOfCardEq (Fintype.card_coe Y)
      let ys : Fin k → Fin n := fun s =>
        if hs : s.val < Y.card then (e.symm ⟨s.val, hs⟩).val else y₀
      have hsurj : ∀ y ∈ Y, ∃ s : Fin k, ys s = y := by
        intro y hy
        let j : Fin Y.card := e ⟨y, hy⟩
        refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hYk⟩, ?_⟩
        simp only [ys, j.isLt, dite_true, Fin.eta]
        exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)
      rcases h ys with ⟨as, hdist, hmatch⟩
      have hinj : Function.Injective as := (hneq_simp ys as).mp hdist
      have hsub : Finset.univ.image as ⊆
          Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X) := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun y hy => ?_⟩
        rcases hsurj y hy with ⟨s, rfl⟩
        exact hmatch i s
      calc k = (Finset.univ : Finset (Fin k)).card := by simp
        _ = (Finset.univ.image as).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X)).card :=
            Finset.card_le_card hsub
    · intro hR ys
      classical
      let Y : Finset (Fin n) := Finset.univ.image ys
      have hYne : Y.Nonempty := ⟨ys ⟨0, hk⟩, Finset.mem_image_of_mem ys (Finset.mem_univ _)⟩
      have hY1 : 1 ≤ Y.card := Finset.one_le_card.mpr hYne
      have hYk : Y.card ≤ k := by
        calc Y.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      have hcard : k ≤ (Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X)).card :=
        hR Y hY1 hYk
      rcases Finset.exists_subset_card_eq hcard with ⟨A, hAsub, hAcard⟩
      let e : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simp [hAcard])).symm
      let as : Fin k → Fin n := fun i => (e i).val
      have hinj : Function.Injective as := Subtype.val_injective.comp e.injective
      refine ⟨as, (hneq_simp ys as).mpr hinj, fun i s => ?_⟩
      have hmem : as i ∈ Finset.univ.filter (fun a : Fin n => ∀ y ∈ Y, G.Adj a y ↔ y ∈ X) :=
        hAsub (e i).prop
      exact (Finset.mem_filter.mp hmem).2 (ys s) (Finset.mem_image_of_mem ys (Finset.mem_univ s))
  exact and_congr hpart1 hpart2

/-- Bounded formula for `θ(G; z₁) ⊆ θ(G; z₂)`. -/
private noncomputable def subsetThetaBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params)
    (z₁ z₂ : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  allN 1 ((thetaBF P (newVar 0) (fun j => liftTerm 1 (z₁ j))).imp
    (thetaBF P (newVar 0) (fun j => liftTerm 1 (z₂ j))))

private theorem realize_subsetThetaBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (z₁ z₂ : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (subsetThetaBF P z₁ z₂).Realize v xs ↔
      P.thetaSet G ((fun j => (z₁ j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm) ⊆
        P.thetaSet G ((fun j => (z₂ j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm) := by
  let _ := coloredGraphStructure G col
  simp only [subsetThetaBF, realize_allN, FirstOrder.Language.BoundedFormula.realize_imp,
    realize_thetaBF, realize_liftTerm, realize_newVar, Finset.subset_iff]
  exact ⟨fun h y hy => h (fun _ => y) hy, fun h ys hys => h hys⟩

/-- Bounded formula for `θ(G; z₁) = θ(G; z₂)`. -/
private noncomputable def eqThetaBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params)
    (z₁ z₂ : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  subsetThetaBF P z₁ z₂ ⊓ subsetThetaBF P z₂ z₁

private theorem realize_eqThetaBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (z₁ z₂ : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (eqThetaBF P z₁ z₂).Realize v xs ↔
      P.thetaSet G ((fun j => (z₁ j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm) =
        P.thetaSet G ((fun j => (z₂ j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm) := by
  let _ := coloredGraphStructure G col
  simp only [eqThetaBF, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_subsetThetaBF, Finset.Subset.antisymm_iff]

/-- Bounded formula for `θ(G; z₁) ⊂ θ(G; z₂)`. -/
private noncomputable def ssubsetThetaBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params)
    (z₁ z₂ : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  subsetThetaBF P z₁ z₂ ⊓ (subsetThetaBF P z₂ z₁).not

private theorem realize_ssubsetThetaBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (z₁ z₂ : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (ssubsetThetaBF P z₁ z₂).Realize v xs ↔
      P.thetaSet G ((fun j => (z₁ j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm) ⊂
        P.thetaSet G ((fun j => (z₂ j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm) := by
  let _ := coloredGraphStructure G col
  simp only [ssubsetThetaBF, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not, realize_subsetThetaBF, Finset.ssubset_def]

/-- Bounded formula for `θ(G; z) ⊆ nbrs G u`. -/
private noncomputable def subsetNbrsBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params)
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (u : (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  allN 1 ((thetaBF P (newVar 0) (fun j => liftTerm 1 (z j))).imp
    (adjBF (liftTerm 1 u) (newVar 0)))

private theorem realize_subsetNbrsBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (u : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (subsetNbrsBF P z u).Realize v xs ↔
      P.thetaSet G ((fun j => (z j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm) ⊆
        Params.nbrs G (u.realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G col
  simp only [subsetNbrsBF, realize_allN, FirstOrder.Language.BoundedFormula.realize_imp,
    realize_thetaBF, realize_adjBF, realize_liftTerm, realize_newVar, Finset.subset_iff,
    Params.mem_nbrs]
  exact ⟨fun h y hy => h (fun _ => y) hy, fun h ys hys => h hys⟩

/-- Bounded formula for `P.E_res G k u w`. -/
private noncomputable def eResBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) (k : ℕ)
    (u w : (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  adjBF u w ⊓
    (exN P.K (sigmaBF P k newVar ⊓
      thetaBF P (liftTerm P.K w) newVar ⊓
      subsetNbrsBF P newVar (liftTerm P.K u))).not

private theorem realize_eResBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (u w : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (eResBF P k u w).Realize v xs ↔
      P.E_res G k (u.realize (Sum.elim v xs)) (w.realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G col
  simp only [eResBF, Params.E_res, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not, realize_adjBF, realize_exN,
    realize_sigmaBF P hk, realize_thetaBF, realize_subsetNbrsBF, realize_liftTerm, realize_newVar]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨z, ⟨hR, hmem⟩, hsub⟩
    exact ⟨P.thetaSet G (z ∘ P.idxEquiv.symm), ⟨hR, z ∘ P.idxEquiv.symm, rfl⟩, hmem, hsub⟩
  · rintro ⟨X, hX, hmem, hsub⟩
    rcases (mem_SFamily_iff_exists_finK X).mp hX with ⟨z, hR, rfl⟩
    exact ⟨z, ⟨hR, hmem⟩, hsub⟩

/-- Bounded formula for `(P.E_res_offdiag G k).Adj u w`. -/
private noncomputable def eResOffdiagBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) (k : ℕ)
    (u w : (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  (eqBF u w).not ⊓ (eResBF P k u w ⊔ eResBF P k w u)

private theorem realize_eResOffdiagBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (u w : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (eResOffdiagBF P k u w).Realize v xs ↔
      (P.E_res_offdiag G k).Adj (u.realize (Sum.elim v xs)) (w.realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G col
  simp only [eResOffdiagBF, Params.E_res_offdiag, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_sup, FirstOrder.Language.BoundedFormula.realize_not,
    realize_eqBF, realize_eResBF P hk]

/-- Bounded formula for `P.I_min G k w (θ(G; z))`. -/
private noncomputable def iMinBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) (k : ℕ)
    (w : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  sigmaBF P k z ⊓
    thetaBF P w z ⊓
    (exN P.K (sigmaBF P k newVar ⊓
      thetaBF P (liftTerm P.K w) newVar ⊓
      ssubsetThetaBF P newVar (fun j => liftTerm P.K (z j)))).not

private theorem realize_iMinBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (w : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (iMinBF P k w z).Realize v xs ↔
      P.I_min G k (w.realize (Sum.elim v xs))
        (P.thetaSet G ((fun j => (z j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm)) := by
  let _ := coloredGraphStructure G col
  simp only [iMinBF, Params.I_min, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not, realize_exN, realize_sigmaBF P hk,
    realize_thetaBF, realize_ssubsetThetaBF, realize_liftTerm, realize_newVar,
    thetaSet_mem_SFamily_iff]
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨z', ⟨hR, hmem⟩, hsub⟩
    exact ⟨P.thetaSet G (z' ∘ P.idxEquiv.symm), ⟨hR, z' ∘ P.idxEquiv.symm, rfl⟩, hmem, hsub⟩
  · rintro ⟨Y, hY, hmem, hsub⟩
    rcases (mem_SFamily_iff_exists_finK Y).mp hY with ⟨z', hR, rfl⟩
    exact ⟨z', ⟨hR, hmem⟩, hsub⟩

/-- Bounded formula for `P.J_max G k u (θ(G; z))`. -/
private noncomputable def jMaxBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) (k : ℕ)
    (u : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  sigmaBF P k z ⊓
    subsetNbrsBF P z u ⊓
    (exN P.K (sigmaBF P k newVar ⊓
      ssubsetThetaBF P (fun j => liftTerm P.K (z j)) newVar ⊓
      subsetNbrsBF P newVar (liftTerm P.K u))).not

private theorem realize_jMaxBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (u : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (z : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (jMaxBF P k u z).Realize v xs ↔
      P.J_max G k (u.realize (Sum.elim v xs))
        (P.thetaSet G ((fun j => (z j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm)) := by
  let _ := coloredGraphStructure G col
  simp only [jMaxBF, Params.J_max, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not, realize_exN, realize_sigmaBF P hk,
    realize_subsetNbrsBF, realize_ssubsetThetaBF, realize_liftTerm, realize_newVar,
    thetaSet_mem_SFamily_iff]
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨z', ⟨hR, hssub⟩, hsub⟩
    exact ⟨P.thetaSet G (z' ∘ P.idxEquiv.symm), ⟨hR, z' ∘ P.idxEquiv.symm, rfl⟩, hssub, hsub⟩
  · rintro ⟨X', hX', hssub, hsub⟩
    rcases (mem_SFamily_iff_exists_finK X').mp hX' with ⟨z', hR, rfl⟩
    exact ⟨z', ⟨hR, hssub⟩, hsub⟩

/-- Bounded formula for `P.H_cov G k (θ(G; z₁)) (θ(G; z₂))`. -/
private noncomputable def hCovBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) (k : ℕ)
    (z₁ z₂ : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage N_col).BoundedFormula α m :=
  sigmaBF P k z₁ ⊓
    sigmaBF P k z₂ ⊓
    ssubsetThetaBF P z₁ z₂ ⊓
    (exN P.K (sigmaBF P k newVar ⊓
      ssubsetThetaBF P (fun j => liftTerm P.K (z₁ j)) newVar ⊓
      ssubsetThetaBF P newVar (fun j => liftTerm P.K (z₂ j)))).not

private theorem realize_hCovBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (z₁ z₂ : Fin P.K → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (hCovBF P k z₁ z₂).Realize v xs ↔
      P.H_cov G k
        (P.thetaSet G ((fun j => (z₁ j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm))
        (P.thetaSet G ((fun j => (z₂ j).realize (Sum.elim v xs)) ∘ P.idxEquiv.symm)) := by
  let _ := coloredGraphStructure G col
  simp only [hCovBF, Params.H_cov, FirstOrder.Language.BoundedFormula.realize_inf,
    FirstOrder.Language.BoundedFormula.realize_not, realize_exN, realize_sigmaBF P hk,
    realize_ssubsetThetaBF, realize_liftTerm, realize_newVar, thetaSet_mem_SFamily_iff]
  rw [and_assoc, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨z', ⟨hR, h1⟩, h2⟩
    exact ⟨P.thetaSet G (z' ∘ P.idxEquiv.symm), ⟨hR, z' ∘ P.idxEquiv.symm, rfl⟩, h1, h2⟩
  · rintro ⟨Z, hZ, h1, h2⟩
    rcases (mem_SFamily_iff_exists_finK Z).mp hZ with ⟨z', hR, rfl⟩
    exact ⟨z', ⟨hR, h1⟩, h2⟩

/-- Bounded formula for `s.EqRep P G k c c'`. -/
private noncomputable def eqRepBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) (k : ℕ) :
    (s : HostSort3) →
    (Fin (s.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) →
    (Fin (s.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) →
    (coloredGraphLanguage N_col).BoundedFormula α m
  | .p0, c, c' => eqBF (c ⟨0, by simp [HostSort3.arity]⟩) (c' ⟨0, by simp [HostSort3.arity]⟩)
  | .pS, c, c' => sigmaBF P k c ⊓ sigmaBF P k c' ⊓ eqThetaBF P c c'
  | .pTop, c, c' => sigmaBF P k c ⊓ sigmaBF P k c' ⊓ eqThetaBF P c c'

private theorem realize_eqRepBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (s : HostSort3)
    (c c' : Fin (s.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (eqRepBF P k s c c').Realize v xs ↔
      s.EqRep P G k
        (fun i => (c i).realize (Sum.elim v xs))
        (fun i => (c' i).realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G col
  cases s with
  | p0 =>
    dsimp only [HostSort3.arity] at c c'
    simp only [eqRepBF, realize_eqBF, HostSort3.EqRep, HostSort3.ValidRep, HostSort3.decode]
    constructor
    · intro h; exact ⟨trivial, trivial, congrArg HostVertex.vtx h⟩
    · rintro ⟨_, _, h⟩; exact HostVertex.vtx.inj h
  | pS =>
    dsimp only [HostSort3.arity] at c c'
    simp only [eqRepBF, FirstOrder.Language.BoundedFormula.realize_inf, HostSort3.EqRep,
      HostSort3.ValidRep, HostSort3.decode, thetaSet_mem_SFamily_iff]
    rw [realize_sigmaBF P hk, realize_sigmaBF P hk, realize_eqThetaBF]
    constructor
    · rintro ⟨⟨h1, h2⟩, heq⟩
      refine ⟨h1, h2, ?_⟩
      congr 1
      exact Subtype.ext heq
    · rintro ⟨h1, h2, heq⟩
      exact ⟨⟨h1, h2⟩, congrArg Subtype.val (HostVertex.set.inj heq)⟩
  | pTop =>
    dsimp only [HostSort3.arity] at c c'
    simp only [eqRepBF, FirstOrder.Language.BoundedFormula.realize_inf, HostSort3.EqRep,
      HostSort3.ValidRep, HostSort3.decode, thetaSet_mem_SFamily_iff]
    rw [realize_sigmaBF P hk, realize_sigmaBF P hk, realize_eqThetaBF]
    constructor
    · rintro ⟨⟨h1, h2⟩, heq⟩
      refine ⟨h1, h2, ?_⟩
      congr 1
      exact Subtype.ext heq
    · rintro ⟨h1, h2, heq⟩
      exact ⟨⟨h1, h2⟩, congrArg Subtype.val (HostVertex.top.inj heq)⟩

/-- Bounded formula for `s.AdjRep P G k s' c c'`. -/
private noncomputable def adjRepBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) (k : ℕ) :
    (s s' : HostSort3) →
    (Fin (s.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) →
    (Fin (s'.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) →
    (coloredGraphLanguage N_col).BoundedFormula α m
  | .p0, .p0, c, c' =>
      eResOffdiagBF P k (c ⟨0, by simp [HostSort3.arity]⟩) (c' ⟨0, by simp [HostSort3.arity]⟩)
  | .p0, .pS, c, c' => iMinBF P k (c ⟨0, by simp [HostSort3.arity]⟩) c'
  | .pS, .p0, c, c' => iMinBF P k (c' ⟨0, by simp [HostSort3.arity]⟩) c
  | .p0, .pTop, c, c' => jMaxBF P k (c ⟨0, by simp [HostSort3.arity]⟩) c'
  | .pTop, .p0, c, c' => jMaxBF P k (c' ⟨0, by simp [HostSort3.arity]⟩) c
  | .pS, .pS, c, c' => hCovBF P k c c' ⊔ hCovBF P k c' c
  | .pS, .pTop, c, c' => sigmaBF P k c ⊓ sigmaBF P k c' ⊓ eqThetaBF P c c'
  | .pTop, .pS, c, c' => sigmaBF P k c ⊓ sigmaBF P k c' ⊓ eqThetaBF P c c'
  | .pTop, .pTop, _, _ => ⊥

private theorem realize_adjRepBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (s s' : HostSort3)
    (c : Fin (s.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (c' : Fin (s'.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (adjRepBF P k s s' c c').Realize v xs ↔
      s.AdjRep P G k s'
        (fun i => (c i).realize (Sum.elim v xs))
        (fun i => (c' i).realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G col
  cases s <;> cases s' <;> dsimp only [HostSort3.arity] at c c'
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj, realize_eResOffdiagBF P hk]
    exact ⟨fun h => ⟨trivial, trivial, h⟩, fun ⟨_, _, h⟩ => h⟩
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj]
    rw [realize_iMinBF P hk]
    exact ⟨fun h => ⟨trivial, h.1, h⟩, fun ⟨_, _, h⟩ => h⟩
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj]
    rw [realize_jMaxBF P hk]
    exact ⟨fun h => ⟨trivial, h.1, h⟩, fun ⟨_, _, h⟩ => h⟩
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj]
    rw [realize_iMinBF P hk]
    exact ⟨fun h => ⟨h.1, trivial, h⟩, fun ⟨_, _, h⟩ => h⟩
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj, FirstOrder.Language.BoundedFormula.realize_sup]
    rw [realize_hCovBF P hk, realize_hCovBF P hk]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.1, Or.inl h⟩
      · exact ⟨h.2.1, h.1, Or.inr h⟩
    · rintro ⟨_, _, h⟩; exact h
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj, FirstOrder.Language.BoundedFormula.realize_inf,
      thetaSet_mem_SFamily_iff]
    rw [realize_sigmaBF P hk, realize_sigmaBF P hk, realize_eqThetaBF]
    constructor
    · rintro ⟨⟨h1, h2⟩, heq⟩; exact ⟨h1, h2, heq.symm⟩
    · rintro ⟨h1, h2, heq⟩; exact ⟨⟨h1, h2⟩, heq.symm⟩
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj]
    rw [realize_jMaxBF P hk]
    exact ⟨fun h => ⟨h.1, trivial, h⟩, fun ⟨_, _, h⟩ => h⟩
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj, FirstOrder.Language.BoundedFormula.realize_inf,
      thetaSet_mem_SFamily_iff]
    rw [realize_sigmaBF P hk, realize_sigmaBF P hk, realize_eqThetaBF]
    constructor
    · rintro ⟨⟨h1, h2⟩, heq⟩; exact ⟨h1, h2, heq⟩
    · rintro ⟨h1, h2, heq⟩; exact ⟨⟨h1, h2⟩, heq⟩
  · simp only [adjRepBF, HostSort3.AdjRep, HostSort3.ValidRep, HostSort3.decode,
      hostSimp, hostSimpAdj, FirstOrder.Language.BoundedFormula.realize_bot]
    exact ⟨False.elim, fun ⟨_, _, h⟩ => h⟩

/-- Bounded formula for `s.BindMem P G x y`. -/
private noncomputable def bindMemBF {N_col : ℕ} {α : Type*} {m : ℕ} (P : Params) :
    (s : HostSort3) →
    (coloredGraphLanguage N_col).Term (α ⊕ Fin m) →
    (Fin (s.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m)) →
    (coloredGraphLanguage N_col).BoundedFormula α m
  | .p0, x, y => eqBF (y ⟨0, by simp [HostSort3.arity]⟩) x
  | .pS, x, y => thetaBF P x y
  | .pTop, x, y => thetaBF P x y

private theorem realize_bindMemBF {N_col : ℕ} {α : Type*} {m n : ℕ} (P : Params)
    (G : PRGraph (Fin n)) (col : Fin N_col → Set (Fin n))
    (s : HostSort3)
    (x : (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (y : Fin (s.arity P) → (coloredGraphLanguage N_col).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G col
    (bindMemBF P s x y).Realize v xs ↔
      s.BindMem P G (x.realize (Sum.elim v xs)) (fun i => (y i).realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G col
  cases s with
  | p0 => exact realize_eqBF G col _ _ v xs
  | pS => exact realize_thetaBF P G col x y v xs
  | pTop => exact realize_thetaBF P G col x y v xs

end HostRelationFormulas

section ProfileFormulas

/-- Bounded formula for `SemNonConst P k ℓ s G pc p c`. -/
private noncomputable def nonConstBF {α : Type*} {m : ℕ} (P : Params) (k ℓ : ℕ)
    (s : Fin (ℓ + 1) → HostSort3) (p : Fin (ℓ + 1))
    (c : Fin ((s p).arity P) → (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage (numProfileColors P ℓ s)).BoundedFormula α m :=
  (exN ((s p).arity P) (
    finAnd (fun i : Fin ((s p).arity P) =>
      colBF (profileColorEquiv P ℓ s (.rLayer p i)) (newVar i)) ⊓
    eqRepBF P k (s p) (fun i => liftTerm ((s p).arity P) (c i)) newVar)).not

private theorem realize_nonConstBF {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) (s : Fin (ℓ + 1) → HostSort3)
    (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (p : Fin (ℓ + 1))
    (c : Fin ((s p).arity P) → (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G (packProfileColoring pc)
    (nonConstBF P k ℓ s p c).Realize v xs ↔
      SemNonConst P k ℓ s G pc p (fun i => (c i).realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G (packProfileColoring pc)
  simp only [nonConstBF, SemNonConst, FirstOrder.Language.BoundedFormula.realize_not,
    realize_exN, FirstOrder.Language.BoundedFormula.realize_inf, realize_finAnd,
    realize_colBF, realize_eqRepBF P hk, realize_liftTerm, realize_newVar,
    packProfileColoring_apply, evalProfileColorIdx]

/-- Bounded formula for `SemBindL P ℓ s G pc x y`. -/
private noncomputable def bindLBF {α : Type*} {m : ℕ} (P : Params) (ℓ : ℕ)
    (s : Fin (ℓ + 1) → HostSort3)
    (x : (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
    (y : Fin ((s 0).arity P) → (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage (numProfileColors P ℓ s)).BoundedFormula α m :=
  colBF (profileColorEquiv P ℓ s .uX) x ⊓
  bindMemBF P (s 0) x y ⊓
  allN 1 ((colBF (profileColorEquiv P ℓ s .uX) (newVar 0) ⊓
    bindMemBF P (s 0) (newVar 0) (fun i => liftTerm 1 (y i))).imp
      (eqBF (newVar 0) (liftTerm 1 x)))

private theorem realize_bindLBF {α : Type*} {m n : ℕ} (P : Params) (ℓ : ℕ)
    (s : Fin (ℓ + 1) → HostSort3)
    (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (x : (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
    (y : Fin ((s 0).arity P) → (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G (packProfileColoring pc)
    (bindLBF P ℓ s x y).Realize v xs ↔
      SemBindL P ℓ s G pc (x.realize (Sum.elim v xs)) (fun i => (y i).realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G (packProfileColoring pc)
  simp only [bindLBF, SemBindL, FirstOrder.Language.BoundedFormula.realize_inf,
    realize_colBF, realize_bindMemBF, realize_allN,
    FirstOrder.Language.BoundedFormula.realize_imp, realize_eqBF,
    realize_liftTerm, realize_newVar, packProfileColoring_apply, evalProfileColorIdx]
  rw [and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h x' hx' hmem
    exact h (fun _ => x') ⟨hx', hmem⟩
  · rintro h ys ⟨hx', hmem⟩
    exact h (ys 0) hx' hmem

/-- Recursive tail formula for `SemPsiStep`, quantifying `r` remaining intermediate tuples
starting after step `p0` (`p0 + r = ℓ - 1`). -/
private noncomputable def psiStepTail {α : Type*} (P : Params) (k ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (s : Fin (ℓ + 1) → HostSort3) :
    (r : ℕ) → {m : ℕ} → (p0 : ℕ) → (hpr : p0 + r = ℓ - 1) →
    (Fin ((s ⟨p0, by omega⟩).arity P) →
      (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m)) →
    (Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) →
      (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m)) →
    (coloredGraphLanguage (numProfileColors P ℓ s)).BoundedFormula α m
  | 0, _, p0, _, cPrev, cL =>
      adjRepBF P k (s ⟨p0, by omega⟩) (s ⟨ℓ, Nat.lt_succ_self ℓ⟩) cPrev cL
  | r' + 1, _, p0, hpr, cPrev, cL =>
      let p : Fin (ℓ - 1) := ⟨p0, by omega⟩
      let a := (s ⟨p0 + 1, by omega⟩).arity P
      exN a (
        finAnd (fun i : Fin a => colBF (profileColorEquiv P ℓ s (.wLayer p i)) (newVar i)) ⊓
        nonConstBF P k ℓ s ⟨p0 + 1, by omega⟩ newVar ⊓
        adjRepBF P k (s ⟨p0, by omega⟩) (s ⟨p0 + 1, by omega⟩)
          (fun i => liftTerm a (cPrev i)) newVar ⊓
        psiStepTail P k ℓ hℓ s r' (p0 + 1) (by omega) newVar (fun i => liftTerm a (cL i)))

/-- Semantic recursive tail matching `psiStepTail`. -/
private def SemPsiTail (P : Params) (k ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n)) :
    (r p0 : ℕ) → (hpr : p0 + r = ℓ - 1) →
    (Fin ((s ⟨p0, by omega⟩).arity P) → Fin n) →
    (Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Fin n) → Prop
  | 0, p0, _, cPrev, cL =>
      (s ⟨p0, by omega⟩).AdjRep P G k (s ⟨ℓ, Nat.lt_succ_self ℓ⟩) cPrev cL
  | r' + 1, p0, hpr, cPrev, cL =>
      ∃ cNext : Fin ((s ⟨p0 + 1, by omega⟩).arity P) → Fin n,
        (∀ i, cNext i ∈ pc.wLayer ⟨p0, by omega⟩ i) ∧
        SemNonConst P k ℓ s G pc ⟨p0 + 1, by omega⟩ cNext ∧
        (s ⟨p0, by omega⟩).AdjRep P G k (s ⟨p0 + 1, by omega⟩) cPrev cNext ∧
        SemPsiTail P k ℓ hℓ s G pc r' (p0 + 1) (by omega) cNext cL

private theorem realize_psiStepTail {α : Type*} (P : Params)
    {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (r : ℕ) :
    ∀ {m : ℕ} (p0 : ℕ) (hpr : p0 + r = ℓ - 1)
      (cPrev : Fin ((s ⟨p0, by omega⟩).arity P) →
        (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
      (cL : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) →
        (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
      (v : α → Fin n) (xs : Fin m → Fin n),
      letI := coloredGraphStructure G (packProfileColoring pc)
      (psiStepTail P k ℓ hℓ s r p0 hpr cPrev cL).Realize v xs ↔
        SemPsiTail P k ℓ hℓ s G pc r p0 hpr
          (fun i => (cPrev i).realize (Sum.elim v xs))
          (fun i => (cL i).realize (Sum.elim v xs)) := by
  induction r with
  | zero =>
    intro m p0 hpr cPrev cL v xs
    let _ := coloredGraphStructure G (packProfileColoring pc)
    exact realize_adjRepBF P hk G (packProfileColoring pc)
      (s ⟨p0, by omega⟩) (s ⟨ℓ, Nat.lt_succ_self ℓ⟩) cPrev cL v xs
  | succ r' ih =>
    intro m p0 hpr cPrev cL v xs
    let _ := coloredGraphStructure G (packProfileColoring pc)
    simp only [psiStepTail, SemPsiTail, realize_exN,
      FirstOrder.Language.BoundedFormula.realize_inf, realize_finAnd, realize_colBF,
      realize_nonConstBF P hk, realize_adjRepBF P hk, ih,
      realize_liftTerm, realize_newVar, packProfileColoring_apply, evalProfileColorIdx]
    exact exists_congr fun _ => by tauto

private theorem semPsiTail_succ_iff (P : Params) (k ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (s : Fin (ℓ + 1) → HostSort3) {n : ℕ} (G : PRGraph (Fin n))
    (pc : ProfileColoring P ℓ s (Fin n)) (d : ℕ) :
    ∀ (p0 : ℕ) (hpr : p0 + (d + 1) = ℓ - 1)
      (cPrev : Fin ((s ⟨p0, by omega⟩).arity P) → Fin n)
      (cL : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Fin n),
      SemPsiTail P k ℓ hℓ s G pc (d + 1) p0 hpr cPrev cL ↔
        ∃ mid : (p : Fin (ℓ - 1)) → Fin ((s ⟨p.val + 1, by omega⟩).arity P) → Fin n,
          (∀ p : Fin (ℓ - 1), p0 ≤ p.val →
            (∀ i, mid p i ∈ pc.wLayer p i) ∧
            SemNonConst P k ℓ s G pc ⟨p.val + 1, by omega⟩ (mid p)) ∧
          (s ⟨p0, by omega⟩).AdjRep P G k (s ⟨p0 + 1, by omega⟩) cPrev (mid ⟨p0, by omega⟩) ∧
          (∀ p : Fin (ℓ - 2), p0 ≤ p.val →
            (s ⟨p.val + 1, by omega⟩).AdjRep P G k (s ⟨p.val + 2, by omega⟩)
              (mid ⟨p.val, by omega⟩) (mid ⟨p.val + 1, by omega⟩)) ∧
          (s ⟨(ℓ - 2) + 1, by omega⟩).AdjRep P G k (s ⟨ℓ, Nat.lt_succ_self ℓ⟩)
            (mid ⟨ℓ - 2, by omega⟩) cL := by
  induction d with
  | zero =>
    intro p0 hpr cPrev cL
    have hp0 : p0 = ℓ - 2 := by omega
    subst hp0
    constructor
    · rintro ⟨cNext, hW, hNC, hAdj1, hAdj2⟩
      dsimp only [SemPsiTail] at hAdj2
      classical
      let v₀ : Fin n := cNext ⟨0, (s ⟨(ℓ - 2) + 1, by omega⟩).arity_pos P⟩
      let mid : (p : Fin (ℓ - 1)) → Fin ((s ⟨p.val + 1, by omega⟩).arity P) → Fin n :=
        Function.update (fun _ _ => v₀) ⟨ℓ - 2, by omega⟩ cNext
      have hmid_self : mid ⟨ℓ - 2, by omega⟩ = cNext := Function.update_self _ _ _
      refine ⟨mid, ?_, ?_, ?_, ?_⟩
      · intro p hp
        have hlt : ℓ - 2 < ℓ - 1 := by omega
        have hpeq : p = ⟨ℓ - 2, hlt⟩ := Fin.ext (by have := p.isLt; dsimp only; omega)
        clear hp
        subst hpeq
        simpa [hmid_self] using And.intro hW hNC
      · simpa [hmid_self] using hAdj1
      · intro p hp
        have := p.isLt
        omega
      · simpa [hmid_self] using hAdj2
    · rintro ⟨mid, hmid, hAdj1, _, hAdj2⟩
      have hlast := hmid ⟨ℓ - 2, by omega⟩ (le_refl _)
      exact ⟨mid ⟨ℓ - 2, by omega⟩, hlast.1, hlast.2, hAdj1, hAdj2⟩
  | succ d' ih =>
    intro p0 hpr cPrev cL
    constructor
    · rintro ⟨cNext, hW, hNC, hAdj1, hTail⟩
      rw [ih (p0 + 1) (by omega) cNext cL] at hTail
      rcases hTail with ⟨mid', hmid', hAdjNext, hChain', hEnd'⟩
      classical
      let mid : (p : Fin (ℓ - 1)) → Fin ((s ⟨p.val + 1, by omega⟩).arity P) → Fin n :=
        Function.update mid' ⟨p0, by omega⟩ cNext
      have hmid_self : mid ⟨p0, by omega⟩ = cNext := Function.update_self _ _ _
      have hmid_gt : ∀ p : Fin (ℓ - 1), p0 + 1 ≤ p.val → mid p = mid' p := by
        intro p hp
        refine Function.update_of_ne ?_ _ _
        intro h
        have hval := congrArg Fin.val h
        dsimp only at hval
        omega
      refine ⟨mid, ?_, ?_, ?_, ?_⟩
      · intro p hp
        by_cases hpeq : p.val = p0
        · have hlt : p0 < ℓ - 1 := by omega
          have hp' : p = ⟨p0, hlt⟩ := Fin.ext hpeq
          clear hp
          subst hp'
          simpa [hmid_self] using And.intro hW hNC
        · have hpgt : p0 + 1 ≤ p.val := by omega
          simpa [hmid_gt p hpgt] using hmid' p hpgt
      · simpa [hmid_self] using hAdj1
      · intro p hp
        by_cases hpeq : p.val = p0
        · have h2 : mid ⟨p.val + 1, by omega⟩ = mid' ⟨p.val + 1, by omega⟩ :=
            hmid_gt ⟨p.val + 1, by omega⟩ (by dsimp only; omega)
          rw [h2]
          cases p with
          | mk pv hpv =>
            dsimp only at hpeq hp ⊢
            clear hp
            subst hpeq
            simpa [hmid_self] using hAdjNext
        · have hpgt : p0 + 1 ≤ p.val := by omega
          rw [hmid_gt ⟨p.val, by omega⟩ (by dsimp only; omega),
              hmid_gt ⟨p.val + 1, by omega⟩ (by dsimp only; omega)]
          exact hChain' p hpgt
      · rw [hmid_gt ⟨ℓ - 2, by omega⟩ (by dsimp only; omega)]
        exact hEnd'
    · rintro ⟨mid, hmid, hAdj1, hChain, hEnd⟩
      have hfirst := hmid ⟨p0, by omega⟩ (le_refl _)
      refine ⟨mid ⟨p0, by omega⟩, hfirst.1, hfirst.2, hAdj1, ?_⟩
      rw [ih (p0 + 1) (by omega) (mid ⟨p0, by omega⟩) cL]
      refine ⟨mid, fun p hp => hmid p (by omega), ?_, fun p hp => hChain p (by omega), hEnd⟩
      exact hChain ⟨p0, by omega⟩ (le_refl _)

/-- Bounded formula for `SemPsiStep P k ℓ hℓ s G pc c0 cL`. -/
private noncomputable def psiStepBF {α : Type*} {m : ℕ} (P : Params) (k ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (s : Fin (ℓ + 1) → HostSort3)
    (c0 : Fin ((s 0).arity P) →
      (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
    (cL : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) →
      (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m)) :
    (coloredGraphLanguage (numProfileColors P ℓ s)).BoundedFormula α m :=
  psiStepTail P k ℓ hℓ s ((ℓ - 2) + 1) 0 (by omega) c0 cL

private theorem realize_psiStepBF {α : Type*} {m n : ℕ} (P : Params)
    {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3)
    (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n))
    (c0 : Fin ((s 0).arity P) →
      (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
    (cL : Fin ((s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) →
      (coloredGraphLanguage (numProfileColors P ℓ s)).Term (α ⊕ Fin m))
    (v : α → Fin n) (xs : Fin m → Fin n) :
    letI := coloredGraphStructure G (packProfileColoring pc)
    (psiStepBF P k ℓ hℓ s c0 cL).Realize v xs ↔
      SemPsiStep P k ℓ hℓ s G pc
        (fun i => (c0 i).realize (Sum.elim v xs))
        (fun i => (cL i).realize (Sum.elim v xs)) := by
  let _ := coloredGraphStructure G (packProfileColoring pc)
  rw [psiStepBF, realize_psiStepTail P hk ℓ hℓ s G pc ((ℓ - 2) + 1) 0 (by omega) c0 cL v xs,
    semPsiTail_succ_iff P k ℓ hℓ s G pc (ℓ - 2) 0 (by omega)]
  simp only [SemPsiStep, Nat.zero_le, forall_true_left]
  rfl

/-- Formula for `SemEtaDir P k ℓ hℓ s G pc (v xIdx) (v yIdx)` over `Fin 2`. -/
private noncomputable def etaDirBF (P : Params) (k ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (s : Fin (ℓ + 1) → HostSort3) (xIdx yIdx : Fin 2) :
    (coloredGraphLanguage (numProfileColors P ℓ s)).Formula (Fin 2) :=
  let a0 := (s 0).arity P
  let aL := (s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P
  let nA := (ℓ / 2 + 2) * a0
  let nB := (ℓ / 2 + 1) * aL
  let aT : Fin (ℓ / 2 + 2) → Fin a0 →
      (coloredGraphLanguage (numProfileColors P ℓ s)).Term (Fin 2 ⊕ Fin (0 + nA + nB)) :=
    fun m i => liftTerm nB (newVar (k := numProfileColors P ℓ s) (α := Fin 2) (n := 0) (m := nA)
      (finProdFinEquiv (m, i)))
  let bT : Fin (ℓ / 2 + 1) → Fin aL →
      (coloredGraphLanguage (numProfileColors P ℓ s)).Term (Fin 2 ⊕ Fin (0 + nA + nB)) :=
    fun m i => newVar (k := numProfileColors P ℓ s) (α := Fin 2) (n := 0 + nA) (m := nB)
      (finProdFinEquiv (m, i))
  exN nA (exN nB (
    bindLBF P ℓ s (fvar xIdx) (aT 0) ⊓
    bindLBF P ℓ s (fvar yIdx) (aT ⟨ℓ / 2 + 1, by omega⟩) ⊓
    finAnd (fun m : Fin (ℓ / 2 + 1) =>
      finAnd (fun i : Fin a0 =>
        colBF (profileColorEquiv P ℓ s (.aLayer m i)) (aT m.castSucc i)) ⊓
      nonConstBF P k ℓ s 0 (aT m.castSucc)) ⊓
    finAnd (fun i : Fin a0 =>
      colBF (profileColorEquiv P ℓ s (.aLayer 0 i)) (aT ⟨ℓ / 2 + 1, by omega⟩ i)) ⊓
    nonConstBF P k ℓ s 0 (aT ⟨ℓ / 2 + 1, by omega⟩) ⊓
    finAnd (fun m : Fin (ℓ / 2 + 1) =>
      finAnd (fun i : Fin aL =>
        colBF (profileColorEquiv P ℓ s (.bLayer m i)) (bT m i)) ⊓
      nonConstBF P k ℓ s ⟨ℓ, Nat.lt_succ_self ℓ⟩ (bT m) ⊓
      psiStepBF P k ℓ hℓ s (aT m.castSucc) (bT m) ⊓
      psiStepBF P k ℓ hℓ s (aT m.succ) (bT m))))

private theorem realize_etaDirBF (P : Params) {k : ℕ} (hk : 1 ≤ k) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (s : Fin (ℓ + 1) → HostSort3) {n : ℕ} (G : PRGraph (Fin n))
    (pc : ProfileColoring P ℓ s (Fin n)) (xIdx yIdx : Fin 2) (v : Fin 2 → Fin n) :
    RealizeIn G (packProfileColoring pc) (etaDirBF P k ℓ hℓ s xIdx yIdx) v ↔
      SemEtaDir P k ℓ hℓ s G pc (v xIdx) (v yIdx) := by
  let _ := coloredGraphStructure G (packProfileColoring pc)
  simp only [RealizeIn, FirstOrder.Language.Formula.Realize, etaDirBF, realize_exN,
    FirstOrder.Language.BoundedFormula.realize_inf, realize_finAnd, realize_colBF,
    realize_bindLBF, realize_nonConstBF P hk, realize_psiStepBF P hk,
    realize_liftTerm, realize_newVar, packProfileColoring_apply, evalProfileColorIdx]
  have hfvar : ∀ (i : Fin 2) (xs : Fin (0 + (ℓ / 2 + 2) * (s 0).arity P +
      (ℓ / 2 + 1) * (s ⟨ℓ, Nat.lt_succ_self ℓ⟩).arity P) → Fin n),
      (fvar (k := numProfileColors P ℓ s) i).realize (Sum.elim v xs) = v i :=
    fun _ _ => rfl
  simp only [hfvar]
  constructor
  · rintro ⟨as, bs, ⟨⟨⟨⟨⟨hB1, hB2⟩, hA⟩, hAend⟩, hNCend⟩, hB⟩⟩
    refine ⟨fun m i => as (finProdFinEquiv (m, i)),
      fun m i => bs (finProdFinEquiv (m, i)),
      hB1, hB2, hA, hAend, hNCend, fun m => ?_⟩
    rcases hB m with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨a, b, hB1, hB2, hA, hAend, hNCend, hB⟩
    refine ⟨fun idx => a (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2,
      fun idx => b (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, ?_⟩
    simp only [Equiv.symm_apply_apply]
    refine ⟨⟨⟨⟨⟨hB1, hB2⟩, hA⟩, hAend⟩, hNCend⟩, fun m => ?_⟩
    rcases hB m with ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

end ProfileFormulas

/-- **FO Encoding Master Theorem (Theorem 4.3 Step 6):**
For every fixed profile `(ℓ, s)` (`ℓ ≥ 2`) and threshold `k ≥ 1`, there exists a fixed
`GraphTransduction T` (depending only on `P, k, ℓ, s`) such that for every `G : PRGraph (Fin n)`
and every `ProfileColoring P ℓ s (Fin n)`, there is a coloring `col : Fin T.colors → Set (Fin n)`
whose domain realizes `pc.uOut` and whose edge formula realizes `SemEtaTr`. -/
theorem exists_profile_transduction (P : Params) (k : ℕ) (hk : 1 ≤ k)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3) :
    ∃ T : GraphTransduction,
      ∀ (n : ℕ) (G : PRGraph (Fin n)) (pc : ProfileColoring P ℓ s (Fin n)),
        ∃ col : Fin T.colors → Set (Fin n),
          (∀ x : Fin n, RealizeIn G col T.domain ![x] ↔ x ∈ pc.uOut) ∧
          (∀ x y : Fin n, RealizeIn G col T.edge ![x, y] ↔
            SemEtaTr P k ℓ hℓ s G pc x y) := by
  refine ⟨⟨numProfileColors P ℓ s,
    colBF (profileColorEquiv P ℓ s .uOut) (fvar 0),
    etaDirBF P k ℓ hℓ s 0 1 ⊔ etaDirBF P k ℓ hℓ s 1 0⟩, ?_⟩
  intro n G pc
  refine ⟨packProfileColoring pc, ?_, ?_⟩
  · intro x
    let _ := coloredGraphStructure G (packProfileColoring pc)
    simp only [RealizeIn, FirstOrder.Language.Formula.Realize, realize_colBF,
      packProfileColoring_apply, evalProfileColorIdx]
    rfl
  · intro x y
    let _ := coloredGraphStructure G (packProfileColoring pc)
    change FirstOrder.Language.BoundedFormula.Realize
      (etaDirBF P k ℓ hℓ s 0 1 ⊔ etaDirBF P k ℓ hℓ s 1 0) ![x, y] default ↔ _
    rw [FirstOrder.Language.BoundedFormula.realize_sup]
    have h1 := realize_etaDirBF P hk ℓ hℓ s G pc 0 1 ![x, y]
    have h2 := realize_etaDirBF P hk ℓ hℓ s G pc 1 0 ![x, y]
    simpa [RealizeIn, FirstOrder.Language.Formula.Realize, SemEtaTr] using or_congr h1 h2

end MS2601Conj16
