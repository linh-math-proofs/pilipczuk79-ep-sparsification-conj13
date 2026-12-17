module

public import Defs
public import Ramsey
public import FOBuilder
public import CNFPoset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# HostGraph: 4-Sort Host Graph, Uniform Biclique-Freeness, and Hasse EP Sparsifier

Formalization of Definition 4.2, Theorem 4.3 Step 1, and Section 5.1 (`(1) ⇒ (4)`):
- 4-sort vertex type `HostVertex P G k`, irreflexive host graph `hostSimp P G k`,
  reflexive host graph `hostRefl P G k`, and canonical `Fin`-indexed class `hostClassRefl P k C`.
- Theorem 4.3 Step 1 (`hostSimp_biclique_free`): uniform `K_{R, R}`-freeness of `hostSimp`.
- Section 5.1 (`hostClassRefl_isReflexive`, `hostClassRefl_epTransduces`): height-colored
  Hasse sparsifier with fixed equality-free, negation-free `∃⁺`-transduction `(ν, η)` that
  recovers every `G ∈ C` from `hostRefl P G k`.
-/

namespace MS2601Conj16

/-- The four sorts of vertices in `H_simp(G)` (Definition 4.2):
- `vtx v`: original vertex `v ∈ V(G)`,
- `loop u`: loop gadget for `(u, u) ∈ E_res(G)`,
- `set X`: poset node for `X ∈ S^(k)(G)`,
- `top X`: top gadget for `X ∈ S^(k)(G)`. -/
inductive HostVertex (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) : Type
  | vtx (v : Fin n) : HostVertex P G k
  | loop (u : {u : Fin n // P.E_res G k u u}) : HostVertex P G k
  | set (X : {X : Finset (Fin n) // X ∈ P.SFamily G k}) : HostVertex P G k
  | top (X : {X : Finset (Fin n) // X ∈ P.SFamily G k}) : HostVertex P G k

noncomputable instance instDecidableEqHostVertex (P : Params) {n : ℕ} (G : PRGraph (Fin n))
    (k : ℕ) : DecidableEq (HostVertex P G k) :=
  Classical.decEq _

noncomputable instance instFintypeHostVertex (P : Params) {n : ℕ} (G : PRGraph (Fin n))
    (k : ℕ) : Fintype (HostVertex P G k) := by
  classical
  let e : HostVertex P G k ≃
      (Fin n ⊕ {u : Fin n // P.E_res G k u u}) ⊕
      ({X : Finset (Fin n) // X ∈ P.SFamily G k} ⊕ {X : Finset (Fin n) // X ∈ P.SFamily G k}) :=
    { toFun
        | .vtx v => .inl (.inl v)
        | .loop u => .inl (.inr u)
        | .set X => .inr (.inl X)
        | .top X => .inr (.inr X)
      invFun
        | .inl (.inl v) => .vtx v
        | .inl (.inr u) => .loop u
        | .inr (.inl X) => .set X
        | .inr (.inr X) => .top X
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by rcases x with (x | x) | (x | x) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Adjacency predicate of `H_simp(G)` (edge sets (E1)–(E6), Definition 4.2). -/
def hostSimpAdj (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) :
    HostVertex P G k → HostVertex P G k → Prop
  | .vtx u, .vtx w => (P.E_res_offdiag G k).Adj u w
  | .vtx u, .loop v => u = v.val
  | .loop v, .vtx u => u = v.val
  | .vtx u, .top X => P.J_max G k u X.val
  | .top X, .vtx u => P.J_max G k u X.val
  | .top X, .set Y => X.val = Y.val
  | .set Y, .top X => X.val = Y.val
  | .vtx w, .set X => P.I_min G k w X.val
  | .set X, .vtx w => P.I_min G k w X.val
  | .set Y, .set X => P.H_cov G k Y.val X.val ∨ P.H_cov G k X.val Y.val
  | _, _ => False

/-- Undirected irreflexive (simple) 4-sort host graph `H_simp(G)` with edge sets (E1)–(E6)
(Definition 4.2). -/
def hostSimp (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) :
    PRGraph (HostVertex P G k) where
  Adj := hostSimpAdj P G k
  symm := by
    intro x y h
    cases x <;> cases y
    · exact (P.E_res_offdiag G k).symm.symm _ _ h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h

/-- `hostSimp` is irreflexive (simple). -/
theorem hostSimp_irrefl (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    (x : HostVertex P G k) : ¬ (hostSimp P G k).Adj x x := by
  cases x with
  | vtx v => exact (P.E_res_offdiag G k).loopless.irrefl v
  | loop u => intro h; exact h
  | set X =>
    rintro (h | h) <;> exact h.2.2.1.ne rfl
  | top X => intro h; exact h

/-- Reflexive closure `(H_simp(G))^refl` on `HostVertex P G k`. -/
def hostRefl (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) :
    PRGraph (HostVertex P G k) where
  Adj x y := x = y ∨ (hostSimp P G k).Adj x y
  symm _ _ h := h.elim (fun heq => Or.inl heq.symm) (fun hadj => Or.inr ((hostSimp P G k).symm hadj))

theorem hostRefl_isReflexive (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) :
    (hostRefl P G k).IsReflexive :=
  fun _ => Or.inl rfl

theorem hostRefl_toSimpleGraph_eq (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) :
    (hostRefl P G k).toSimpleGraph = (hostSimp P G k).toSimpleGraph := by
  ext x y
  simp only [PRGraph.toSimpleGraph, hostRefl]
  constructor
  · rintro ⟨hne, rfl | hadj⟩
    · exact absurd rfl hne
    · exact ⟨hne, hadj⟩
  · rintro ⟨hne, hadj⟩
    exact ⟨hne, Or.inr hadj⟩

/-- Canonical `Fin`-indexed reflexive host class `H_simp^refl(C)`. -/
def hostClassRefl (P : Params) (k : ℕ) (C : GraphClass) : GraphClass :=
  fun m H =>
    ∃ (n : ℕ) (G : PRGraph (Fin n)), C n G ∧
      ∃ (e : Fin m ≃ HostVertex P G k), H = (hostRefl P G k).comapEquiv e

theorem hostClassRefl_isReflexive (P : Params) (k : ℕ) (C : GraphClass) :
    IsReflexiveClass (hostClassRefl P k C) := by
  rintro m H ⟨n, G, _, e, rfl⟩
  exact PRGraph.comapEquiv_isReflexive (hostRefl_isReflexive P G k) e

/-- Uniform biclique threshold `R = R_bip(T; Fin 12, 1)` for Theorem 4.3 Step 1. -/
noncomputable def hostBicliqueBound (P : Params) (k : ℕ) : ℕ :=
  bipartiteRamseyNumber (Fin 12) 1 (k ^ (P.M_max + 1))

/-! ## Theorem 4.3 Step 1: Uniform `K_{R, R}`-Freeness of `H_simp` -/

/-- Classify an edge `(x, y)` of `H_simp(G)` into the 12 directed cases of (E1)–(E6). -/
private noncomputable def hostEdgeColor (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    (x y : HostVertex P G k) : Fin 12 := by
  classical
  exact match x, y with
  | .vtx u, .vtx w => if P.E_res G k u w then 0 else 1
  | .vtx _, .loop _ => 2
  | .loop _, .vtx _ => 3
  | .vtx _, .top _ => 4
  | .top _, .vtx _ => 5
  | .top _, .set _ => 6
  | .set _, .top _ => 7
  | .vtx _, .set _ => 8
  | .set _, .vtx _ => 9
  | .set Y, .set X => if P.H_cov G k Y.val X.val then 10 else 11
  | _, _ => 0

private theorem hostEdgeColor_eq_0 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 0) :
    ∃ u w, x = .vtx u ∧ y = .vtx w ∧ P.E_res G k u w := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · exact ⟨_, _, rfl, rfl, hc⟩
  · split_ifs at hc <;> simp at hc

private theorem hostEdgeColor_eq_1 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 1) :
    ∃ u w, x = .vtx u ∧ y = .vtx w ∧ P.E_res G k w u := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · exact ⟨_, _, rfl, rfl, hadj.2.resolve_left hc⟩
  · split_ifs at hc <;> simp at hc

private theorem hostEdgeColor_eq_2 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 2) :
    ∃ u v, x = .vtx u ∧ y = .loop v ∧ u = v.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj⟩
  · split_ifs at hc <;> simp at hc

private theorem hostEdgeColor_eq_3 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 3) :
    ∃ v u, x = .loop v ∧ y = .vtx u ∧ u = v.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj⟩
  · split_ifs at hc <;> simp at hc

private theorem hostEdgeColor_eq_4 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 4) :
    ∃ u X, x = .vtx u ∧ y = .top X ∧ P.J_max G k u X.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj⟩
  · split_ifs at hc <;> simp at hc

private theorem hostEdgeColor_eq_5 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 5) :
    ∃ X u, x = .top X ∧ y = .vtx u ∧ P.J_max G k u X.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj⟩

private theorem hostEdgeColor_eq_6 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 6) :
    ∃ X Y, x = .top X ∧ y = .set Y ∧ X.val = Y.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj⟩

private theorem hostEdgeColor_eq_7 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 7) :
    ∃ Y X, x = .set Y ∧ y = .top X ∧ X.val = Y.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj⟩

private theorem hostEdgeColor_eq_8 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 8) :
    ∃ w X, x = .vtx w ∧ y = .set X ∧ P.I_min G k w X.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj⟩
  · split_ifs at hc <;> simp at hc

private theorem hostEdgeColor_eq_9 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 9) :
    ∃ X w, x = .set X ∧ y = .vtx w ∧ P.I_min G k w X.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj⟩
  · split_ifs at hc <;> simp at hc

private theorem hostEdgeColor_eq_10 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 10) :
    ∃ Y X, x = .set Y ∧ y = .set X ∧ P.H_cov G k Y.val X.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hc⟩

private theorem hostEdgeColor_eq_11 {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {x y : HostVertex P G k} (hadj : (hostSimp P G k).Adj x y)
    (hc : hostEdgeColor P G k x y = 11) :
    ∃ Y X, x = .set Y ∧ y = .set X ∧ P.H_cov G k X.val Y.val := by
  cases x <;> cases y <;> simp [hostSimp, hostSimpAdj, hostEdgeColor] at hadj hc
  · split_ifs at hc <;> simp at hc
  · exact ⟨_, _, rfl, rfl, hadj.resolve_left hc⟩

private theorem two_le_pow_M_max_add_one (P : Params) {k : ℕ} (hk2 : P.N₀ + 1 ≤ k) :
    2 ≤ k ^ (P.M_max + 1) := by
  have hL := P.two_le_L
  have hN := P.L_add_one_le_N₀
  have hk : 2 ≤ k := by omega
  calc 2 = 2 ^ 1 := by simp
    _ ≤ k ^ 1 := Nat.pow_le_pow_left hk 1
    _ ≤ k ^ (P.M_max + 1) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem contra_E_res {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    {A B : Fin (k ^ (P.M_max + 1)) → HostVertex P G k} (hA : Function.Injective A)
    (h : ∀ i j, ∃ u w, A i = .vtx u ∧ B j = .vtx w ∧ P.E_res G k u w) : False := by
  have hT : 2 ≤ k ^ (P.M_max + 1) := two_le_pow_M_max_add_one P hk2
  let i0 : Fin (k ^ (P.M_max + 1)) := ⟨0, by omega⟩
  obtain ⟨_, w, _, hw, _⟩ := h i0 i0
  have hu : ∀ i, ∃ u, A i = .vtx u ∧ P.E_res G k u w := by
    intro i
    obtain ⟨u, w', hAi, hBi, hres⟩ := h i i0
    have hw' : w' = w := HostVertex.vtx.inj (hBi.symm.trans hw)
    exact ⟨u, hAi, hw' ▸ hres⟩
  choose u huA hures using hu
  have hu_inj : Function.Injective u := fun i₁ i₂ heq =>
    hA (by rw [huA i₁, huA i₂, heq])
  exact P.E_res_free hG hk1 hk2 w u hu_inj hures

private theorem contra_loop {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    (hk2 : P.N₀ + 1 ≤ k)
    {A B : Fin (k ^ (P.M_max + 1)) → HostVertex P G k} (hA : Function.Injective A)
    (h : ∀ i j, ∃ u v, A i = .vtx u ∧ B j = .loop v ∧ u = v.val) : False := by
  have hT : 2 ≤ k ^ (P.M_max + 1) := two_le_pow_M_max_add_one P hk2
  let i0 : Fin (k ^ (P.M_max + 1)) := ⟨0, by omega⟩
  let i1 : Fin (k ^ (P.M_max + 1)) := ⟨1, by omega⟩
  obtain ⟨u0, v0, hA0, hB0, heq0⟩ := h i0 i0
  obtain ⟨u1, v1, hA1, hB1, heq1⟩ := h i1 i0
  have hv : v0 = v1 := HostVertex.loop.inj (hB0.symm.trans hB1)
  have hAeq : A i0 = A i1 := by rw [hA0, hA1, heq0, heq1, hv]
  have := hA hAeq
  simp [i0, i1, Fin.ext_iff] at this

private theorem contra_J_max {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    {A B : Fin (k ^ (P.M_max + 1)) → HostVertex P G k}
    (hA : Function.Injective A) (hB : Function.Injective B)
    (h : ∀ i j, ∃ u X, A i = .vtx u ∧ B j = .top X ∧ P.J_max G k u X.val) : False := by
  have hT : 2 ≤ k ^ (P.M_max + 1) := two_le_pow_M_max_add_one P hk2
  let i0 : Fin (k ^ (P.M_max + 1)) := ⟨0, by omega⟩
  let i1 : Fin (k ^ (P.M_max + 1)) := ⟨1, by omega⟩
  obtain ⟨_, X0, _, hB0, _⟩ := h i0 i0
  obtain ⟨_, X1, _, hB1, _⟩ := h i0 i1
  have hXne : X0.val ≠ X1.val := by
    intro heq
    have hX : X0 = X1 := Subtype.ext heq
    have := hB (hB0.trans (congrArg HostVertex.top hX) |>.trans hB1.symm)
    simp [i0, i1, Fin.ext_iff] at this
  have hu : ∀ i, ∃ u, A i = .vtx u ∧ P.J_max G k u X0.val ∧ P.J_max G k u X1.val := by
    intro i
    obtain ⟨u0, X0', hAi0, hBi0, hJ0⟩ := h i i0
    obtain ⟨u1, X1', hAi1, hBi1, hJ1⟩ := h i i1
    have hu_eq : u1 = u0 := HostVertex.vtx.inj (hAi1.symm.trans hAi0)
    have hX0_eq : X0' = X0 := HostVertex.top.inj (hBi0.symm.trans hB0)
    have hX1_eq : X1' = X1 := HostVertex.top.inj (hBi1.symm.trans hB1)
    exact ⟨u0, hAi0, hX0_eq ▸ hJ0, hu_eq ▸ hX1_eq ▸ hJ1⟩
  choose u huA huJ using hu
  have hu_inj : Function.Injective u := fun i₁ i₂ heq =>
    hA (by rw [huA i₁, huA i₂, heq])
  exact P.J_max_free hG hk1 hk2 X0.val X1.val hXne u hu_inj huJ

private theorem contra_top_set {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    (hk2 : P.N₀ + 1 ≤ k)
    {A B : Fin (k ^ (P.M_max + 1)) → HostVertex P G k} (hA : Function.Injective A)
    (h : ∀ i j, ∃ X Y, A i = .top X ∧ B j = .set Y ∧ X.val = Y.val) : False := by
  have hT : 2 ≤ k ^ (P.M_max + 1) := two_le_pow_M_max_add_one P hk2
  let i0 : Fin (k ^ (P.M_max + 1)) := ⟨0, by omega⟩
  let i1 : Fin (k ^ (P.M_max + 1)) := ⟨1, by omega⟩
  obtain ⟨X0, Y0, hA0, hB0, heq0⟩ := h i0 i0
  obtain ⟨X1, Y1, hA1, hB1, heq1⟩ := h i1 i0
  have hY : Y0 = Y1 := HostVertex.set.inj (hB0.symm.trans hB1)
  have hX : X0 = X1 := Subtype.ext (heq0.trans (congrArg Subtype.val hY) |>.trans heq1.symm)
  have := hA (hA0.trans (congrArg HostVertex.top hX) |>.trans hA1.symm)
  simp [i0, i1, Fin.ext_iff] at this

private theorem contra_I_min {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    {A B : Fin (k ^ (P.M_max + 1)) → HostVertex P G k} (hB : Function.Injective B)
    (h : ∀ i j, ∃ w X, A i = .vtx w ∧ B j = .set X ∧ P.I_min G k w X.val) : False := by
  have hT : 2 ≤ k ^ (P.M_max + 1) := two_le_pow_M_max_add_one P hk2
  let i0 : Fin (k ^ (P.M_max + 1)) := ⟨0, by omega⟩
  obtain ⟨w, _, hw, _, _⟩ := h i0 i0
  have hX : ∀ j, ∃ X : {X : Finset (Fin n) // X ∈ P.SFamily G k},
      B j = .set X ∧ P.I_min G k w X.val := by
    intro j
    obtain ⟨w', X, hAi, hBj, hI⟩ := h i0 j
    have hw' : w' = w := HostVertex.vtx.inj (hAi.symm.trans hw)
    exact ⟨X, hBj, hw' ▸ hI⟩
  choose X hXB hXI using hX
  have hX_inj : Function.Injective (fun j => (X j).val) := fun j₁ j₂ heq =>
    hB (by rw [hXB j₁, hXB j₂, Subtype.ext heq])
  exact P.I_min_free hG hk1 hk2 w (fun j => (X j).val) hX_inj hXI

private theorem contra_H_cov {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    {A B : Fin (k ^ (P.M_max + 1)) → HostVertex P G k}
    (hA : Function.Injective A) (hB : Function.Injective B)
    (h : ∀ i j, ∃ Y X, A i = .set Y ∧ B j = .set X ∧ P.H_cov G k Y.val X.val) : False := by
  have hT : 2 ≤ k ^ (P.M_max + 1) := two_le_pow_M_max_add_one P hk2
  let i0 : Fin (k ^ (P.M_max + 1)) := ⟨0, by omega⟩
  let i1 : Fin (k ^ (P.M_max + 1)) := ⟨1, by omega⟩
  obtain ⟨Z0, _, hA0, _, _⟩ := h i0 i0
  obtain ⟨Z1, _, hA1, _, _⟩ := h i1 i0
  have hZne : Z0.val ≠ Z1.val := by
    intro heq
    have hZ : Z0 = Z1 := Subtype.ext heq
    have := hA (hA0.trans (congrArg HostVertex.set hZ) |>.trans hA1.symm)
    simp [i0, i1, Fin.ext_iff] at this
  have hX : ∀ j, ∃ X : {X : Finset (Fin n) // X ∈ P.SFamily G k},
      B j = .set X ∧ P.H_cov G k Z0.val X.val ∧ P.H_cov G k Z1.val X.val := by
    intro j
    obtain ⟨Z0', X0, hA0', hB0', hH0⟩ := h i0 j
    obtain ⟨Z1', X1, hA1', hB1', hH1⟩ := h i1 j
    have hXeq : X1 = X0 := HostVertex.set.inj (hB1'.symm.trans hB0')
    have hZ0eq : Z0' = Z0 := HostVertex.set.inj (hA0'.symm.trans hA0)
    have hZ1eq : Z1' = Z1 := HostVertex.set.inj (hA1'.symm.trans hA1)
    exact ⟨X0, hB0', hZ0eq ▸ hH0, hXeq ▸ hZ1eq ▸ hH1⟩
  choose X hXB hXH using hX
  have hX_inj : Function.Injective (fun j => (X j).val) := fun j₁ j₂ heq =>
    hB (by rw [hXB j₁, hXB j₂, Subtype.ext heq])
  exact P.H_cov_free hG hk1 hk2 Z0.val Z1.val hZne (fun j => (X j).val) hX_inj hXH

/-- **Theorem 4.3 Step 1 (Uniform `K_{R, R}`-Freeness of `H_simp`).** -/
theorem hostSimp_biclique_free (P : Params) {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (U V : Fin (hostBicliqueBound P k) → HostVertex P G k)
    (hU : Function.Injective U) (hV : Function.Injective V)
    (hdisj : ∀ i j, U i ≠ V j) :
    ¬ (∀ i j, (hostSimp P G k).Adj (U i) (V j)) := by
  have _ := hdisj
  intro hAdj
  let f : Fin (hostBicliqueBound P k) → Fin (hostBicliqueBound P k) → Fin 12 :=
    fun i j => hostEdgeColor P G k (U i) (V j)
  obtain ⟨c, φ, ψ, hmono⟩ :=
    bipartite_ramsey_one (K := Fin 12) (k ^ (P.M_max + 1)) le_rfl f
  let U' : Fin (k ^ (P.M_max + 1)) → HostVertex P G k := U ∘ φ
  let V' : Fin (k ^ (P.M_max + 1)) → HostVertex P G k := V ∘ ψ
  have hU' : Function.Injective U' := hU.comp φ.injective
  have hV' : Function.Injective V' := hV.comp ψ.injective
  rcases c with ⟨c, hc⟩
  match c with
  | 0 =>
    exact contra_E_res hG hk1 hk2 hU' fun i j =>
      hostEdgeColor_eq_0 (hAdj (φ i) (ψ j)) (hmono i j)
  | 1 =>
    exact contra_E_res hG hk1 hk2 hV' fun i j => by
      obtain ⟨u, w, h1, h2, h3⟩ := hostEdgeColor_eq_1 (hAdj (φ j) (ψ i)) (hmono j i)
      exact ⟨w, u, h2, h1, h3⟩
  | 2 =>
    exact contra_loop hk2 hU' fun i j =>
      hostEdgeColor_eq_2 (hAdj (φ i) (ψ j)) (hmono i j)
  | 3 =>
    exact contra_loop hk2 hV' fun i j => by
      obtain ⟨v, u, h1, h2, h3⟩ := hostEdgeColor_eq_3 (hAdj (φ j) (ψ i)) (hmono j i)
      exact ⟨u, v, h2, h1, h3⟩
  | 4 =>
    exact contra_J_max hG hk1 hk2 hU' hV' fun i j =>
      hostEdgeColor_eq_4 (hAdj (φ i) (ψ j)) (hmono i j)
  | 5 =>
    exact contra_J_max hG hk1 hk2 hV' hU' fun i j => by
      obtain ⟨X, u, h1, h2, h3⟩ := hostEdgeColor_eq_5 (hAdj (φ j) (ψ i)) (hmono j i)
      exact ⟨u, X, h2, h1, h3⟩
  | 6 =>
    exact contra_top_set hk2 hU' fun i j =>
      hostEdgeColor_eq_6 (hAdj (φ i) (ψ j)) (hmono i j)
  | 7 =>
    exact contra_top_set hk2 hV' fun i j => by
      obtain ⟨Y, X, h1, h2, h3⟩ := hostEdgeColor_eq_7 (hAdj (φ j) (ψ i)) (hmono j i)
      exact ⟨X, Y, h2, h1, h3⟩
  | 8 =>
    exact contra_I_min hG hk1 hk2 hV' fun i j =>
      hostEdgeColor_eq_8 (hAdj (φ i) (ψ j)) (hmono i j)
  | 9 =>
    exact contra_I_min hG hk1 hk2 hU' fun i j => by
      obtain ⟨X, w, h1, h2, h3⟩ := hostEdgeColor_eq_9 (hAdj (φ j) (ψ i)) (hmono j i)
      exact ⟨w, X, h2, h1, h3⟩
  | 10 =>
    exact contra_H_cov hG hk1 hk2 hU' hV' fun i j =>
      hostEdgeColor_eq_10 (hAdj (φ i) (ψ j)) (hmono i j)
  | 11 =>
    exact contra_H_cov hG hk1 hk2 hV' hU' fun i j => by
      obtain ⟨Y, X, h1, h2, h3⟩ := hostEdgeColor_eq_11 (hAdj (φ j) (ψ i)) (hmono j i)
      exact ⟨X, Y, h2, h1, h3⟩
  | _ + 12 => omega

/-! ## Section 5.1: 4-Sort Height-Colored Hasse `∃⁺`-Sparsifier (`(1) ⇒ (4)`) -/

section HasseSparsifier

private noncomputable def epColorCountV (P : Params) (k : ℕ) : ℕ :=
  2 * k ^ (P.M_max + 1) - 1

private noncomputable def epTotalColors (P : Params) (k : ℕ) : ℕ :=
  epColorCountV P k + 2 + P.d

private noncomputable def epColV (P : Params) (k : ℕ) (a : Fin (epColorCountV P k)) :
    Fin (epTotalColors P k) :=
  ⟨a.val, by simp only [epTotalColors]; omega⟩

private noncomputable def epColLoop (P : Params) (k : ℕ) : Fin (epTotalColors P k) :=
  ⟨epColorCountV P k, by simp only [epTotalColors]; omega⟩

private noncomputable def epColTop (P : Params) (k : ℕ) : Fin (epTotalColors P k) :=
  ⟨epColorCountV P k + 1, by simp only [epTotalColors]; omega⟩

private noncomputable def epColC (P : Params) (k : ℕ) (a : Fin P.d) :
    Fin (epTotalColors P k) :=
  ⟨epColorCountV P k + 2 + a.val, by simp only [epTotalColors]; omega⟩

private noncomputable def epP0_F (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (t : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage (epTotalColors P k)).BoundedFormula α n :=
  finOr (fun a : Fin (epColorCountV P k) => colBF (epColV P k a) t)

private noncomputable def epPS_F (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (t : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage (epTotalColors P k)).BoundedFormula α n :=
  finOr (fun a : Fin P.d => colBF (epColC P k a) t)

private noncomputable def epEdown_F (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (x y : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage (epTotalColors P k)).BoundedFormula α n :=
  finOr (fun a : Fin P.d =>
    finOr (fun b : Fin P.d =>
      if a < b then
        colBF (epColC P k b) x ⊓ colBF (epColC P k a) y ⊓ adjBF x y
      else ⊥))

private noncomputable def epPhi0a (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (u w : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage (epTotalColors P k)).BoundedFormula α n :=
  finOr (fun a : Fin (epColorCountV P k) =>
    finOr (fun b : Fin (epColorCountV P k) =>
      if a ≠ b then
        colBF (epColV P k a) u ⊓ colBF (epColV P k b) w ⊓ adjBF u w
      else ⊥))

private noncomputable def epPhi0b (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (u w : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage (epTotalColors P k)).BoundedFormula α n :=
  exN 1
    (epP0_F P k (liftTerm 1 u) ⊓
      colBF (epColLoop P k) (newVar (0 : Fin 1)) ⊓
      epP0_F P k (liftTerm 1 w) ⊓
      adjBF (liftTerm 1 u) (newVar (0 : Fin 1)) ⊓
      adjBF (newVar (0 : Fin 1)) (liftTerm 1 w))

private noncomputable def epPhiM (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (m : Fin P.d) (u w : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage (epTotalColors P k)).BoundedFormula α n :=
  exN (m.val + 2)
    (epP0_F P k (liftTerm (m.val + 2) u) ⊓
      colBF (epColTop P k) (newVar (⟨0, by omega⟩ : Fin (m.val + 2))) ⊓
      epPS_F P k (newVar (⟨1, by omega⟩ : Fin (m.val + 2))) ⊓
      epPS_F P k (newVar (⟨m.val + 1, by omega⟩ : Fin (m.val + 2))) ⊓
      epP0_F P k (liftTerm (m.val + 2) w) ⊓
      adjBF (liftTerm (m.val + 2) u) (newVar (⟨0, by omega⟩ : Fin (m.val + 2))) ⊓
      adjBF (newVar (⟨0, by omega⟩ : Fin (m.val + 2)))
        (newVar (⟨1, by omega⟩ : Fin (m.val + 2))) ⊓
      finAnd (fun r : Fin m.val =>
        epEdown_F P k
          (newVar (⟨r.val + 1, by omega⟩ : Fin (m.val + 2)))
          (newVar (⟨r.val + 2, by omega⟩ : Fin (m.val + 2)))) ⊓
      adjBF (newVar (⟨m.val + 1, by omega⟩ : Fin (m.val + 2)))
        (liftTerm (m.val + 2) w))

private noncomputable def epPhiRec (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (u w : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage (epTotalColors P k)).BoundedFormula α n :=
  epPhi0a P k u w ⊔ epPhi0b P k u w ⊔ finOr (fun m : Fin P.d => epPhiM P k m u w)

/-- Fixed equality-free, negation-free `∃⁺`-transduction `(ν, η)` from Section 5.1. -/
private noncomputable def epTransduction (P : Params) (k : ℕ) : GraphTransduction where
  colors := epTotalColors P k
  domain := epP0_F P k (fvar 0)
  edge := epPhiRec P k (fvar 0) (fvar 1) ⊔ epPhiRec P k (fvar 1) (fvar 0)

private theorem isEP_epP0_F (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (t : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (epP0_F P k t) :=
  isEP_finOr fun _ => isEP_colBF _ _

private theorem isEP_epPS_F (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (t : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (epPS_F P k t) :=
  isEP_finOr fun _ => isEP_colBF _ _

private theorem isEP_epEdown_F (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (x y : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (epEdown_F P k x y) :=
  isEP_finOr fun a => isEP_finOr fun b => by
    split_ifs
    · exact ((isEP_colBF _ _).inf (isEP_colBF _ _)).inf (isEP_adjBF _ _)
    · exact .bot

private theorem isEP_epPhi0a (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (u w : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (epPhi0a P k u w) :=
  isEP_finOr fun a => isEP_finOr fun b => by
    split_ifs
    · exact ((isEP_colBF _ _).inf (isEP_colBF _ _)).inf (isEP_adjBF _ _)
    · exact .bot

private theorem isEP_epPhi0b (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (u w : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (epPhi0b P k u w) :=
  isEP_exN
    (((((isEP_epP0_F P k _).inf (isEP_colBF _ _)).inf (isEP_epP0_F P k _)).inf
      (isEP_adjBF _ _)).inf (isEP_adjBF _ _))

private theorem isEP_epPhiM (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (m : Fin P.d) (u w : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (epPhiM P k m u w) :=
  isEP_exN
    (((((((((isEP_epP0_F P k _).inf (isEP_colBF _ _)).inf (isEP_epPS_F P k _)).inf
      (isEP_epPS_F P k _)).inf (isEP_epP0_F P k _)).inf (isEP_adjBF _ _)).inf
      (isEP_adjBF _ _)).inf (isEP_finAnd fun _ => isEP_epEdown_F P k _ _)).inf
      (isEP_adjBF _ _))

private theorem isEP_epPhiRec (P : Params) (k : ℕ) {α : Type*} {n : ℕ}
    (u w : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (epPhiRec P k u w) :=
  ((isEP_epPhi0a P k u w).sup (isEP_epPhi0b P k u w)).sup
    (isEP_finOr fun m => isEP_epPhiM P k m u w)

private theorem epTransduction_isEP (P : Params) (k : ℕ) :
    (epTransduction P k).IsEP :=
  ⟨isEP_epP0_F P k _, (isEP_epPhiRec P k _ _).sup (isEP_epPhiRec P k _ _)⟩

/-! ### Poset Chain Height on `S^(k)(G)` -/

private def HasChainEndingAt (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    (X : Finset (Fin n)) (l : ℕ) : Prop :=
  ∃ f : Fin (l + 1) → Finset (Fin n),
    (∀ i, f i ∈ P.SFamily G k) ∧
    (∀ i j : Fin (l + 1), i < j → f i ⊂ f j) ∧
    f ⟨l, Nat.lt_succ_self l⟩ = X

private theorem hasChainEndingAt_zero {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {X : Finset (Fin n)} (hX : X ∈ P.SFamily G k) :
    HasChainEndingAt P G k X 0 :=
  ⟨fun _ => X, fun _ => hX, fun i j hij => by omega, rfl⟩

private theorem hasChainEndingAt_lt_d {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} {X : Finset (Fin n)} {l : ℕ}
    (h : HasChainEndingAt P G k X l) : l < P.d := by
  obtain ⟨f, hfS, hstrict, _⟩ := h
  have hle : l + 1 ≤ P.d :=
    P.theta_chain_length_le hG f (fun i => (hfS i).1.1) (fun i => (hfS i).2) hstrict
  omega

private theorem hasChainEndingAt_step {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {Y X : Finset (Fin n)} {l : ℕ}
    (hY : HasChainEndingAt P G k Y l) (hX : X ∈ P.SFamily G k) (hYX : Y ⊂ X) :
    HasChainEndingAt P G k X (l + 1) := by
  obtain ⟨f, hfS, hstrict, hfend⟩ := hY
  refine ⟨fun i => if h : i.val < l + 1 then f ⟨i.val, h⟩ else X, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact hfS ⟨i.val, h⟩
    · exact hX
  · intro i j hij
    dsimp only
    by_cases hj : j.val < l + 1
    · have hi : i.val < l + 1 := by omega
      simp only [hi, hj, ↓reduceDIte]
      exact hstrict ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by simpa using hij)
    · have hi : i.val < l + 1 := by omega
      simp only [hi, hj, ↓reduceDIte]
      by_cases hil : i.val = l
      · have : (⟨i.val, hi⟩ : Fin (l + 1)) = ⟨l, Nat.lt_succ_self l⟩ := Fin.ext hil
        rw [this, hfend]
        exact hYX
      · have hlt : (⟨i.val, hi⟩ : Fin (l + 1)) < ⟨l, Nat.lt_succ_self l⟩ := by
          simp [Fin.lt_def]; omega
        exact (hstrict _ _ hlt).trans (hfend ▸ hYX)
  · simp

private noncomputable def sfamilyHeight (P : Params) {n : ℕ} {G : PRGraph (Fin n)} (k : ℕ)
    (X : {X : Finset (Fin n) // X ∈ P.SFamily G k}) : Fin P.d := by
  classical
  let S : Finset ℕ := (Finset.range P.d).filter (fun l => HasChainEndingAt P G k X.val l)
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hd := P.three_le_d
    exact ⟨by omega, hasChainEndingAt_zero X.property⟩
  have hmem : S.max' ⟨0, h0⟩ ∈ S := Finset.max'_mem S ⟨0, h0⟩
  exact ⟨S.max' ⟨0, h0⟩, (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)⟩

private theorem sfamilyHeight_lt_of_ssubset {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) (k : ℕ)
    {Y X : {Z : Finset (Fin n) // Z ∈ P.SFamily G k}} (hYX : Y.val ⊂ X.val) :
    sfamilyHeight P k Y < sfamilyHeight P k X := by
  classical
  let SY : Finset ℕ := (Finset.range P.d).filter (fun l => HasChainEndingAt P G k Y.val l)
  let SX : Finset ℕ := (Finset.range P.d).filter (fun l => HasChainEndingAt P G k X.val l)
  have hd := P.three_le_d
  have h0Y : 0 ∈ SY := by
    simp only [SY, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hasChainEndingAt_zero Y.property⟩
  have h0X : 0 ∈ SX := by
    simp only [SX, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hasChainEndingAt_zero X.property⟩
  have hYchain : HasChainEndingAt P G k Y.val (SY.max' ⟨0, h0Y⟩) :=
    (Finset.mem_filter.mp (Finset.max'_mem SY ⟨0, h0Y⟩)).2
  have hXchain : HasChainEndingAt P G k X.val (SY.max' ⟨0, h0Y⟩ + 1) :=
    hasChainEndingAt_step hYchain X.property hYX
  have hXlt : SY.max' ⟨0, h0Y⟩ + 1 < P.d := hasChainEndingAt_lt_d hG hXchain
  have hmemSX : SY.max' ⟨0, h0Y⟩ + 1 ∈ SX := by
    simp only [SX, Finset.mem_filter, Finset.mem_range]
    exact ⟨hXlt, hXchain⟩
  have hle : SY.max' ⟨0, h0Y⟩ + 1 ≤ SX.max' ⟨0, h0X⟩ := Finset.le_max' SX _ hmemSX
  change SY.max' ⟨0, h0Y⟩ < SX.max' ⟨0, h0X⟩
  omega

/-! ### Height-Colored Partition of `HostVertex P G k` -/

private noncomputable def hostVertexColor (P : Params) {n : ℕ} {G : PRGraph (Fin n)} (k : ℕ)
    (vcol : Fin n → Fin (epColorCountV P k)) :
    HostVertex P G k → Fin (epTotalColors P k)
  | .vtx v => epColV P k (vcol v)
  | .loop _ => epColLoop P k
  | .top _ => epColTop P k
  | .set X => epColC P k (sfamilyHeight P k X)

private def hostColSet (P : Params) {n : ℕ} {G : PRGraph (Fin n)} (k : ℕ)
    (vcol : Fin n → Fin (epColorCountV P k)) :
    Fin (epTotalColors P k) → Set (HostVertex P G k) :=
  fun c => {x | hostVertexColor P k vcol x = c}

private theorem mem_hostColSet_colV {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    {x : HostVertex P G k} {a : Fin (epColorCountV P k)} :
    x ∈ hostColSet P k vcol (epColV P k a) ↔ ∃ v, x = .vtx v ∧ vcol v = a := by
  cases x with
  | vtx v =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, HostVertex.vtx.injEq,
      exists_eq_left']
    simp only [epColV, Fin.ext_iff]
  | loop _ =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColV, epColLoop, Fin.ext_iff,
      reduceCtorEq, false_and, exists_false, iff_false]
    omega
  | top _ =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColV, epColTop, Fin.ext_iff,
      reduceCtorEq, false_and, exists_false, iff_false]
    omega
  | set X =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColV, epColC, Fin.ext_iff,
      reduceCtorEq, false_and, exists_false, iff_false]
    omega

private theorem mem_hostColSet_colLoop {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    {x : HostVertex P G k} :
    x ∈ hostColSet P k vcol (epColLoop P k) ↔ ∃ u, x = .loop u := by
  cases x with
  | vtx v =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColV, epColLoop, Fin.ext_iff,
      reduceCtorEq, exists_false, iff_false]
    have := (vcol v).isLt; omega
  | loop u =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, HostVertex.loop.injEq,
      exists_eq']
  | top _ =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColTop, epColLoop, Fin.ext_iff,
      reduceCtorEq, exists_false, iff_false]
    omega
  | set X =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColC, epColLoop, Fin.ext_iff,
      reduceCtorEq, exists_false, iff_false]
    omega

private theorem mem_hostColSet_colTop {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    {x : HostVertex P G k} :
    x ∈ hostColSet P k vcol (epColTop P k) ↔ ∃ X, x = .top X := by
  cases x with
  | vtx v =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColV, epColTop, Fin.ext_iff,
      reduceCtorEq, exists_false, iff_false]
    have := (vcol v).isLt; omega
  | loop _ =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColLoop, epColTop, Fin.ext_iff,
      reduceCtorEq, exists_false, iff_false]
    omega
  | top X =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, HostVertex.top.injEq,
      exists_eq']
  | set X =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColC, epColTop, Fin.ext_iff,
      reduceCtorEq, exists_false, iff_false]
    omega

private theorem mem_hostColSet_colC {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    {x : HostVertex P G k} {a : Fin P.d} :
    x ∈ hostColSet P k vcol (epColC P k a) ↔
      ∃ X, x = .set X ∧ sfamilyHeight P k X = a := by
  cases x with
  | vtx v =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColV, epColC, Fin.ext_iff,
      reduceCtorEq, false_and, exists_false, iff_false]
    have := (vcol v).isLt; omega
  | loop _ =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColLoop, epColC, Fin.ext_iff,
      reduceCtorEq, false_and, exists_false, iff_false]
    omega
  | top _ =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, epColTop, epColC, Fin.ext_iff,
      reduceCtorEq, false_and, exists_false, iff_false]
    omega
  | set X =>
    simp only [hostColSet, Set.mem_ofPred_eq, hostVertexColor, HostVertex.set.injEq,
      exists_eq_left', epColC, Fin.ext_iff]
    constructor <;> intro h <;> omega

private theorem realize_epP0_F {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    {α : Type*} {m : ℕ}
    (t : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin m))
    (v : α → HostVertex P G k) (xs : Fin m → HostVertex P G k) :
    letI := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
    (epP0_F P k t).Realize v xs ↔
      ∃ u : Fin n, t.realize (Sum.elim v xs) = .vtx u := by
  let _ := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
  rw [epP0_F, realize_finOr]
  constructor
  · rintro ⟨a, ha⟩
    rw [realize_colBF, mem_hostColSet_colV] at ha
    rcases ha with ⟨u, hu, _⟩
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨vcol u, ?_⟩
    rw [realize_colBF, mem_hostColSet_colV]
    exact ⟨u, hu, rfl⟩

private theorem realize_epPS_F {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    {α : Type*} {m : ℕ}
    (t : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin m))
    (v : α → HostVertex P G k) (xs : Fin m → HostVertex P G k) :
    letI := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
    (epPS_F P k t).Realize v xs ↔
      ∃ X : {X : Finset (Fin n) // X ∈ P.SFamily G k}, t.realize (Sum.elim v xs) = .set X := by
  let _ := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
  rw [epPS_F, realize_finOr]
  constructor
  · rintro ⟨a, ha⟩
    rw [realize_colBF, mem_hostColSet_colC] at ha
    rcases ha with ⟨X, hX, _⟩
    exact ⟨X, hX⟩
  · rintro ⟨X, hX⟩
    refine ⟨sfamilyHeight P k X, ?_⟩
    rw [realize_colBF, mem_hostColSet_colC]
    exact ⟨X, hX, rfl⟩

private theorem realize_epEdown_F {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    {α : Type*} {m : ℕ}
    (x y : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin m))
    (v : α → HostVertex P G k) (xs : Fin m → HostVertex P G k) :
    letI := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
    (epEdown_F P k x y).Realize v xs ↔
      ∃ (X Y : {Z : Finset (Fin n) // Z ∈ P.SFamily G k}),
        x.realize (Sum.elim v xs) = .set X ∧
        y.realize (Sum.elim v xs) = .set Y ∧
        P.H_cov G k Y.val X.val := by
  let _ := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
  rw [epEdown_F, realize_finOr]
  constructor
  · rintro ⟨a, ha⟩
    rw [realize_finOr] at ha
    rcases ha with ⟨b, hb⟩
    split_ifs at hb with hab
    · simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF,
        realize_adjBF] at hb
      rcases hb with ⟨⟨hx, hy⟩, hadj⟩
      rw [mem_hostColSet_colC] at hx hy
      rcases hx with ⟨X, hX, hhtX⟩
      rcases hy with ⟨Y, hY, hhtY⟩
      rw [hX, hY] at hadj
      rcases hadj with heq | hsimp
      · have hXY : X = Y := HostVertex.set.inj heq
        rw [hXY, hhtY] at hhtX
        exact absurd (hhtX ▸ hab) (lt_irrefl a)
      · rcases hsimp with hcovXY | hcovYX
        · have hlt : sfamilyHeight P k X < sfamilyHeight P k Y :=
            sfamilyHeight_lt_of_ssubset hG k hcovXY.2.2.1
          rw [hhtX, hhtY] at hlt
          exact absurd (lt_trans hab hlt) (lt_irrefl a)
        · exact ⟨X, Y, hX, hY, hcovYX⟩
    · exact absurd hb (by simp)
  · rintro ⟨X, Y, hX, hY, hcov⟩
    refine ⟨sfamilyHeight P k Y, ?_⟩
    rw [realize_finOr]
    refine ⟨sfamilyHeight P k X, ?_⟩
    have hlt : sfamilyHeight P k Y < sfamilyHeight P k X :=
      sfamilyHeight_lt_of_ssubset hG k hcov.2.2.1
    simp only [hlt, ↓reduceIte, FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF,
      realize_adjBF]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_hostColSet_colC]; exact ⟨X, hX, rfl⟩
    · rw [mem_hostColSet_colC]; exact ⟨Y, hY, rfl⟩
    · rw [hX, hY]; exact Or.inr (Or.inr hcov)

/-- Descent Lemma for completeness of Section 5.1: starting from any `X ∈ S^(k)(G)` containing
`w`, repeated inclusion-maximal descent in `S^(k)(G)` reaches a minimal set `(w, X_r) ∈ I_min`
via `H_cov` steps. -/
private theorem exists_cover_chain_to_I_min {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {w : Fin n} :
    ∀ c : ℕ, ∀ X : {Z : Finset (Fin n) // Z ∈ P.SFamily G k}, X.val.card = c → w ∈ X.val →
      ∃ (r : ℕ) (f : Fin (r + 1) → {Z : Finset (Fin n) // Z ∈ P.SFamily G k}),
        f 0 = X ∧
        (∀ i : Fin r, P.H_cov G k (f i.succ).val (f i.castSucc).val) ∧
        P.I_min G k w (f (Fin.last r)).val := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro X hcard hwX
    by_cases hI : P.I_min G k w X.val
    · exact ⟨0, fun _ => X, rfl, fun i => Fin.elim0 i, hI⟩
    · have hex : ∃ Y ∈ P.SFamily G k, w ∈ Y ∧ Y ⊂ X.val := by
        unfold Params.I_min at hI
        push Not at hI
        exact hI X.property hwX
      let A : Finset (Finset (Fin n)) :=
        Finset.univ.filter (fun Y => Y ∈ P.SFamily G k ∧ w ∈ Y ∧ Y ⊂ X.val)
      have hAne : A.Nonempty := by
        rcases hex with ⟨Y, hYS, hwY, hYX⟩
        exact ⟨Y, by simp [A, hYS, hwY, hYX]⟩
      obtain ⟨Y, hYA, hYmax⟩ := Finset.exists_max_image A Finset.card hAne
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hYA
      rcases hYA with ⟨hYS, hwY, hYX⟩
      have hcov : P.H_cov G k Y X.val := by
        refine ⟨hYS, X.property, hYX, ?_⟩
        rintro ⟨Z, hZS, hYZ, hZX⟩
        have hwZ : w ∈ Z := hYZ.1 hwY
        have hZA : Z ∈ A := by simp [A, hZS, hwZ, hZX]
        have hle : Z.card ≤ Y.card := hYmax Z hZA
        have hlt : Y.card < Z.card := Finset.card_lt_card hYZ
        omega
      have hYlt : Y.card < c := hcard ▸ Finset.card_lt_card hYX
      obtain ⟨r', f', hf'0, hf'cov, hf'I⟩ := ih Y.card hYlt ⟨Y, hYS⟩ rfl hwY
      refine ⟨r' + 1, Fin.cons X f', rfl, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_one, hf'0]
          exact hcov
        · intro j
          simpa only [Fin.castSucc_succ, Fin.cons_succ] using hf'cov j
      · have hlast : Fin.last (r' + 1) = (Fin.last r').succ := rfl
        rw [hlast, Fin.cons_succ]
        exact hf'I

private theorem cover_chain_ssubset_of_lt {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ}
    {r : ℕ} {f : Fin (r + 1) → {Z : Finset (Fin n) // Z ∈ P.SFamily G k}}
    (hcov : ∀ i : Fin r, P.H_cov G k (f i.succ).val (f i.castSucc).val) :
    ∀ a b : Fin (r + 1), a < b → (f b).val ⊂ (f a).val := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d : ℕ, b.val = a.val + d + 1 :=
    ⟨b.val - a.val - 1, by omega⟩
  induction d generalizing b with
  | zero =>
    have ha : a.val < r := by omega
    have ha_eq : a = (⟨a.val, ha⟩ : Fin r).castSucc := Fin.ext rfl
    have hb_eq : b = (⟨a.val, ha⟩ : Fin r).succ := Fin.ext (by simp [hd])
    rw [ha_eq, hb_eq]
    exact (hcov ⟨a.val, ha⟩).2.2.1
  | succ d ih =>
    have hb'lt : a.val + d + 1 < r + 1 := by omega
    let b' : Fin (r + 1) := ⟨a.val + d + 1, hb'lt⟩
    have h1 : (f b').val ⊂ (f a).val := ih b' (by simp [b', Fin.lt_def]; omega) rfl
    have hb'r : b'.val < r := by simp [b']; omega
    have hb'_eq : (⟨b'.val, hb'r⟩ : Fin r).castSucc = b' := Fin.ext rfl
    have hb_eq : (⟨b'.val, hb'r⟩ : Fin r).succ = b := Fin.ext (by simp [b', hd]; omega)
    have h2 : (f b).val ⊂ (f b').val := by
      have hstep := (hcov ⟨b'.val, hb'r⟩).2.2.1
      rwa [hb_eq, hb'_eq] at hstep
    exact h2.trans h1

/-- Soundness of `epPhiRec` on `hostRefl P G k` for arbitrary terms evaluating to `vtx u, vtx w`. -/
private theorem epPhiRec_sound {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    {α : Type*} (t₁ t₂ : (coloredGraphLanguage (epTotalColors P k)).Term (α ⊕ Fin 0))
    (v : α → HostVertex P G k) {u w : Fin n}
    (ht₁ : letI := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
      t₁.realize (Sum.elim v (default : Fin 0 → HostVertex P G k)) = HostVertex.vtx u)
    (ht₂ : letI := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
      t₂.realize (Sum.elim v (default : Fin 0 → HostVertex P G k)) = HostVertex.vtx w)
    (h : letI := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
      (epPhiRec P k t₁ t₂).Realize v (default : Fin 0 → HostVertex P G k)) :
    G.Adj u w := by
  let _ := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
  simp only [epPhiRec, FirstOrder.Language.BoundedFormula.realize_sup] at h
  rcases h with (h0a | h0b) | hM
  · -- Disjunct 0a: off-diagonal residual edge
    rw [epPhi0a, realize_finOr] at h0a
    rcases h0a with ⟨a, ha⟩
    rw [realize_finOr] at ha
    rcases ha with ⟨b, hb⟩
    split_ifs at hb with hab
    · simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF,
        realize_adjBF, ht₁, ht₂] at hb
      rcases hb with ⟨⟨hu, hw⟩, hadj⟩
      rw [mem_hostColSet_colV] at hu hw
      rcases hu with ⟨u', hu', hcu⟩
      rcases hw with ⟨w', hw', hcw⟩
      have hu_eq : u' = u := HostVertex.vtx.inj hu'.symm
      have hw_eq : w' = w := HostVertex.vtx.inj hw'.symm
      rcases hadj with heq | hsimp
      · have huw : u = w := HostVertex.vtx.inj heq
        subst hu_eq; subst hw_eq; subst huw
        exact absurd (hcu.symm.trans hcw) hab
      · rcases hsimp.2 with hres | hres
        · exact hres.1
        · exact G.symm hres.1
    · exact absurd hb (by simp)
  · -- Disjunct 0b: residual self-loop via loop gadget
    rw [epPhi0b, realize_exN] at h0b
    rcases h0b with ⟨ys, hys⟩
    simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF, realize_adjBF,
      realize_liftTerm, realize_newVar, ht₁, ht₂] at hys
    rcases hys with ⟨⟨⟨⟨_, hloop⟩, _⟩, hadj1⟩, hadj2⟩
    rw [mem_hostColSet_colLoop] at hloop
    rcases hloop with ⟨v₀, hv₀⟩
    rw [hv₀] at hadj1 hadj2
    have h1 : u = v₀.val := hadj1.resolve_left (by simp)
    have h2 : w = v₀.val := hadj2.resolve_left (by simp)
    rw [h1, h2]
    exact v₀.property.1
  · -- Disjunct m: Hasse descent chain from `J_max` to `I_min`
    rw [realize_finOr] at hM
    rcases hM with ⟨m, hm⟩
    rw [epPhiM, realize_exN] at hm
    rcases hm with ⟨ys, hys⟩
    simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF, realize_adjBF,
      realize_liftTerm, realize_newVar, realize_finAnd, realize_epP0_F, realize_epPS_F,
      realize_epEdown_F hG, ht₁, ht₂] at hys
    rcases hys with ⟨⟨⟨⟨⟨⟨⟨⟨_, htop⟩, hX1⟩, _⟩, _⟩, hadjTop⟩, hadjTopSet⟩, hdown⟩, hadjEnd⟩
    rw [mem_hostColSet_colTop] at htop
    rcases htop with ⟨Xtop, hXtop⟩
    rcases hX1 with ⟨X1, hX1⟩
    rw [hXtop] at hadjTop
    have hJ : P.J_max G k u Xtop.val := hadjTop.resolve_left (by simp)
    rw [hXtop, hX1] at hadjTopSet
    have hTopEq : Xtop.val = X1.val := hadjTopSet.resolve_left (by simp)
    have hchain : ∀ r (hr : r ≤ m.val),
        ∃ Xr : {Z : Finset (Fin n) // Z ∈ P.SFamily G k},
          ys ⟨r + 1, by omega⟩ = .set Xr ∧ Xr.val ⊆ X1.val := by
      intro r
      induction r with
      | zero =>
        intro _
        exact ⟨X1, hX1, Finset.Subset.rfl⟩
      | succ r ih =>
        intro hr
        obtain ⟨Xr, hXr, hXrSub⟩ := ih (by omega)
        obtain ⟨Y, Z, hY, hZ, hcov⟩ := hdown ⟨r, by omega⟩
        have hYXr : Y = Xr := HostVertex.set.inj (hY.symm.trans hXr)
        exact ⟨Z, hZ, hcov.2.2.1.1.trans (hYXr ▸ hXrSub)⟩
    obtain ⟨Xend, hXend, hXendSub⟩ := hchain m.val le_rfl
    rw [hXend] at hadjEnd
    have hI : P.I_min G k w Xend.val := hadjEnd.resolve_left (by simp)
    have hw_in_Xtop : w ∈ Xtop.val := hTopEq ▸ hXendSub hI.2.1
    exact (Params.mem_nbrs G u w).mp (hJ.2.1 hw_in_Xtop)

/-- Completeness of `epPhiRec` on `hostRefl P G k`. -/
private theorem epPhiRec_complete {P : Params} {n : ℕ} {G : PRGraph (Fin n)}
    (hG : P.IsForbiddenFree G) {k : ℕ} {vcol : Fin n → Fin (epColorCountV P k)}
    (hvcol : ∀ u w : Fin n, (P.E_res_offdiag G k).Adj u w → vcol u ≠ vcol w)
    {u w : Fin n} (hadj : G.Adj u w) :
    letI := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
    (epPhiRec P k (fvar 0) (fvar 1)).Realize ![HostVertex.vtx u, HostVertex.vtx w]
      (default : Fin 0 → HostVertex P G k) := by
  classical
  let _ := coloredGraphStructure (hostRefl P G k) (hostColSet P k vcol)
  simp only [epPhiRec, FirstOrder.Language.BoundedFormula.realize_sup]
  by_cases hres : P.E_res G k u w
  · by_cases huw : u = w
    · -- Disjunct 0b: residual self-loop
      left; right
      rw [epPhi0b, realize_exN]
      refine ⟨![HostVertex.loop ⟨u, huw ▸ hres⟩], ?_⟩
      simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF, realize_adjBF,
        realize_liftTerm, realize_newVar, realize_epP0_F]
      refine ⟨⟨⟨⟨⟨u, rfl⟩, ?_⟩, ⟨w, rfl⟩⟩, ?_⟩, ?_⟩
      · rw [mem_hostColSet_colLoop]; exact ⟨⟨u, huw ▸ hres⟩, rfl⟩
      · exact Or.inr rfl
      · exact Or.inr huw.symm
    · -- Disjunct 0a: off-diagonal residual edge
      left; left
      rw [epPhi0a, realize_finOr]
      refine ⟨vcol u, ?_⟩
      rw [realize_finOr]
      refine ⟨vcol w, ?_⟩
      have hoff : (P.E_res_offdiag G k).Adj u w := ⟨huw, Or.inl hres⟩
      have hne : vcol u ≠ vcol w := hvcol u w hoff
      split_ifs
      simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF, realize_adjBF]
      refine ⟨⟨?_, ?_⟩, Or.inr hoff⟩
      · rw [mem_hostColSet_colV]; exact ⟨u, rfl, rfl⟩
      · rw [mem_hostColSet_colV]; exact ⟨w, rfl, rfl⟩
  · -- Disjunct m: non-residual edge via `J_max` and Hasse descent to `I_min`
    right
    have hex : ∃ X ∈ P.SFamily G k, w ∈ X ∧ X ⊆ Params.nbrs G u := by
      unfold Params.E_res at hres
      push Not at hres
      exact hres hadj
    let B : Finset (Finset (Fin n)) :=
      Finset.univ.filter (fun X => X ∈ P.SFamily G k ∧ w ∈ X ∧ X ⊆ Params.nbrs G u)
    have hBne : B.Nonempty := by
      rcases hex with ⟨X, hXS, hwX, hXsub⟩
      exact ⟨X, by simp [B, hXS, hwX, hXsub]⟩
    obtain ⟨X1, hX1B, hX1max⟩ := Finset.exists_max_image B Finset.card hBne
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hX1B
    rcases hX1B with ⟨hX1S, hwX1, hX1sub⟩
    have hJ : P.J_max G k u X1 := by
      refine ⟨hX1S, hX1sub, ?_⟩
      rintro ⟨X', hX'S, hX1X', hX'sub⟩
      have hwX' : w ∈ X' := hX1X'.1 hwX1
      have hX'B : X' ∈ B := by simp [B, hX'S, hwX', hX'sub]
      have hle : X'.card ≤ X1.card := hX1max X' hX'B
      have hlt : X1.card < X'.card := Finset.card_lt_card hX1X'
      omega
    obtain ⟨r, f, hf0, hfcov, hfI⟩ :=
      exists_cover_chain_to_I_min X1.card ⟨X1, hX1S⟩ rfl hwX1
    have hr_lt : r < P.d := by
      have hchain : HasChainEndingAt P G k X1 r := by
        refine ⟨fun i => (f i.rev).val, fun i => (f i.rev).property, ?_, ?_⟩
        · intro i j hij
          exact cover_chain_ssubset_of_lt hfcov j.rev i.rev (Fin.rev_lt_rev.mpr hij)
        · have hrev : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)).rev = 0 := by
            ext; simp [Fin.rev]
          dsimp only
          rw [hrev, hf0]
      exact hasChainEndingAt_lt_d hG hchain
    rw [realize_finOr]
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    rw [epPhiM, realize_exN]
    let ys : Fin (r + 2) → HostVertex P G k := fun j =>
      if h0 : j.val = 0 then .top (f 0)
      else .set (f ⟨j.val - 1, by omega⟩)
    refine ⟨ys, ?_⟩
    simp only [FirstOrder.Language.BoundedFormula.realize_inf, realize_colBF, realize_adjBF,
      realize_liftTerm, realize_newVar, realize_finAnd, realize_epP0_F, realize_epPS_F,
      realize_epEdown_F hG]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨u, rfl⟩, ?_⟩, ?_⟩, ?_⟩, ⟨w, rfl⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_hostColSet_colTop]; exact ⟨f 0, by simp [ys]⟩
    · exact ⟨f 0, by simp [ys]⟩
    · exact ⟨f (Fin.last r), by simp [ys, Fin.last]⟩
    · change (hostRefl P G k).Adj (.vtx u) (ys ⟨0, by omega⟩)
      simp only [ys, ↓reduceDIte, hf0]
      exact Or.inr hJ
    · change (hostRefl P G k).Adj (ys ⟨0, by omega⟩) (ys ⟨1, by omega⟩)
      simp only [ys, ↓reduceDIte, Nat.one_ne_zero]
      exact Or.inr rfl
    · intro i
      refine ⟨f i.castSucc, f i.succ, ?_, ?_, hfcov i⟩
      · simp [ys]; congr 1
      · simp [ys, Fin.succ]
    · change (hostRefl P G k).Adj (ys ⟨r + 1, by omega⟩) (.vtx w)
      simp only [ys, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      exact Or.inr hfI

end HasseSparsifier

/-- **Section 5.1 (4-Sort Height-Colored Hasse Sparsifier, `(1) ⇒ (4)`):**
The reflexive host class `hostClassRefl P k C` `∃⁺`-transduces `C` via a fixed equality-free,
negation-free `∃⁺`-transduction. -/
theorem hostClassRefl_epTransduces (P : Params) {k : ℕ}
    (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (C : GraphClass) (hCfree : ∀ n G, C n G → P.IsForbiddenFree G) :
    EPTransduces (hostClassRefl P k C) C := by
  refine ⟨epTransduction P k, epTransduction_isEP P k, ?_⟩
  intro m G hGmem
  have hG : P.IsForbiddenFree G := hCfree m G hGmem
  obtain ⟨vcol, hvcol⟩ := P.E_res_offdiag_colorable hG hk1 hk2
  let N : ℕ := Fintype.card (HostVertex P G k)
  let e : Fin N ≃ HostVertex P G k := (Fintype.equivFin (HostVertex P G k)).symm
  let H : PRGraph (Fin N) := (hostRefl P G k).comapEquiv e
  let colHost : Fin (epTransduction P k).colors → Set (HostVertex P G k) :=
    hostColSet (G := G) P k vcol
  let col : Fin (epTransduction P k).colors → Set (Fin N) := fun c => e ⁻¹' colHost c
  let f : Fin m ↪ Fin N :=
    ⟨fun v => e.symm (.vtx v), fun v₁ v₂ h => HostVertex.vtx.inj (e.symm.injective h)⟩
  refine ⟨N, H, ⟨m, G, hGmem, e, rfl⟩, col, f, ?_, ?_⟩
  · intro x
    dsimp only [H, col]
    rw [realizeIn_comapEquiv (hostRefl P G k) colHost e (epTransduction P k).domain ![x]]
    have hcomp : e ∘ ![x] = ![e x] := by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; rfl
    rw [hcomp]
    have hdom := realize_epP0_F (P := P) (G := G) (k := k) (vcol := vcol)
      (fvar 0) ![e x] (default : Fin 0 → HostVertex P G k)
    change x ∈ Set.range f ↔
      letI := coloredGraphStructure (hostRefl P G k) (hostColSet (G := G) P k vcol)
      (epP0_F P k (fvar 0)).Realize ![e x] (default : Fin 0 → HostVertex P G k)
    rw [hdom]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, e.apply_symm_apply _⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, e.symm_apply_eq.mpr hv.symm⟩
  · intro u w
    dsimp only [H, col]
    rw [realizeIn_comapEquiv (hostRefl P G k) colHost e (epTransduction P k).edge ![f u, f w]]
    have hcomp : e ∘ ![f u, f w] = ![HostVertex.vtx u, HostVertex.vtx w] := by
      funext i
      rcases i with ⟨i, hi⟩
      match i with
      | 0 => exact e.apply_symm_apply _
      | 1 => exact e.apply_symm_apply _
      | _ + 2 => omega
    rw [hcomp]
    let _ := coloredGraphStructure (hostRefl P G k) (hostColSet (G := G) P k vcol)
    change G.Adj u w ↔
      (epPhiRec P k (fvar 0) (fvar 1) ⊔ epPhiRec P k (fvar 1) (fvar 0)).Realize
        ![HostVertex.vtx u, HostVertex.vtx w] (default : Fin 0 → HostVertex P G k)
    rw [FirstOrder.Language.BoundedFormula.realize_sup]
    constructor
    · intro hadj
      exact Or.inl (epPhiRec_complete hG hvcol hadj)
    · rintro (hdir | hrev)
      · exact epPhiRec_sound hG (fvar 0) (fvar 1) ![HostVertex.vtx u, HostVertex.vtx w]
          rfl rfl hdir
      · exact G.symm (epPhiRec_sound hG (fvar 1) (fvar 0) ![HostVertex.vtx u, HostVertex.vtx w]
          rfl rfl hrev)

end MS2601Conj16
