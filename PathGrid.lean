module

public import Defs
public import Ramsey
public import FOBuilder
public import CNFPoset
public import HostGraph
public import HostFO
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# PathGrid: Cross-Disjoint Path Grid of Fixed Profile (Theorem 4.3 Step 2)

Extracts a cross-disjoint path grid of a fixed profile `(ℓ, s)` (`2 ≤ ℓ`, `s : Fin (ℓ + 1) → HostSort3`)
at every size `N : ℕ` whenever `hostClassRefl P k C` fails to be nowhere dense.
-/

namespace MS2601Conj16

/-- A cross-disjoint path grid of fixed profile `(ℓ, s)` of size `N` inside `hostSimp P G k`:
sequences `w p i j` (`0 ≤ p ≤ ℓ`, `i, j : Fin N`) of valid representatives of sort `s p` whose
decoded vertices form paths along `p`, are independent of `j` at `p = 0` and independent of `i`
at `p = ℓ`, and satisfy cross-disjointness `(⋆)`: `i ≠ i' ∧ j ≠ j' → w p i j ≠ w q i' j'`. -/
structure ProfileGrid (P : Params) (k ℓ : ℕ) (s : Fin (ℓ + 1) → HostSort3)
    {n : ℕ} (G : PRGraph (Fin n)) (N : ℕ) where
  rep : (p : Fin (ℓ + 1)) → Fin N → Fin N → Fin ((s p).arity P) → Fin n
  valid : ∀ p i j, (s p).ValidRep P G k (rep p i j)
  left_indep : ∀ i j₁ j₂, rep 0 i j₁ = rep 0 i j₂
  right_indep : ∀ i₁ i₂ j, rep ⟨ℓ, Nat.lt_succ_self ℓ⟩ i₁ j = rep ⟨ℓ, Nat.lt_succ_self ℓ⟩ i₂ j
  step_adj : ∀ (p : Fin ℓ) (i j : Fin N),
    (s p.castSucc).AdjRep P G k (s p.succ) (rep p.castSucc i j) (rep p.succ i j)
  cross_disj : ∀ (p q : Fin (ℓ + 1)) (i i' j j' : Fin N),
    i ≠ i' → j ≠ j' →
    (s p).decode P G k (rep p i j) (valid p i j) ≠
      (s q).decode P G k (rep q i' j') (valid q i' j')

/-! ## Internal Helpers for Theorem 4.3 Step 2 -/

private def ProfileGrid.restrict {P : Params} {k ℓ : ℕ} {s : Fin (ℓ + 1) → HostSort3}
    {n : ℕ} {G : PRGraph (Fin n)} {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂)
    (g : ProfileGrid P k ℓ s G N₂) : ProfileGrid P k ℓ s G N₁ where
  rep p i j := g.rep p (Fin.castLE hle i) (Fin.castLE hle j)
  valid p i j := g.valid p (Fin.castLE hle i) (Fin.castLE hle j)
  left_indep i j₁ j₂ := g.left_indep (Fin.castLE hle i) (Fin.castLE hle j₁) (Fin.castLE hle j₂)
  right_indep i₁ i₂ j := g.right_indep (Fin.castLE hle i₁) (Fin.castLE hle i₂) (Fin.castLE hle j)
  step_adj p i j := g.step_adj p (Fin.castLE hle i) (Fin.castLE hle j)
  cross_disj p q i i' j j' hi hj :=
    g.cross_disj p q (Fin.castLE hle i) (Fin.castLE hle i') (Fin.castLE hle j) (Fin.castLE hle j')
      (fun h => hi (Fin.castLE_injective hle h))
      (fun h => hj (Fin.castLE_injective hle h))

/-- Finite type of path profiles of length `0 ≤ ℓ ≤ 2r + 1` over the three non-loop sorts. -/
private abbrev Profile (r : ℕ) : Type :=
  Σ l : Fin (2 * r + 2), Fin (l.val + 1) → HostSort3

private lemma profile_eq_sort {r : ℕ} {l₁ l₂ : Fin (2 * r + 2)}
    {s₁ : Fin (l₁.val + 1) → HostSort3} {s₂ : Fin (l₂.val + 1) → HostSort3}
    (h : (⟨l₁, s₁⟩ : Profile r) = ⟨l₂, s₂⟩) (idx : Fin (l₂.val + 1)) :
    s₁ ⟨idx.val, by cases h; exact idx.isLt⟩ = s₂ idx := by
  cases h; rfl

/-- Predicate selecting vertices of `hostSimp` outside `P_loop`. -/
private def IsNonLoop {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ} :
    HostVertex P G k → Prop
  | .loop _ => False
  | _ => True

/-- The `HostSort3` tag of a non-loop vertex (defaulting `.loop` to `.p0`). -/
private def sortOf {P : Params} {n : ℕ} {G : PRGraph (Fin n)} {k : ℕ} :
    HostVertex P G k → HostSort3
  | .vtx _ => .p0
  | .loop _ => .p0
  | .set _ => .pS
  | .top _ => .pTop

/-- Deterministic choice of a valid `HostSort3` representative for any non-loop vertex. -/
private noncomputable def chooseRep (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ) :
    (s : HostSort3) → (x : HostVertex P G k) → IsNonLoop x → sortOf x = s →
      Fin (s.arity P) → Fin n
  | _, .vtx v, _, hs => by
    cases hs
    exact fun _ => v
  | _, .loop _, hx, _ => False.elim hx
  | _, .set X, _, hs => by
    cases hs
    exact Classical.choose X.property.2 ∘ P.idxEquiv
  | _, .top X, _, hs => by
    cases hs
    exact Classical.choose X.property.2 ∘ P.idxEquiv

private lemma chooseRep_valid (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    (s : HostSort3) (x : HostVertex P G k) (hx : IsNonLoop x) (hs : sortOf x = s) :
    s.ValidRep P G k (chooseRep P G k s x hx hs) := by
  cases x with
  | vtx v =>
    cases hs
    trivial
  | loop u =>
    exact False.elim hx
  | set X =>
    cases hs
    have hz : P.thetaSet G (Classical.choose X.property.2) = X.val :=
      Classical.choose_spec X.property.2
    have hcomp : (Classical.choose X.property.2 ∘ P.idxEquiv) ∘ P.idxEquiv.symm =
        Classical.choose X.property.2 := by
      funext a
      simp
    change P.thetaSet G ((Classical.choose X.property.2 ∘ P.idxEquiv) ∘ P.idxEquiv.symm) ∈
      P.SFamily G k
    rw [hcomp, hz]
    exact X.property
  | top X =>
    cases hs
    have hz : P.thetaSet G (Classical.choose X.property.2) = X.val :=
      Classical.choose_spec X.property.2
    have hcomp : (Classical.choose X.property.2 ∘ P.idxEquiv) ∘ P.idxEquiv.symm =
        Classical.choose X.property.2 := by
      funext a
      simp
    change P.thetaSet G ((Classical.choose X.property.2 ∘ P.idxEquiv) ∘ P.idxEquiv.symm) ∈
      P.SFamily G k
    rw [hcomp, hz]
    exact X.property

private lemma chooseRep_decode (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    (s : HostSort3) (x : HostVertex P G k) (hx : IsNonLoop x) (hs : sortOf x = s) :
    s.decode P G k (chooseRep P G k s x hx hs) (chooseRep_valid P G k s x hx hs) = x := by
  cases x with
  | vtx v =>
    cases hs
    rfl
  | loop u =>
    exact False.elim hx
  | set X =>
    cases hs
    have hz : P.thetaSet G (Classical.choose X.property.2) = X.val :=
      Classical.choose_spec X.property.2
    have hcomp : (Classical.choose X.property.2 ∘ P.idxEquiv) ∘ P.idxEquiv.symm =
        Classical.choose X.property.2 := by
      funext a
      simp
    have hset : P.thetaSet G ((Classical.choose X.property.2 ∘ P.idxEquiv) ∘ P.idxEquiv.symm) =
        X.val := by
      rw [hcomp, hz]
    change HostVertex.set ⟨P.thetaSet G ((Classical.choose X.property.2 ∘ P.idxEquiv) ∘
        P.idxEquiv.symm), _⟩ = HostVertex.set X
    congr 1
    exact Subtype.ext hset
  | top X =>
    cases hs
    have hz : P.thetaSet G (Classical.choose X.property.2) = X.val :=
      Classical.choose_spec X.property.2
    have hcomp : (Classical.choose X.property.2 ∘ P.idxEquiv) ∘ P.idxEquiv.symm =
        Classical.choose X.property.2 := by
      funext a
      simp
    have hset : P.thetaSet G ((Classical.choose X.property.2 ∘ P.idxEquiv) ∘ P.idxEquiv.symm) =
        X.val := by
      rw [hcomp, hz]
    change HostVertex.top ⟨P.thetaSet G ((Classical.choose X.property.2 ∘ P.idxEquiv) ∘
        P.idxEquiv.symm), _⟩ = HostVertex.top X
    congr 1
    exact Subtype.ext hset

private lemma chooseRep_congr (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    (s : HostSort3) {x₁ x₂ : HostVertex P G k} (h : x₁ = x₂)
    (hx₁ : IsNonLoop x₁) (hs₁ : sortOf x₁ = s)
    (hx₂ : IsNonLoop x₂) (hs₂ : sortOf x₂ = s) :
    chooseRep P G k s x₁ hx₁ hs₁ = chooseRep P G k s x₂ hx₂ hs₂ := by
  subst h
  rfl

/-- The unique neighbor of `.loop u` in `(hostSimp P G k).toSimpleGraph` is `.vtx u.val`. -/
private lemma hostSimp_adj_loop_iff (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    (u : {u : Fin n // P.E_res G k u u}) (x : HostVertex P G k) :
    (hostSimp P G k).toSimpleGraph.Adj (.loop u) x ↔ x = .vtx u.val := by
  constructor
  · rintro ⟨_, hadj⟩
    cases x with
    | vtx v =>
      simp only [hostSimp, hostSimpAdj] at hadj
      rw [hadj]
    | loop _ => exact False.elim hadj
    | set _ => exact False.elim hadj
    | top _ => exact False.elim hadj
  · rintro rfl
    constructor
    · intro h
      cases h
    · simp only [hostSimp, hostSimpAdj]

private lemma hostSimp_adj_loop_right_iff (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    (u : {u : Fin n // P.E_res G k u u}) (x : HostVertex P G k) :
    (hostSimp P G k).toSimpleGraph.Adj x (.loop u) ↔ x = .vtx u.val := by
  rw [(hostSimp P G k).toSimpleGraph.adj_comm]
  exact hostSimp_adj_loop_iff P G k u x

/-- Loop-center repair: in any depth-`r` minor model of `K_t` (`t ≥ 3`) inside `hostSimp`,
every branch set admits a non-loop center of radius `≤ r`. -/
private lemma repair_centers (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k r t : ℕ) (ht : 3 ≤ t)
    (M : ShallowMinorModel r (⊤ : SimpleGraph (Fin t)) (hostSimp P G k).toSimpleGraph) :
    ∃ center' : Fin t → HostVertex P G k,
      (∀ u, IsNonLoop (center' u)) ∧
      (∀ u, center' u ∈ M.branch u) ∧
      (∀ u, ∀ x ∈ M.branch u, ∃ w : (hostSimp P G k).toSimpleGraph.Walk (center' u) x,
        w.length ≤ r ∧ ∀ y ∈ w.support, y ∈ M.branch u) := by
  let center' : Fin t → HostVertex P G k := fun u =>
    match M.center u with
    | .loop w => .vtx w.val
    | x => x
  have hnonloop : ∀ u, IsNonLoop (center' u) := by
    intro u
    dsimp only [center']
    cases M.center u <;> trivial
  have hbranch_vtx : ∀ u (w : {u : Fin n // P.E_res G k u u}),
      M.center u = .loop w → HostVertex.vtx w.val ∈ M.branch u := by
    intro u w hcu
    by_contra hnotmem
    have hsingleton : ∀ x ∈ M.branch u, x = .loop w := by
      intro x hx
      obtain ⟨p, _, hp_supp⟩ := M.radius_le u x hx
      obtain ⟨q, hq_supp⟩ : ∃ q : (hostSimp P G k).toSimpleGraph.Walk (.loop w) x,
          ∀ y ∈ q.support, y ∈ M.branch u :=
        ⟨p.copy hcu rfl, fun y hy => hp_supp y (by simpa using hy)⟩
      cases q with
      | nil => rfl
      | cons hadj q' =>
        rename_i z
        have hz_eq : z = .vtx w.val := (hostSimp_adj_loop_iff P G k w z).mp hadj
        have hz_mem : z ∈ M.branch u :=
          hq_supp z (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr q'.start_mem_support)
        exact False.elim (hnotmem (hz_eq ▸ hz_mem))
    have hexists_pair : ∃ v₁ v₂ : Fin t, v₁ ≠ u ∧ v₂ ≠ u ∧ v₁ ≠ v₂ := by
      by_cases h0 : u.val = 0
      · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
          (intro h; have := congrArg Fin.val h; dsimp at this; omega)
      · by_cases h1 : u.val = 1
        · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
            (intro h; have := congrArg Fin.val h; dsimp at this; omega)
        · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩ <;>
            (intro h; have := congrArg Fin.val h; dsimp at this; omega)
    obtain ⟨v₁, v₂, hv₁u, hv₂u, hv₁₂⟩ := hexists_pair
    obtain ⟨x₁, hx₁, y₁, hy₁, hadj₁⟩ := M.adj u v₁ hv₁u.symm
    obtain ⟨x₂, hx₂, y₂, hy₂, hadj₂⟩ := M.adj u v₂ hv₂u.symm
    rw [hsingleton x₁ hx₁] at hadj₁
    rw [hsingleton x₂ hx₂] at hadj₂
    have hy₁_eq : y₁ = .vtx w.val := (hostSimp_adj_loop_iff P G k w y₁).mp hadj₁
    have hy₂_eq : y₂ = .vtx w.val := (hostSimp_adj_loop_iff P G k w y₂).mp hadj₂
    have hdisj := Set.disjoint_left.mp (M.disjoint v₁ v₂ hv₁₂)
    exact hdisj hy₁ (by rw [hy₁_eq, ← hy₂_eq]; exact hy₂)
  refine ⟨center', hnonloop, ?_, ?_⟩
  · intro u
    dsimp only [center']
    cases hcu : M.center u with
    | loop w => exact hbranch_vtx u w hcu
    | vtx v => have hcm := M.center_mem u; rw [hcu] at hcm; exact hcm
    | set X => have hcm := M.center_mem u; rw [hcu] at hcm; exact hcm
    | top X => have hcm := M.center_mem u; rw [hcu] at hcm; exact hcm
  · intro u x hx
    dsimp only [center']
    cases hcu : M.center u with
    | loop w =>
      have hv_mem : HostVertex.vtx w.val ∈ M.branch u := hbranch_vtx u w hcu
      have hr : 1 ≤ r := by
        obtain ⟨p₀, hp₀_len, _⟩ := M.radius_le u (.vtx w.val) hv_mem
        obtain ⟨q₀, hq₀_len⟩ : ∃ q₀ : (hostSimp P G k).toSimpleGraph.Walk (.loop w) (.vtx w.val),
            q₀.length ≤ r :=
          ⟨p₀.copy hcu rfl, by simpa using hp₀_len⟩
        cases q₀ with
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hq₀_len; omega
      by_cases hxw : x = .loop w
      · subst hxw
        have hadj : (hostSimp P G k).toSimpleGraph.Adj (.vtx w.val) (.loop w) :=
          (hostSimp_adj_loop_right_iff P G k w (.vtx w.val)).mpr rfl
        refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, ?_⟩
        · simp [hr]
        · intro y hy
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact hv_mem
          · have hcm := M.center_mem u; rw [hcu] at hcm; exact hcm
      · obtain ⟨p, hp_len, hp_supp⟩ := M.radius_le u x hx
        obtain ⟨q, hq_len, hq_supp⟩ : ∃ q : (hostSimp P G k).toSimpleGraph.Walk (.loop w) x,
            q.length ≤ r ∧ ∀ y ∈ q.support, y ∈ M.branch u :=
          ⟨p.copy hcu rfl, by simpa using hp_len, fun y hy => hp_supp y (by simpa using hy)⟩
        cases q with
        | nil => exact False.elim (hxw rfl)
        | cons hadj q' =>
          rename_i z
          have hz_eq : z = .vtx w.val := (hostSimp_adj_loop_iff P G k w z).mp hadj
          subst hz_eq
          refine ⟨q', ?_, ?_⟩
          · simp only [SimpleGraph.Walk.length_cons] at hq_len
            omega
          · intro y hy
            exact hq_supp y (by simp only [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr hy)
    | vtx v =>
      obtain ⟨p, hp_len, hp_supp⟩ := M.radius_le u x hx
      refine ⟨p.copy hcu rfl, by simpa using hp_len, fun y hy => hp_supp y (by simpa using hy)⟩
    | set X =>
      obtain ⟨p, hp_len, hp_supp⟩ := M.radius_le u x hx
      refine ⟨p.copy hcu rfl, by simpa using hp_len, fun y hy => hp_supp y (by simpa using hy)⟩
    | top X =>
      obtain ⟨p, hp_len, hp_supp⟩ := M.radius_le u x hx
      refine ⟨p.copy hcu rfl, by simpa using hp_len, fun y hy => hp_supp y (by simpa using hy)⟩

/-- Every vertex on a simple path in `hostSimp` between non-loop endpoints avoids `P_loop`. -/
private lemma isNonLoop_getVert_of_isPath (P : Params) {n : ℕ} (G : PRGraph (Fin n)) (k : ℕ)
    {u v : HostVertex P G k} (hu : IsNonLoop u) (hv : IsNonLoop v)
    (p : (hostSimp P G k).toSimpleGraph.Walk u v) (hp : p.IsPath)
    {m : ℕ} (hm : m ≤ p.length) :
    IsNonLoop (p.getVert m) := by
  by_cases hm0 : m = 0
  · subst hm0
    simpa using hu
  · by_cases hml : m = p.length
    · subst hml
      simpa using hv
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hm_lt : m < p.length := Nat.lt_of_le_of_ne hm hml
      cases hvm : p.getVert m with
      | loop w =>
        have hadj_prev : (hostSimp P G k).toSimpleGraph.Adj (p.getVert (m - 1)) (.loop w) := by
          have h1 := p.adj_getVert_succ (i := m - 1) (by omega)
          rwa [Nat.sub_add_cancel hm_pos, hvm] at h1
        have hadj_next : (hostSimp P G k).toSimpleGraph.Adj (.loop w) (p.getVert (m + 1)) := by
          have h2 := p.adj_getVert_succ (i := m) hm_lt
          rwa [hvm] at h2
        have hprev : p.getVert (m - 1) = .vtx w.val :=
          (hostSimp_adj_loop_right_iff P G k w _).mp hadj_prev
        have hnext : p.getVert (m + 1) = .vtx w.val :=
          (hostSimp_adj_loop_iff P G k w _).mp hadj_next
        have heq : p.getVert (m - 1) = p.getVert (m + 1) := hprev.trans hnext.symm
        rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at heq
        have hidx : m - 1 = m + 1 := (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq
        omega
      | vtx _ => trivial
      | set _ => trivial
      | top _ => trivial

/-- **Theorem 4.3 Step 2 (Cross-Disjoint Path Grid of Fixed Profile):**
If `hostClassRefl P k C` is not nowhere dense, then there exists a fixed profile `(ℓ, s)` with
`2 ≤ ℓ` realized by a `ProfileGrid` of every size `N : ℕ` in some `G ∈ C`. -/
theorem exists_fixed_profile_of_not_nowhereDense (P : Params) {k : ℕ}
    (hk1 : P.Q₀ + P.L - 1 ≤ k) (hk2 : P.N₀ + 1 ≤ k)
    (C : GraphClass) (hCfree : ∀ n G, C n G → P.IsForbiddenFree G)
    (hNotND : ¬ NowhereDense (hostClassRefl P k C)) :
    ∃ (ℓ : ℕ) (_hℓ : 2 ≤ ℓ) (s : Fin (ℓ + 1) → HostSort3),
      ∀ N : ℕ, ∃ (n : ℕ) (G : PRGraph (Fin n)), C n G ∧ Nonempty (ProfileGrid P k ℓ s G N) := by
  simp only [NowhereDense] at hNotND
  push Not at hNotND
  obtain ⟨r, hr⟩ := hNotND
  -- Step A: For every target size `N`, extract some profile `prof : Profile r` with `2 ≤ prof.1.val`
  -- realized by a `ProfileGrid` of size `N` in some `G ∈ C`.
  have h_each : ∀ N : ℕ, ∃ prof : Profile r, 2 ≤ prof.1.val ∧
      ∃ (n : ℕ) (G : PRGraph (Fin n)), C n G ∧
        Nonempty (ProfileGrid P k prof.1.val prof.2 G N) := by
    intro N
    let N' : ℕ := max (max N 1) (hostBicliqueBound P k)
    have hN_le : N ≤ N' := (le_max_left N 1).trans (le_max_left _ _)
    have h1_le : 1 ≤ N' := (le_max_right N 1).trans (le_max_left _ _)
    have hR_le : hostBicliqueBound P k ≤ N' := le_max_right _ _
    let M' : ℕ := max 2 (bipartiteRamseyNumber (Profile r) 1 N')
    have hM'2 : 2 ≤ M' := le_max_left _ _
    have hM'R : bipartiteRamseyNumber (Profile r) 1 N' ≤ M' := le_max_right _ _
    obtain ⟨m, H, ⟨n, G, hCG, e, rfl⟩, hSM⟩ := hr (2 * M')
    have hSM_simp : HasShallowMinor (hostSimp P G k).toSimpleGraph r
        (⊤ : SimpleGraph (Fin (2 * M'))) := by
      have h1 := (hasShallowMinor_comapEquiv_iff (hostRefl P G k) e
        (⊤ : SimpleGraph (Fin (2 * M')))).mp hSM
      rwa [hostRefl_toSimpleGraph_eq] at h1
    obtain ⟨M⟩ := hSM_simp
    obtain ⟨center', hcenter_nl, hcenter_mem, hcenter_rad⟩ :=
      repair_centers P G k r (2 * M') (by omega) M
    let leftIdx : Fin M' → Fin (2 * M') := fun i => ⟨i.val, by omega⟩
    let rightIdx : Fin M' → Fin (2 * M') := fun j => ⟨M' + j.val, by omega⟩
    have hleft_inj : Function.Injective leftIdx := by
      intro i₁ i₂ h
      have hv := congrArg Fin.val h
      dsimp only [leftIdx] at hv
      exact Fin.ext hv
    have hright_inj : Function.Injective rightIdx := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h
      dsimp only [rightIdx] at hv
      exact Fin.ext (by omega)
    have hlr_ne : ∀ i j : Fin M', leftIdx i ≠ rightIdx j := by
      intro i j h
      have hv := congrArg Fin.val h
      dsimp only [leftIdx, rightIdx] at hv
      omega
    -- Build a simple path `p i j` in `(hostSimp P G k).toSimpleGraph` from `center' (leftIdx i)`
    -- to `center' (rightIdx j)` staying inside `M.branch (leftIdx i) ∪ M.branch (rightIdx j)`.
    have hpath_exists : ∀ i j : Fin M',
        ∃ p : (hostSimp P G k).toSimpleGraph.Walk (center' (leftIdx i)) (center' (rightIdx j)),
          p.IsPath ∧ 1 ≤ p.length ∧ p.length ≤ 2 * r + 1 ∧
          ∀ z ∈ p.support, z ∈ M.branch (leftIdx i) ∪ M.branch (rightIdx j) := by
      intro i j
      obtain ⟨x, hx, y, hy, hxy⟩ := M.adj (leftIdx i) (rightIdx j) (hlr_ne i j)
      obtain ⟨w₁, hw₁_len, hw₁_supp⟩ := hcenter_rad (leftIdx i) x hx
      obtain ⟨w₂, hw₂_len, hw₂_supp⟩ := hcenter_rad (rightIdx j) y hy
      let w_raw := w₁.append (SimpleGraph.Walk.cons hxy w₂.reverse)
      let p := w_raw.bypass
      have hp_path : p.IsPath := w_raw.bypass_isPath
      have hp_len_le : p.length ≤ 2 * r + 1 := by
        have h1 : p.length ≤ w_raw.length := w_raw.length_bypass_le_length
        simp only [w_raw, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_reverse] at h1
        omega
      have hp_len_pos : 1 ≤ p.length := by
        by_contra h0
        have hlen0 : p.length = 0 := by omega
        have heq : center' (leftIdx i) = center' (rightIdx j) := by
          calc center' (leftIdx i)
            _ = p.getVert 0 := p.getVert_zero.symm
            _ = p.getVert p.length := by rw [hlen0]
            _ = center' (rightIdx j) := p.getVert_length
        have hdisj := Set.disjoint_left.mp (M.disjoint (leftIdx i) (rightIdx j) (hlr_ne i j))
        exact hdisj (hcenter_mem (leftIdx i)) (heq ▸ hcenter_mem (rightIdx j))
      have hp_supp : ∀ z ∈ p.support, z ∈ M.branch (leftIdx i) ∪ M.branch (rightIdx j) := by
        intro z hz
        have hzr : z ∈ w_raw.support := w_raw.support_bypass_subset_support hz
        simp only [w_raw, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_reverse, List.mem_cons, List.mem_reverse] at hzr
        rcases hzr with h1 | rfl | h2
        · exact Or.inl (hw₁_supp z h1)
        · exact Or.inl hx
        · exact Or.inr (hw₂_supp z h2)
      exact ⟨p, hp_path, hp_len_pos, hp_len_le, hp_supp⟩
    choose p hp_path hp_pos hp_le hp_supp using hpath_exists
    -- Color `(i, j) : Fin M' × Fin M'` by the profile of `p i j` and apply bipartite Ramsey.
    let χ : Fin M' → Fin M' → Profile r := fun i j =>
      ⟨⟨(p i j).length, Nat.lt_succ_of_le (hp_le i j)⟩, fun idx => sortOf ((p i j).getVert idx.val)⟩
    obtain ⟨prof, φ, ψ, hχ⟩ := bipartite_ramsey_one N' hM'R χ
    let ℓ : ℕ := prof.1.val
    let s : Fin (ℓ + 1) → HostSort3 := prof.2
    have hlen : ∀ i j : Fin N', (p (φ i) (ψ j)).length = ℓ := by
      intro i j
      exact congrArg (fun x : Profile r => x.1.val) (hχ i j)
    have hsort : ∀ (idx : Fin (ℓ + 1)) (i j : Fin N'),
        sortOf ((p (φ i) (ψ j)).getVert idx.val) = s idx := by
      intro idx i j
      have h := profile_eq_sort (hχ i j) idx
      exact h
    -- Prove `2 ≤ ℓ`: `ℓ ≥ 1` from any pair `(0, 0)`, and `ℓ ≠ 1` by Step 1 (`hostSimp_biclique_free`).
    have hℓ_ge1 : 1 ≤ ℓ := by
      have i0 : Fin N' := ⟨0, h1_le⟩
      rw [← hlen i0 i0]
      exact hp_pos (φ i0) (ψ i0)
    have hℓ_ne1 : ℓ ≠ 1 := by
      intro hℓ1
      let U : Fin (hostBicliqueBound P k) → HostVertex P G k :=
        fun i => center' (leftIdx (φ (Fin.castLE hR_le i)))
      let V : Fin (hostBicliqueBound P k) → HostVertex P G k :=
        fun j => center' (rightIdx (ψ (Fin.castLE hR_le j)))
      have hU_inj : Function.Injective U := by
        intro i₁ i₂ heq
        by_contra hne
        have hidx_ne : leftIdx (φ (Fin.castLE hR_le i₁)) ≠ leftIdx (φ (Fin.castLE hR_le i₂)) := by
          intro h
          exact hne (Fin.castLE_injective hR_le (φ.injective (hleft_inj h)))
        have hdisj := Set.disjoint_left.mp (M.disjoint _ _ hidx_ne)
        have h2 := hcenter_mem (leftIdx (φ (Fin.castLE hR_le i₂)))
        dsimp only [U] at heq
        rw [← heq] at h2
        exact hdisj (hcenter_mem _) h2
      have hV_inj : Function.Injective V := by
        intro j₁ j₂ heq
        by_contra hne
        have hidx_ne : rightIdx (ψ (Fin.castLE hR_le j₁)) ≠ rightIdx (ψ (Fin.castLE hR_le j₂)) := by
          intro h
          exact hne (Fin.castLE_injective hR_le (ψ.injective (hright_inj h)))
        have hdisj := Set.disjoint_left.mp (M.disjoint _ _ hidx_ne)
        have h2 := hcenter_mem (rightIdx (ψ (Fin.castLE hR_le j₂)))
        dsimp only [V] at heq
        rw [← heq] at h2
        exact hdisj (hcenter_mem _) h2
      have hUV_disj : ∀ i j, U i ≠ V j := by
        intro i j heq
        let u := leftIdx (φ (Fin.castLE hR_le i))
        let v := rightIdx (ψ (Fin.castLE hR_le j))
        have hdisj := Set.disjoint_left.mp (M.disjoint u v (hlr_ne _ _))
        have hv : center' v ∈ M.branch v := hcenter_mem v
        dsimp only [U, V] at heq
        rw [← heq] at hv
        exact hdisj (hcenter_mem u) hv
      have hUV_adj : ∀ i j, (hostSimp P G k).Adj (U i) (V j) := by
        intro i j
        let i' := Fin.castLE hR_le i
        let j' := Fin.castLE hR_le j
        have hplen : (p (φ i') (ψ j')).length = 1 := (hlen i' j').trans hℓ1
        have hadj := (p (φ i') (ψ j')).adj_getVert_succ (i := 0) (by omega)
        have h0 : (p (φ i') (ψ j')).getVert 0 = U i := SimpleGraph.Walk.getVert_zero _
        have h1 : (p (φ i') (ψ j')).getVert 1 = V j := by
          rw [← hplen]
          exact SimpleGraph.Walk.getVert_length _
        rw [h0, h1] at hadj
        exact hadj.2
      exact hostSimp_biclique_free P (hCfree n G hCG) hk1 hk2 U V hU_inj hV_inj hUV_disj hUV_adj
    have hℓ_ge2 : 2 ≤ ℓ := by omega
    -- Build `ProfileGrid P k ℓ s G N'` from the monochromatic paths and restrict to `N`.
    have hnl : ∀ (idx : Fin (ℓ + 1)) (i j : Fin N'),
        IsNonLoop ((p (φ i) (ψ j)).getVert idx.val) := by
      intro idx i j
      exact isNonLoop_getVert_of_isPath P G k
        (hcenter_nl (leftIdx (φ i))) (hcenter_nl (rightIdx (ψ j)))
        (p (φ i) (ψ j)) (hp_path (φ i) (ψ j)) (by rw [hlen i j]; exact Nat.le_of_lt_succ idx.isLt)
    let grid' : ProfileGrid P k ℓ s G N' :=
      { rep := fun idx i j =>
          chooseRep P G k (s idx) ((p (φ i) (ψ j)).getVert idx.val)
            (hnl idx i j) (hsort idx i j)
        valid := fun idx i j =>
          chooseRep_valid P G k (s idx) ((p (φ i) (ψ j)).getVert idx.val)
            (hnl idx i j) (hsort idx i j)
        left_indep := fun i j₁ j₂ => by
          apply chooseRep_congr
          simp only [Fin.val_zero, SimpleGraph.Walk.getVert_zero]
        right_indep := fun i₁ i₂ j => by
          apply chooseRep_congr
          dsimp only
          calc (p (φ i₁) (ψ j)).getVert ℓ
            _ = (p (φ i₁) (ψ j)).getVert (p (φ i₁) (ψ j)).length := by rw [hlen i₁ j]
            _ = center' (rightIdx (ψ j)) := SimpleGraph.Walk.getVert_length _
            _ = (p (φ i₂) (ψ j)).getVert (p (φ i₂) (ψ j)).length :=
                  (SimpleGraph.Walk.getVert_length _).symm
            _ = (p (φ i₂) (ψ j)).getVert ℓ := by rw [hlen i₂ j]
        step_adj := fun q i j => by
          refine ⟨chooseRep_valid P G k _ _ _ _, chooseRep_valid P G k _ _ _ _, ?_⟩
          rw [chooseRep_decode, chooseRep_decode]
          have hadj := (p (φ i) (ψ j)).adj_getVert_succ (i := q.val)
            (by rw [hlen i j]; exact q.isLt)
          exact hadj.2
        cross_disj := fun q₁ q₂ i i' j j' hi hj => by
          rw [chooseRep_decode, chooseRep_decode]
          intro heq
          have hm1 : (p (φ i) (ψ j)).getVert q₁.val ∈
              M.branch (leftIdx (φ i)) ∪ M.branch (rightIdx (ψ j)) :=
            hp_supp (φ i) (ψ j) _ (SimpleGraph.Walk.getVert_mem_support _ _)
          have hm2 : (p (φ i') (ψ j')).getVert q₂.val ∈
              M.branch (leftIdx (φ i')) ∪ M.branch (rightIdx (ψ j')) :=
            hp_supp (φ i') (ψ j') _ (SimpleGraph.Walk.getVert_mem_support _ _)
          rw [← heq] at hm2
          rcases hm1 with h1L | h1R <;> rcases hm2 with h2L | h2R
          · have hne : leftIdx (φ i) ≠ leftIdx (φ i') :=
              fun h => hi (φ.injective (hleft_inj h))
            exact Set.disjoint_left.mp (M.disjoint _ _ hne) h1L h2L
          · exact Set.disjoint_left.mp (M.disjoint _ _ (hlr_ne _ _)) h1L h2R
          · exact Set.disjoint_left.mp (M.disjoint _ _ (hlr_ne _ _).symm) h1R h2L
          · have hne : rightIdx (ψ j) ≠ rightIdx (ψ j') :=
              fun h => hj (ψ.injective (hright_inj h))
            exact Set.disjoint_left.mp (M.disjoint _ _ hne) h1R h2R }
    exact ⟨prof, hℓ_ge2, n, G, hCG, ⟨grid'.restrict hN_le⟩⟩
  -- Step B: Pigeonhole over the finite type `Profile r` to fix one profile realized at all `N`.
  choose f hf_ge2 hf_grid using h_each
  have h_inf : ∃ prof : Profile r, ∀ M : ℕ, ∃ N ≥ M, f N = prof := by
    by_contra h
    push Not at h
    choose B hB using h
    let N₀ : ℕ := Finset.univ.sup B
    exact hB (f N₀) N₀ (Finset.le_sup (Finset.mem_univ (f N₀))) rfl
  obtain ⟨prof, hprof⟩ := h_inf
  have hprof_ge2 : 2 ≤ prof.1.val := by
    obtain ⟨N₀, _, hEq⟩ := hprof 0
    rw [← hEq]
    exact hf_ge2 N₀
  refine ⟨prof.1.val, hprof_ge2, prof.2, ?_⟩
  intro N
  obtain ⟨N₁, hN₁, hEq⟩ := hprof N
  obtain ⟨n, G, hCG, ⟨g⟩⟩ := hf_grid N₁
  rw [hEq] at g
  exact ⟨n, G, hCG, ⟨g.restrict hN₁⟩⟩

end MS2601Conj16
