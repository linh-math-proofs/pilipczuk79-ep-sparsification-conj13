module

public import Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# FOBuilder: First-Order and Existential-Positive Formula Combinators

Reusable term-parameterized combinators over `coloredGraphLanguage k` (`Defs.lean`), together with
exact `.Realize` lemmas, `IsEPBoundedFormula` closure lemmas, and isomorphism-transport lemmas for
`RealizeIn`, `RealizesTransduction`, `HasShallowMinor`, and `NowhereDense`.
-/

namespace MS2601Conj16

section TermAndFormulaCombinators

variable {k : ℕ} {α : Type*}

/-- Free variable term in `coloredGraphLanguage k`. -/
abbrev fvar {n : ℕ} (a : α) : (coloredGraphLanguage k).Term (α ⊕ Fin n) :=
  FirstOrder.Language.Term.var (.inl a)

/-- Bound variable term in `coloredGraphLanguage k`. -/
abbrev bvar {n : ℕ} (i : Fin n) : (coloredGraphLanguage k).Term (α ⊕ Fin n) :=
  FirstOrder.Language.Term.var (.inr i)

/-- Lift a term from `n` bound variables to `n + m` bound variables via `Fin.castAdd m`. -/
def liftTerm {n : ℕ} (m : ℕ) (t : (coloredGraphLanguage k).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage k).Term (α ⊕ Fin (n + m)) :=
  t.relabel (Sum.map id (Fin.castAdd m))

/-- The `j`-th newly introduced bound variable after extending `n` bound variables by `m`. -/
abbrev newVar {n m : ℕ} (j : Fin m) : (coloredGraphLanguage k).Term (α ⊕ Fin (n + m)) :=
  FirstOrder.Language.Term.var (.inr (Fin.natAdd n j))

/-- Atomic adjacency bounded formula `E(t₁, t₂)`. -/
def adjBF {n : ℕ} (t₁ t₂ : (coloredGraphLanguage k).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage k).BoundedFormula α n :=
  FirstOrder.Language.BoundedFormula.rel ColoredGraphRel.adj ![t₁, t₂]

/-- Atomic color bounded formula `P_c(t)`. -/
def colBF {n : ℕ} (c : Fin k) (t : (coloredGraphLanguage k).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage k).BoundedFormula α n :=
  FirstOrder.Language.BoundedFormula.rel (ColoredGraphRel.color c) ![t]

/-- Atomic equality bounded formula `t₁ = t₂`. -/
def eqBF {n : ℕ} (t₁ t₂ : (coloredGraphLanguage k).Term (α ⊕ Fin n)) :
    (coloredGraphLanguage k).BoundedFormula α n :=
  FirstOrder.Language.BoundedFormula.equal t₁ t₂

/-- Existential quantification over `m` fresh bound variables (appended via `Fin.append`). -/
def exN {L : FirstOrder.Language} {α : Type*} {n : ℕ} :
    (m : ℕ) → L.BoundedFormula α (n + m) → L.BoundedFormula α n :=
  Nat.rec (motive := fun m => L.BoundedFormula α (n + m) → L.BoundedFormula α n)
    (fun φ => φ)
    (fun _ ih φ => ih φ.ex)

/-- Universal quantification over `m` fresh bound variables (appended via `Fin.append`). -/
def allN {L : FirstOrder.Language} {α : Type*} {n : ℕ} :
    (m : ℕ) → L.BoundedFormula α (n + m) → L.BoundedFormula α n :=
  Nat.rec (motive := fun m => L.BoundedFormula α (n + m) → L.BoundedFormula α n)
    (fun φ => φ)
    (fun _ ih φ => ih φ.all)

/-- Finite conjunction indexed by `Fin m`. -/
def finAnd {L : FirstOrder.Language} {α : Type*} {n m : ℕ}
    (φ : Fin m → L.BoundedFormula α n) : L.BoundedFormula α n :=
  (List.ofFn φ).foldr (· ⊓ ·) ⊤

/-- Finite disjunction indexed by `Fin m`. -/
def finOr {L : FirstOrder.Language} {α : Type*} {n m : ℕ}
    (φ : Fin m → L.BoundedFormula α n) : L.BoundedFormula α n :=
  (List.ofFn φ).foldr (· ⊔ ·) ⊥

private lemma fin_append_zero {V : Type*} {n : ℕ} (xs : Fin n → V) (ys : Fin 0 → V) :
    Fin.append xs ys = xs := by
  funext i
  simpa using Fin.append_left xs ys i

private lemma fin_snoc_append {V : Type*} {n m : ℕ} (xs : Fin n → V) (ys : Fin m → V) (y : V) :
    Fin.snoc (Fin.append xs ys) y = Fin.append xs (Fin.snoc ys y) := by
  funext i
  refine Fin.addCases (m := n) (n := m + 1) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    have hcast : Fin.castAdd (m + 1) j = (Fin.castAdd m j).castSucc := by ext; rfl
    rw [hcast, Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · have hlast : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := by ext; rfl
      rw [hlast, Fin.snoc_last]
      exact Fin.snoc_last (α := fun _ => V) y (Fin.append xs ys)
    · have hsucc : Fin.natAdd n j'.castSucc = (Fin.natAdd n j').castSucc := by ext; rfl
      rw [hsucc]
      simp only [Fin.snoc_castSucc, Fin.append_right]

@[simp]
theorem realize_liftTerm {V : Type*} (G : PRGraph V) (col : Fin k → Set V)
    {n m : ℕ} (t : (coloredGraphLanguage k).Term (α ⊕ Fin n))
    (v : α → V) (xs : Fin n → V) (ys : Fin m → V) :
    letI := coloredGraphStructure G col
    (liftTerm m t).realize (Sum.elim v (Fin.append xs ys)) =
      t.realize (Sum.elim v xs) := by
  simp only [liftTerm, FirstOrder.Language.Term.realize_relabel]
  congr 1
  funext x
  cases x <;> simp [Fin.append_left]

@[simp]
theorem realize_newVar {V : Type*} (G : PRGraph V) (col : Fin k → Set V)
    {n m : ℕ} (j : Fin m) (v : α → V) (xs : Fin n → V) (ys : Fin m → V) :
    letI := coloredGraphStructure G col
    (newVar (k := k) (α := α) (n := n) j).realize (Sum.elim v (Fin.append xs ys)) = ys j := by
  simp [newVar, Fin.append_right]

@[simp]
theorem realize_adjBF {V : Type*} (G : PRGraph V) (col : Fin k → Set V)
    {n : ℕ} (t₁ t₂ : (coloredGraphLanguage k).Term (α ⊕ Fin n))
    (v : α → V) (xs : Fin n → V) :
    letI := coloredGraphStructure G col
    (adjBF t₁ t₂).Realize v xs ↔
      G.Adj (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rfl

@[simp]
theorem realize_colBF {V : Type*} (G : PRGraph V) (col : Fin k → Set V)
    {n : ℕ} (c : Fin k) (t : (coloredGraphLanguage k).Term (α ⊕ Fin n))
    (v : α → V) (xs : Fin n → V) :
    letI := coloredGraphStructure G col
    (colBF c t).Realize v xs ↔ t.realize (Sum.elim v xs) ∈ col c := by
  rfl

@[simp]
theorem realize_eqBF {V : Type*} (G : PRGraph V) (col : Fin k → Set V)
    {n : ℕ} (t₁ t₂ : (coloredGraphLanguage k).Term (α ⊕ Fin n))
    (v : α → V) (xs : Fin n → V) :
    letI := coloredGraphStructure G col
    (eqBF t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs) := by
  simp [eqBF, FirstOrder.Language.BoundedFormula.Realize]

theorem realize_exN {L : FirstOrder.Language} {V : Type*} [L.Structure V]
    {n m : ℕ} (φ : L.BoundedFormula α (n + m)) (v : α → V) (xs : Fin n → V) :
    (exN m φ).Realize v xs ↔ ∃ ys : Fin m → V, φ.Realize v (Fin.append xs ys) := by
  induction m with
  | zero =>
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      rwa [fin_append_zero]
    · rintro ⟨ys, h⟩
      rwa [fin_append_zero] at h
  | succ m ih =>
    change (exN m φ.ex).Realize v xs ↔ _
    simp only [ih, FirstOrder.Language.BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys, y, h⟩
      refine ⟨Fin.snoc ys y, ?_⟩
      rwa [← fin_snoc_append]
    · rintro ⟨zs, h⟩
      refine ⟨Fin.init zs, zs (Fin.last m), ?_⟩
      rw [fin_snoc_append, Fin.snoc_init_self]
      exact h

theorem realize_allN {L : FirstOrder.Language} {V : Type*} [L.Structure V]
    {n m : ℕ} (φ : L.BoundedFormula α (n + m)) (v : α → V) (xs : Fin n → V) :
    (allN m φ).Realize v xs ↔ ∀ ys : Fin m → V, φ.Realize v (Fin.append xs ys) := by
  induction m with
  | zero =>
    constructor
    · intro h ys
      rwa [fin_append_zero]
    · intro h
      have h0 := h Fin.elim0
      rwa [fin_append_zero] at h0
  | succ m ih =>
    change (allN m φ.all).Realize v xs ↔ _
    simp only [ih, FirstOrder.Language.BoundedFormula.realize_all]
    constructor
    · intro h zs
      have h' := h (Fin.init zs) (zs (Fin.last m))
      rw [fin_snoc_append, Fin.snoc_init_self] at h'
      exact h'
    · intro h ys y
      rw [fin_snoc_append]
      exact h (Fin.snoc ys y)

theorem realize_finAnd {L : FirstOrder.Language} {V : Type*} [L.Structure V]
    {n m : ℕ} (φ : Fin m → L.BoundedFormula α n) (v : α → V) (xs : Fin n → V) :
    (finAnd φ).Realize v xs ↔ ∀ i : Fin m, (φ i).Realize v xs := by
  simp [finAnd, FirstOrder.Language.BoundedFormula.realize_foldr_inf, List.mem_ofFn]

theorem realize_finOr {L : FirstOrder.Language} {V : Type*} [L.Structure V]
    {n m : ℕ} (φ : Fin m → L.BoundedFormula α n) (v : α → V) (xs : Fin n → V) :
    (finOr φ).Realize v xs ↔ ∃ i : Fin m, (φ i).Realize v xs := by
  simp [finOr, FirstOrder.Language.BoundedFormula.realize_foldr_sup, List.mem_ofFn]

theorem isEP_adjBF {n : ℕ} (t₁ t₂ : (coloredGraphLanguage k).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (adjBF t₁ t₂) :=
  .rel _ _

theorem isEP_colBF {n : ℕ} (c : Fin k) (t : (coloredGraphLanguage k).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (colBF c t) :=
  .rel _ _

theorem isEP_eqBF {n : ℕ} (t₁ t₂ : (coloredGraphLanguage k).Term (α ⊕ Fin n)) :
    IsEPBoundedFormula (eqBF t₁ t₂) :=
  .equal _ _

theorem isEP_exN {L : FirstOrder.Language} {n m : ℕ} {φ : L.BoundedFormula α (n + m)}
    (h : IsEPBoundedFormula φ) : IsEPBoundedFormula (exN m φ) := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih h.ex

private lemma isEP_foldr_inf {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (l : List (L.BoundedFormula α n)) (h : ∀ ψ ∈ l, IsEPBoundedFormula ψ) :
    IsEPBoundedFormula (l.foldr (· ⊓ ·) ⊤) := by
  induction l with
  | nil => exact .top
  | cons a t ih =>
    exact .inf (h a (by simp)) (ih fun ψ hψ => h ψ (by simp [hψ]))

private lemma isEP_foldr_sup {L : FirstOrder.Language} {α : Type*} {n : ℕ}
    (l : List (L.BoundedFormula α n)) (h : ∀ ψ ∈ l, IsEPBoundedFormula ψ) :
    IsEPBoundedFormula (l.foldr (· ⊔ ·) ⊥) := by
  induction l with
  | nil => exact .bot
  | cons a t ih =>
    exact .sup (h a (by simp)) (ih fun ψ hψ => h ψ (by simp [hψ]))

theorem isEP_finAnd {L : FirstOrder.Language} {n m : ℕ} {φ : Fin m → L.BoundedFormula α n}
    (h : ∀ i, IsEPBoundedFormula (φ i)) : IsEPBoundedFormula (finAnd φ) := by
  refine isEP_foldr_inf _ ?_
  intro ψ hψ
  rw [List.mem_ofFn] at hψ
  rcases hψ with ⟨i, rfl⟩
  exact h i

theorem isEP_finOr {L : FirstOrder.Language} {n m : ℕ} {φ : Fin m → L.BoundedFormula α n}
    (h : ∀ i, IsEPBoundedFormula (φ i)) : IsEPBoundedFormula (finOr φ) := by
  refine isEP_foldr_sup _ ?_
  intro ψ hψ
  rw [List.mem_ofFn] at hψ
  rcases hψ with ⟨i, rfl⟩
  exact h i

end TermAndFormulaCombinators

section GraphTransport

/-- Transport a partially reflexive graph along an equivalence of vertex types. -/
def PRGraph.comapEquiv {V W : Type*} (G : PRGraph V) (e : W ≃ V) : PRGraph W where
  Adj u v := G.Adj (e u) (e v)
  symm _ _ h := G.symm h

theorem PRGraph.comapEquiv_isReflexive {V W : Type*} {G : PRGraph V} (h : G.IsReflexive)
    (e : W ≃ V) : (G.comapEquiv e).IsReflexive :=
  fun v => h (e v)

private lemma term_realize_comapEquiv {V W : Type*} {k : ℕ} {β : Type*}
    (G : PRGraph V) (col : Fin k → Set V) (e : W ≃ V)
    (t : (coloredGraphLanguage k).Term β) (v : β → W) :
    e (@FirstOrder.Language.Term.realize (coloredGraphLanguage k) W
        (coloredGraphStructure (G.comapEquiv e) (fun c => e ⁻¹' col c)) β v t) =
      @FirstOrder.Language.Term.realize (coloredGraphLanguage k) V
        (coloredGraphStructure G col) β (e ∘ v) t := by
  cases t with
  | var x => rfl
  | func f _ => exact Empty.elim f

private lemma boundedFormula_realize_comapEquiv {V W : Type*} {k : ℕ} {α : Type*}
    (G : PRGraph V) (col : Fin k → Set V) (e : W ≃ V)
    {n : ℕ} (φ : (coloredGraphLanguage k).BoundedFormula α n)
    (v : α → W) (xs : Fin n → W) :
    @FirstOrder.Language.BoundedFormula.Realize (coloredGraphLanguage k) W
        (coloredGraphStructure (G.comapEquiv e) (fun c => e ⁻¹' col c)) α n φ v xs ↔
      @FirstOrder.Language.BoundedFormula.Realize (coloredGraphLanguage k) V
        (coloredGraphStructure G col) α n φ (e ∘ v) (e ∘ xs) := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    dsimp only [FirstOrder.Language.BoundedFormula.Realize]
    have h₁ := term_realize_comapEquiv G col e t₁ (Sum.elim v xs)
    have h₂ := term_realize_comapEquiv G col e t₂ (Sum.elim v xs)
    have hcomp : e ∘ Sum.elim v xs = Sum.elim (e ∘ v) (e ∘ xs) := by
      funext x; cases x <;> rfl
    rw [hcomp] at h₁ h₂
    rw [← h₁, ← h₂]
    exact e.injective.eq_iff.symm
  | rel R ts =>
    dsimp only [FirstOrder.Language.BoundedFormula.Realize]
    have hcomp : e ∘ Sum.elim v xs = Sum.elim (e ∘ v) (e ∘ xs) := by
      funext x; cases x <;> rfl
    have ht : ∀ i, e (@FirstOrder.Language.Term.realize (coloredGraphLanguage k) W
        (coloredGraphStructure (G.comapEquiv e) (fun c => e ⁻¹' col c)) _ (Sum.elim v xs) (ts i)) =
      @FirstOrder.Language.Term.realize (coloredGraphLanguage k) V
        (coloredGraphStructure G col) _ (Sum.elim (e ∘ v) (e ∘ xs)) (ts i) := by
      intro i
      simpa [hcomp] using term_realize_comapEquiv G col e (ts i) (Sum.elim v xs)
    cases R with
    | adj =>
      change G.Adj (e _) (e _) ↔ G.Adj _ _
      rw [ht 0, ht 1]
    | color c =>
      change e _ ∈ col c ↔ _ ∈ col c
      rw [ht 0]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [FirstOrder.Language.BoundedFormula.Realize]
    rw [ih₁ xs, ih₂ xs]
  | all φ ih =>
    dsimp only [FirstOrder.Language.BoundedFormula.Realize]
    constructor
    · intro h y
      have h' := (ih (Fin.snoc xs (e.symm y))).mp (h (e.symm y))
      have hsnoc : e ∘ Fin.snoc xs (e.symm y) = Fin.snoc (e ∘ xs) y := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rwa [hsnoc] at h'
    · intro h y
      refine (ih (Fin.snoc xs y)).mpr ?_
      have hsnoc : e ∘ Fin.snoc xs y = Fin.snoc (e ∘ xs) (e y) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hsnoc]
      exact h (e y)

/-- Transport `RealizeIn` along an equivalence `e : W ≃ V` of vertex types. -/
theorem realizeIn_comapEquiv {V W : Type*} {k : ℕ} {α : Type*}
    (G : PRGraph V) (col : Fin k → Set V) (e : W ≃ V)
    (φ : (coloredGraphLanguage k).Formula α) (v : α → W) :
    RealizeIn (G.comapEquiv e) (fun c => e ⁻¹' col c) φ v ↔ RealizeIn G col φ (e ∘ v) := by
  have h := boundedFormula_realize_comapEquiv G col e φ v default
  have hdef : e ∘ (default : Fin 0 → W) = default := Subsingleton.elim _ _
  rw [hdef] at h
  exact h

private lemma exists_mapWalk {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (f : V₁ → V₂) (hf : ∀ u v, G₁.Adj u v → G₂.Adj (f u) (f v))
    {u v : V₁} (w : G₁.Walk u v) :
    ∃ w' : G₂.Walk (f u) (f v), w'.length = w.length ∧ w'.support = w.support.map f := by
  induction w with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons h _ ih =>
    rcases ih with ⟨w', hlen, hsupp⟩
    exact ⟨.cons (hf _ _ h) w', congrArg Nat.succ hlen, congrArg (List.cons (f _)) hsupp⟩

private def transportShallowMinorModel {V₁ V₂ U : Type*} {r : ℕ}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph U}
    (e : V₁ ≃ V₂) (he : ∀ u v, G₁.Adj u v → G₂.Adj (e u) (e v))
    (M : ShallowMinorModel r H G₁) : ShallowMinorModel r H G₂ where
  branch u := e '' M.branch u
  center u := e (M.center u)
  center_mem u := ⟨M.center u, M.center_mem u, rfl⟩
  disjoint u v huv :=
    (M.disjoint u v huv).image (e.injective.injOn (s := Set.univ))
      (Set.subset_univ _) (Set.subset_univ _)
  radius_le u x hx := by
    rcases hx with ⟨x₀, hx₀, rfl⟩
    rcases M.radius_le u x₀ hx₀ with ⟨w, hlen, hsupp⟩
    rcases exists_mapWalk e he w with ⟨w', hlen', hsupp'⟩
    refine ⟨w', hlen'.le.trans hlen, ?_⟩
    intro y hy
    rw [hsupp', List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    exact ⟨z, hsupp z hz, rfl⟩
  adj u v huv := by
    rcases M.adj u v huv with ⟨x, hx, y, hy, hadj⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, he x y hadj⟩

/-- Transport `HasShallowMinor` along an equivalence `e : W ≃ V` of vertex types. -/
theorem hasShallowMinor_comapEquiv_iff {V W U : Type*} {r : ℕ}
    (G : PRGraph V) (e : W ≃ V) (H : SimpleGraph U) :
    HasShallowMinor (G.comapEquiv e).toSimpleGraph r H ↔ HasShallowMinor G.toSimpleGraph r H := by
  constructor
  · rintro ⟨M⟩
    refine ⟨transportShallowMinorModel e ?_ M⟩
    intro u v ⟨hne, hadj⟩
    exact ⟨fun h => hne (e.injective h), hadj⟩
  · rintro ⟨M⟩
    refine ⟨transportShallowMinorModel e.symm ?_ M⟩
    intro u v ⟨hne, hadj⟩
    refine ⟨fun h => hne (e.symm.injective h), ?_⟩
    show G.Adj (e (e.symm u)) (e (e.symm v))
    simpa using hadj

end GraphTransport

end MS2601Conj16
