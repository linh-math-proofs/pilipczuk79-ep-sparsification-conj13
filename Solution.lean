module

public import Defs
public import CNFPoset
public import HostGraph
public import NowhereDense

@[expose] public section

/-!
# Solution: Resolution of the Existential Positive Sparsification Conjecture

Top-level assembly of `MS2601Conj16.answer` (`true`) and `MS2601Conj16.main_target` following
the elementary single-threshold proof of the Existential Positive Sparsification Conjecture:
- `Ramsey`: finite hypergraph Ramsey, Lemma 2.1 (Multi-Dimensional Bipartite Ramsey), Lemma 2.2
  (Quantitative Finite Gravier Dichotomy).
- `CNFPoset`: Section 3 constants, Lemmas 3.1–3.4, Corollaries 3.3 & 3.5.
- `NoCoding`: Lemma 4.1 (Elementary Finite No-Coding).
- `HostGraph`: Definition 4.2 (4-sort host graph), Theorem 4.3 Step 1, Section 5.1 (`(1) ⇒ (4)`
  height-colored Hasse `∃⁺`-sparsifier).
- `FOBuilder`, `Subdivision`, `HostFO`, `NowhereDense`: Theorem 4.3 Steps 2–6 (Direct
  nowhere-denseness of the 4-sort host class).
-/

namespace MS2601Conj16

/-- Truth value of Mählmann & Siebertz's Existential Positive Sparsification Conjecture
(`arXiv:2601.15890v1`, Conjecture 1.6 / `\label{conjecture:positive-general}`): `true`. -/
def answer : Bool := true

/-- **Main Target (Corollary 1.2 / Theorem 1.1 `(1) ⇒ (4)`):**
Every semi-ladder-free, monadically dependent class of finite reflexive undirected graphs is an
`∃⁺`-transduction of a nowhere dense class of finite reflexive undirected graphs. -/
theorem main_target :
    if answer then
      ∀ C : GraphClass, IsReflexiveClass C → SemiLadderFree C → MonadicallyDependent C →
        ∃ D : GraphClass, IsReflexiveClass D ∧ NowhereDense D ∧ EPTransduces D C
    else
      ¬ ∀ C : GraphClass, IsReflexiveClass C → SemiLadderFree C → MonadicallyDependent C →
        ∃ D : GraphClass, IsReflexiveClass D ∧ NowhereDense D ∧ EPTransduces D C := by
  simp only [answer, ↓reduceIte]
  intro C hRefl hSL hMD
  rcases hSL with ⟨⟨tH, htH⟩, ⟨tM, htM⟩⟩
  let P : Params := ⟨max (max tH tM) 1, 1, le_max_right _ _, le_refl 1⟩
  have hCfree : ∀ n G, C n G → P.IsForbiddenFree G := by
    intro n G hG
    refine ⟨?_, ?_, not_hasIrreflClique_one_of_isReflexive (hRefl n G hG)⟩
    · intro h
      exact htH n G hG (h.mono ((le_max_left tH tM).trans (le_max_left _ 1)))
    · intro h
      exact htM n G hG (h.mono ((le_max_right tH tM).trans (le_max_left _ 1)))
  obtain ⟨k, hk1, hk2, hND⟩ := exists_nowhereDense_hostClassRefl P C hCfree hMD
  exact ⟨hostClassRefl P k C,
    hostClassRefl_isReflexive P k C,
    hND,
    hostClassRefl_epTransduces P hk1 hk2 C hCfree⟩

end MS2601Conj16
