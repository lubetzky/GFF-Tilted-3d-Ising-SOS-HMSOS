-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylReplacementPatch

/-! # The third stage over a fixed lower history on the cylinder of `P`

For a lower history `h` over `φ` all of whose component footprints have orbits in `W`, the removed
faces lie in `W` and the vertical gas over `h.finalSurface` with footprints (read on `φ`) in `W` is at
most `exp(ε_t (|W| + E_1 + E_2))` (the proof of Proposition 3.25 [`prop:interface-positive-budget`], over `Γ_M` by
the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {hinj : CylNoVerticalPeriod P}
  {hfin : CylFiniteIndex P} {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}

/-- Removed-face orbits lie in `W` when all lower component footprints do. -/
theorem cylHistory_removedOrbits_subset (h : CylTwoStepHistory P φ hφ)
    (hperφ : CylPeriodic P φ) (hperS : CylPeriodic P h.finalSurface)
    (W : Set (QuotientOrientedFace (cylQuotient P hinj hfin)))
    (hW : ∀ C : (cylHistoryOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (cylQuotient P hinj hfin) '' cylHistoryFootprint h C ⊆ W) :
    cylQuotientFaces hinj hfin φ \ cylQuotientFaces hinj hfin h.finalSurface ⊆ W := by
  rintro q ⟨⟨r, hr, rfl⟩, hnot⟩
  have hrnot : r ∉ orientedReferenceFaces h.finalSurface := by
    intro hs
    exact hnot ⟨r, hs, rfl⟩
  obtain ⟨d, hd⟩ := cylHistory_removed_face_mem_assigned h r ⟨hr, hrnot⟩
  apply hW ((cylHistoryOverlapGraph h).connectedComponentMk d)
  refine ⟨r, Set.mem_iUnion₂.mpr ⟨d, ?_, hd⟩, rfl⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl

/-- The excess of a lower history is the energy drop to its final surface. -/
theorem CylTwoStepHistory.excess_eq (h : CylTwoStepHistory P φ hφ) :
    h.excess = (cylEnergy P h.finalSurface : ℝ) - cylEnergy P φ := by
  unfold CylTwoStepHistory.excess
  ring

/-- Third stage over one lower history: the allowed vertical families over `h.finalSurface` have
total weight at most `exp(ε_t (|W| + E_{12}))`. -/
theorem cylThirdStage_lowerHistoryBound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (hinj : CylNoVerticalPeriod P)
        (hfin : CylFiniteIndex P) (φ : Cube → Bool) (hφ : IsMonotoneSurface φ)
        (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ)
        (h : CylTwoStepHistory P φ hφ)
        (W : Finset (QuotientOrientedFace (cylQuotient P hinj hfin))),
        (W : Set _) ⊆ cylQuotientFaces hinj hfin φ →
        (∀ C : (cylHistoryOverlapGraph h).ConnectedComponent,
          quotientOrientedFace (cylQuotient P hinj hfin) '' cylHistoryFootprint h C ⊆ (W : Set _)) →
        (∑' F : {F : Finset (CylAxisDefect P 2 h.finalSurface) //
            CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ (W : Set _) F},
            ∏ d ∈ F.1, cylVerticalWeight t h.finalSurface d) ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) *
            ((W.card : ℝ) + h.excess))) := by
  obtain ⟨C, t₀, hC, hbound⟩ := cylThirdStage_patchBound
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht Λ _ P hinj hfin φ hφ hperφ hendsφ h W hWφ hW
  have hperS := h.finalPeriodic.1
  have hendsS := h.finalPeriodic.2
  have hrem := cylHistory_removedOrbits_subset (hinj := hinj) (hfin := hfin) h hperφ hperS
    (W : Set _) hW
  refine (cylVerticalFamilySum_le_physicalFirstBudgetSum hperS hendsS h.finalSos t φ
    (W : Set _)).trans ?_
  have := hbound t ht P hinj hfin h.finalSurface φ hperS hendsS h.finalSos hperφ hendsφ W hWφ hrem
  rwa [CylTwoStepHistory.excess_eq]

end
end TiltedIsing.Impl.Interface
end

/-!
## Third stage over one lower history (the proof of Proposition 3.25 [`prop:interface-positive-budget`]; the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`])

```lean
theorem cylThirdStage_lowerHistoryBound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (hinj : CylNoVerticalPeriod P)
        (hfin : CylFiniteIndex P) (φ : Cube → Bool) (hφ : IsMonotoneSurface φ) …
        (h : CylTwoStepHistory P φ hφ) (W : Finset (QuotientOrientedFace (cylQuotient P hinj hfin))),
        (W : Set _) ⊆ cylQuotientFaces hinj hfin φ →
        (∀ C, quotientOrientedFace _ '' cylHistoryFootprint h C ⊆ (W : Set _)) →
        (∑' F : {F : Finset (CylAxisDefect P 2 h.finalSurface) // CylVerticalFamilyAllowed φ W F},
            ∏ d ∈ F.1, cylVerticalWeight t h.finalSurface d) ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * ((W.card : ℝ) + h.excess)))
```

* `P` is the period map (`g_M` for a sector), `φ` the matching surface, `h` a lower history over `φ`
  on the cylinder of `P`, all of whose component footprints (carried to `φ`) have orbits in `W ⊆ φ`.
* Conclusion: the allowed third-stage gas over `h.finalSurface`, footprints read on `φ`, is at most
  `exp(ε_t (|W| + E_1 + E_2))`, `ε_t = C e^{-t/64}`, constants before `P, φ, h, W`
  (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]: "the same rate `ε_t = Ce^{-ct}` works on all active quotients, even with loops or parallel edges").
-/

