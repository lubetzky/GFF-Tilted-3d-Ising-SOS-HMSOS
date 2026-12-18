-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantMatching
import Mathlib.Tactic

/-! # Determinant comparison for the selected matched family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The compact-weight deleted-determinant comparison uses the actual matched
member at every index. The common outer scale and jet bound yield uniform
quadrature constants. The two smallness checks are on the bulk matching
error and the physical parameter of that same member (Theorem 5.29 [`thm:matched-bulk-flow`]; Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem lastMode_stoppedDeletedDeterminant_comparison_of_selectedChartBounds
    {I : Type*} (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (w : I → K) (β δ : I → ℝ) (Dk : I → FourierTorus → ℂ)
    (F : I → DressedDispersionSourceExactZeroFamily)
    (z : ∀ i, DressedSourceParameter (F i).s₀.1 (F i).bStar)
    (matched : ∀ i, LastModeMatchedDispersion (β i) (w i).val.toLiquidHoneycombWeights (Dk i) (δ i))
    (hmatch : ∀ i, (matched i).physical = (F i).physicalSetup (z i))
    (s J H : ℝ) (hs : 0 < s) (hJ : 0 < J) (hH : 0 < H)
    (hscale : ∀ i, s ≤ (F i).s₀.1)
    (hjet : ∀ i (u : DressedSourceParameter (F i).s₀.1 (F i).bStar) k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion ((F i).physicalSetup u)) k‖ ≤ J) :
    ∃ b > 0, ∃ C > 0, ∃ N₀ : ℕ,
      ∀ i, ‖(matched i).bulk.pPlus - (matched i).bulk.freeFermiPoint‖ ≤ b →
        physicalChartParameterNorm (matched i).physical.y ≤ b →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection ((matched i).infrared.shell.p ω)) (S.mode ω)) →
        let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (Dk i) (S.mode 0) (S.mode 1)
        let W := (T.scale : ℝ) ^ 2 * Real.exp (rgTorusVolume T * dispersionPressure (Dk i))
        C⁻¹ * W ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ C * W := by
  obtain ⟨ε, hε, C, hC, N₀, hdet⟩ :=
    lastMode_stoppedDeletedDeterminant_comparison_of_scaleFloor_and_perturbation
      K hK w F s J H hs hJ hH hscale hjet
  let A := 2 * (1 + 2 * Real.pi)
  have hA : 0 < A := by dsimp [A]; positivity
  let b := min (s / J / 2) (ε / A)
  refine ⟨b, lt_min (by positivity) (div_pos hε hA), C, hC, N₀, ?_⟩
  intro i herr hparam T y S hshape hN hnear
  have hbound := (matched i).fourierCenterDisplacement_le
  have hsmall : ‖(matched i).bulk.pPlus - (matched i).bulk.freeFermiPoint‖ ≤ s / J / 2 :=
    herr.trans (min_le_left _ _)
  have hp := hbound.1.trans hsmall
  have hm := hbound.2.trans hsmall
  rw [hmatch i] at hp hm
  have hchart : A * physicalChartParameterNorm ((F i).physicalSetup (z i)).y ≤ ε := by
    rw [← hmatch i]
    exact (mul_le_mul_of_nonneg_left (hparam.trans (min_le_right _ _)) hA.le).trans_eq
      (mul_div_cancel₀ ε hA.ne')
  have hpert (k : ℝ × ℝ) : ‖physicalDressedDispersion ((F i).physicalSetup (z i)) k -
      kasteleynSymbol (w i).val.toLiquidHoneycombWeights k‖ ≤ ε := by
    have hbare : ((F i).physicalSetup (z i)).mu = kasteleynSymbol (w i).val.toLiquidHoneycombWeights := by
      rw [← hmatch i]
      exact (matched i).bare_eq
    have h := (rgPhysicalDressedDispersion_sub_bare_le_chartParameter (F i) (z i) k).trans hchart
    simpa only [hbare] using h
  exact hdet i (z i) hp hm hpert (matched i) (hmatch i) S hshape hN hnear

end TiltedIsing.Impl.Transfer
