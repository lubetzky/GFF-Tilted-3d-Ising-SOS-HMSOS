-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBrouwer
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightTunedContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedHistorySolve
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaPrefix
import Mathlib.Tactic

/-! # Continuous tuning of the sampled history on a moving chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Extend a finite segment of the weighted mass, slope and quartic
increment coordinates by zero. Every readout through the segment uses
the same physical history as the original coordinates. -/
@[expose] def coefficientRgExtendHistoryEntries {j : ℕ}
    (u : Fin (j + 1) → CoefficientRgHistoryEntry) : SourceCriticalCoordinates := by
  let entry (k : ℕ) : CoefficientRgHistoryEntry := if hk : k < j + 1 then u ⟨k, hk⟩ else 0
  have hEntry (k : ℕ) : ‖entry k‖ ≤ ‖u‖ := by
    dsimp only [entry]
    split
    · exact norm_le_pi_norm u _
    · exact norm_zero.le.trans (by simp)
  refine (⟨fun k => (entry k).1, memℓp_infty ⟨‖u‖, ?_⟩⟩,
    ⟨fun k => (entry k).2.1, memℓp_infty ⟨‖u‖, ?_⟩⟩,
    ⟨fun k => (entry k).2.2, memℓp_infty ⟨‖u‖, ?_⟩⟩)
  all_goals rintro _ ⟨k, rfl⟩
  · exact (norm_fst_le _).trans (hEntry k)
  · exact ((norm_fst_le _).trans (norm_snd_le _)).trans (hEntry k)
  · exact ((norm_snd_le _).trans (norm_snd_le _)).trans (hEntry k)

/-- The coordinate extraction on the product-topology ball reduces the
sampled forcing continuity obligation to the finite segment used at the
queried shell. The finite readout need only be continuous on the image
of the actual chart and history ball (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledForcing_continuous_of_finiteReadout
    {Y : Type*} [TopologicalSpace Y] {r : ℝ}
    (D : Y → AdaptedInfraredCutoffData) (U : ∀ y, JetKernel (D y).shell.p) (t : Y → ℝ)
    (j : ℕ) :
    let restrict : Y × CoefficientRgHistoryCoordinateBall r →
        Y × (Fin (j + 1) → CoefficientRgHistoryEntry) :=
      fun p => (p.1, fun i => p.2.val i.val)
    ContinuousOn (fun p : Y × (Fin (j + 1) → CoefficientRgHistoryEntry) =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (sourceSampledCausalCriticalBeta
        (D p.1) (U p.1) (sourceCriticalHistoryOfCoordinates (t p.1)
          (coefficientRgExtendHistoryEntries p.2)) j))) (Set.range restrict) →
    Continuous (fun p : Y × CoefficientRgHistoryCoordinateBall r =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (sourceSampledCausalCriticalBeta
        (D p.1) (U p.1) (sourceCriticalHistoryOfCoordinates (t p.1)
          (coefficientRgHistoryOfCoordinateBall p.2)) j))) := by
  intro restrict hReadout
  have hRestrict : Continuous restrict :=
    continuous_fst.prodMk (continuous_pi fun i =>
      (continuous_apply i.val).comp (continuous_subtype_val.comp continuous_snd))
  refine (hReadout.comp_continuous hRestrict (fun p => Set.mem_range_self p)).congr ?_
  intro p
  let x := coefficientRgExtendHistoryEntries (fun i : Fin (j + 1) => p.2.val i.val)
  let x' := coefficientRgHistoryOfCoordinateBall p.2
  have hEntry (k : ℕ) (hk : k ≤ j) :
      (x.1 k, x.2.1 k, x.2.2 k) = (x'.1 k, x'.2.1 k, x'.2.2 k) := by
    simp [x, x', coefficientRgExtendHistoryEntries, coefficientRgHistoryOfCoordinateBall, hk]
  apply congrArg (fun a => sourceCriticalForcingCoordinate (jetFlowLocalEncode a))
  apply sourceSampledCausalCriticalBeta_congr_prefix
  · intro k hk
    change criticalHistoryQuadratic x k = criticalHistoryQuadratic x' k
    exact congrArg (fun entry : CoefficientRgHistoryEntry =>
      (criticalTailRatio ^ k • entry.1, criticalTailRatio ^ k • entry.2.1)) (hEntry k hk)
  · intro k hk
    change criticalHistoryQuartic (t p.1) x.2.2 k = criticalHistoryQuartic (t p.1) x'.2.2 k
    simp only [criticalHistoryQuartic, criticalHistoryIncrement, add_right_inj]
    exact Finset.sum_congr rfl (fun i hi => congrArg (fun a => criticalTailRatio ^ i * a.2.2)
      (hEntry i ((Finset.mem_range.mp hi).le.trans hk)))

/-- Fixed-shell continuity in the moving parameter and the product topology
on weighted histories suffices for the sampled quadratic tuning map.
The contraction uses the same sampled beta, with its initial quartic
read from the ordinary endpoint (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledTunedChart_of_twoHistory_and_betaContinuity
    {s b κ ρ d ε r M L : ℝ}
    (D : DressedSourceParameter s b → AdaptedInfraredCutoffData)
    (U : ∀ y, JetKernel (D y).shell.p)
    (hρ : 0 ≤ r) (hre : r ≤ ε) (hM : 0 ≤ M) (hL : 0 ≤ L) (hd : 0 < d)
    (hSize : criticalTailConstant * M ≤ r / 2)
    (hLip : criticalTailConstant * L ≤ 1 / 2)
    (hScale : ∀ y, (D y).shell.dStar.val = s)
    (hFinite : ∀ y, (U y).FiniteAt κ ρ s)
    (hReal : ∀ y, (U y).PhysicalReal)
    (hFirstReal : ∀ y, CriticalLocalCoefficientsReal ((U y).localReadout (s / 2)))
    (hFirstContinuous : (Continuous fun y => (U y).symbol 1 (jetQuadraticLabels 0) 0) ∧
      (Continuous fun y => ((U y).localReadout s |>.slope 0 0,
        (U y).localReadout s |>.slope 0 1)))
    (hFirstSmall : ∀ y, s⁻¹ * ‖(U y).symbol 1 (jetQuadraticLabels 0) 0‖ +
      ‖((U y).localReadout s |>.slope 0 0, (U y).localReadout s |>.slope 0 1)‖ ≤ d) :
    let t := fun y => ((U y).localReadout (s / 2)).quartic.re
    let B := fun y => sourceSampledCausalCriticalBeta (D y) (U y)
    (∀ y, |t y| + criticalFlowHistoryDecayConstant * r ≤ ε) →
    (∀ y H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε r →
      (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖jetFlowLocalEncode (B y H j)‖)) ≤
        ENNReal.ofReal M) →
    (∀ y H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
      SourceCriticalHistorySmall H ε r → SourceCriticalHistorySmall H' ε r →
      H.lambda 0 = H'.lambda 0 →
      (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j *
        ‖jetFlowLocalEncode (B y H j) - jetFlowLocalEncode (B y H' j)‖)) ≤
        ENNReal.ofReal L * sourceCriticalHistoryDistance H H') →
    (∀ j, Continuous (fun p : DressedSourceParameter s b × CoefficientRgHistoryCoordinateBall r =>
      sourceCriticalForcingCoordinate (jetFlowLocalEncode (B p.1
        (sourceCriticalHistoryOfCoordinates (t p.1) (coefficientRgHistoryOfCoordinateBall p.2)) j)))) →
    ∃ x, CoefficientRgSampledPhysicalMatchingInputs D U x κ ρ (r / d) d ∧
      ∀ y, ‖x y‖ ≤ r ∧
        ∀ M₀ : ℝ, (∀ j, criticalFlowHistoryWeight j *
          ‖jetFlowLocalEncode (B y (sourceCriticalHistoryOfCoordinates (t y) 0) j)‖ ≤ M₀) →
          ‖x y‖ ≤ 2 * (criticalTailConstant * M₀) := by
  intro t B ht hBeta hDifference hContinuous
  have hSolution (y : DressedSourceParameter s b) :=
    sourceSampledCausalCritical_existsUnique_of_twoHistory (D y) (U y) (hReal y)
      hρ hre hM hL (ht y) hSize hLip (hBeta y) (hDifference y)
  choose x hx using hSolution
  have hTuned (y : DressedSourceParameter s b) := (hx y).2
  have hQuadratic := coefficientRgTunedQuadratic_continuous_of_betaContinuity t B x
    (fun y => (hx y).1) (fun y => (hTuned y).1) (fun y => (hTuned y).2.1)
    (fun y => (hTuned y).2.2.1) hContinuous
  refine ⟨x, ⟨hScale, hFinite, hFirstReal, hFirstContinuous, hFirstSmall, ?_, hQuadratic 0, ?_⟩,
    fun y => ⟨(hx y).1, (hTuned y).2.2.2⟩⟩
  · exact fun y => ⟨(hTuned y).1, (hTuned y).2.1⟩
  · intro y
    rw [div_mul_cancel₀ _ hd.ne']
    have h := criticalHistoryQuadratic_le (x y) 0
    simp only [pow_zero, one_mul] at h
    exact h.trans (hx y).1

end TiltedIsing.Impl.RG
