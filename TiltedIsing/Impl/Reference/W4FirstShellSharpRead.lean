-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellConservedHalf
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Tactic

/-! # The sharp consumer of the first-shell read

Every complex measure has finite total variation, so the finite-variation input of the signed-sum
reformulation of the depth-one read is automatic.  With it, the depth-one masked read of the
physical seed follows from flavour neutrality and exact momentum support of `bulk` at shell one,
flavour neutrality of the rows of the first plane successor, and the conserved half
`FirstShellConservedSums`; the closed-disc plane invariant is not needed. -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3

/-- The total variation of a complex measure is finite (Rudin, *Real and Complex Analysis*, 3rd
ed., Thm. 6.4): it is dominated by the sum of the total variations of the real and imaginary
parts, each of which is finite by the Jordan decomposition. -/
theorem complexMeasure_isFiniteMeasure_variation {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) : IsFiniteMeasure μ.variation := by
  let re : SignedMeasure X := VectorMeasure.mapRangeL Complex.reCLM μ
  let im : SignedMeasure X := VectorMeasure.mapRangeL Complex.imCLM μ
  apply isFiniteMeasure_of_le (μ := re.totalVariation + im.totalVariation)
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro E _
  rw [Measure.add_apply]
  have h : ‖μ E‖ₑ ≤ ‖re E‖ₑ + ‖im E‖ₑ := by
    change ‖μ E‖ₑ ≤ ‖(μ E).re‖ₑ + ‖(μ E).im‖ₑ
    rw [← ofReal_norm, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (Complex.norm_le_abs_re_add_abs_im _)
  exact h.trans (add_le_add (re.enorm_le_totalVariation E) (im.enorm_le_totalVariation E))

section Physical

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- Finite variation of every row of the first plane successor of the physical seed (F1). -/
theorem selectedOrdinaryUVFirstSuccessor_finiteVariation
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (l) :
    IsFiniteMeasure (selectedOrdinaryUVFirstSuccessor P i g 0 l).variation :=
  complexMeasure_isFiniteMeasure_variation _

/-- The depth-one masked read of the physical seed follows from flavour neutrality and exact
momentum support of `bulk` at shell one, flavour neutrality of the rows of the first plane
successor, and the conserved half of the signed sums.  This is the sharp consumer: no closed-disc
plane invariant and no finite-variation hypothesis. -/
theorem ordinaryUVDepthOneRead_of_conservedSums
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    (hFlav : (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1).ReferenceFlavorNeutral)
    (hSupp : (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1).ExactMomentumSupport
      (jetEnlargedSamplingRadius (packet7C3SelectedChart P i) 1))
    (hNeut : ∀ l, PlaneFlavourNeutral (packet7C3SelectedChart P i)
      ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels 1).2.colors 0 l) ∨
      selectedOrdinaryUVFirstSuccessor P i g 0 l = 0)
    (hCons : FirstShellConservedSums nativePositionOrdinaryTrackSeedLabels
      (packet7C3SelectedChart P i) (selectedOrdinaryUVFirstSuccessor P i g)
      (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1)) :
    ordinaryUVDepthOneRead P i g :=
  (ordinaryUVDepthOneRead_iff_physicalSignedSums P i g
    (selectedOrdinaryUVFirstSuccessor_finiteVariation P i g)).mpr
    (firstShellSignedSums_of_conservedSums _ _ _ _ _ hFlav hSupp hNeut
      (firstShellRetainedMomentaBound_jet _) hCons)

end Physical

end TiltedIsing.Impl.Reference.Packet7R1
