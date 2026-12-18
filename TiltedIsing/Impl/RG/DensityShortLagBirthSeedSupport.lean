-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagBirthReceivingSeed
public import TiltedIsing.Impl.RG.DensityShortLagBirthNeutral
import all TiltedIsing.Impl.RG.RouteBReferenceReceivingSupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- At a positive birth the actual sampled marginal is finite, flavor
neutral and exactly conserving on the birth plateau. -/
theorem shortLag_birthReceivingSeed_support
    (A : AdaptedInfraredCutoffData) (B : Item5PrimitivePrefix (physicalKernelChart A false))
    (hz : (B.history 0).2 = 0) (i : Fin 2) (e : Fin 3) {k : ℕ} (hk : 0 < k)
    (hOrd : ∀ j n (a : Fin n → JetLeg) x,
      (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → B.sourcePrepared j [] n a x = 0)
    (hPair : ∀ j l m, (B.paired j).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0) {κ ρ : ℝ} :
    let D := physicalNativeShellChart A
    let Q := jetLocalQuadratic D.shell.p i JetMultiIndex.zero 1
    (Q.smul (-1)).FiniteAt κ ρ (infraredScale D.shell k) ∧
      (Q.smul (-1)).ReferenceFlavorNeutral ∧
      (Q.smul (-1)).ExactMomentumSupport (jetEnlargedSamplingRadius D k) := by
  intro D Q
  have hNeutral : Q.ReferenceFlavorNeutral := by
    intro n a x ha
    have hSum := B.withTranslatedDiagonalBirth_hasSum_zeroTransfer hz hk e i n a x
    exact hSum.unique (hasSum_zero.congr_fun fun t =>
      B.shortLag_translatedBirth_prepared_neutral_of_ordinary k e i hOrd hPair k
        [(selectedPatchFourierCoord t,e)] n a x ha)
  have hConserve : Q.ExactMomentumSupport (jetEnlargedSamplingRadius D k) := by
    intro n a q hc hNonzero
    have hn : n = 1 := by
      by_contra hne
      apply hNonzero
      have hZero (m : Fin (n+1) → JetMultiIndex) (x : RGAnchoredPositionTuple n) :
          Q.value (n+1) (fun l => (a l,m l)) x.val = 0 :=
        jetLocalQuadratic_value_of_ne _ _ _ _ (by omega) _ _
      simp [JetKernel.symbol, hZero]
    subst n
    have hπ : jetEnlargedSamplingRadius D k < Real.pi := by
      linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).2, Real.pi_pos]
    apply neutralQuadratic_conserves_of_carrier hπ a q _ hc
    by_contra hCharge
    exact hNonzero (hNeutral.symbol_eq_zero a q hCharge)
  have hFin : Q.FiniteAt κ ρ (infraredScale D.shell k) :=
    (jetLocalQuadratic_normAt_le _ _ _ _ κ ρ _ (div_pos D.shell.dStar.property (by positivity))).trans_lt
      ENNReal.ofReal_lt_top
  have hNeutral' : (Q.smul (-1)).ReferenceFlavorNeutral := by
    intro n a x ha
    change (-1 : ℂ) * Q.value n a x = 0
    rw [hNeutral n a x ha, mul_zero]
  exact ⟨hFin.smul _, hNeutral', hConserve.smul _⟩

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
