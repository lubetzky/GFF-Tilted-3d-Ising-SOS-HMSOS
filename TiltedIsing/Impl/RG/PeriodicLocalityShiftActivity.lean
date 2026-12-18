-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityFiberShiftEnergy

/-! # Actual activity under the intrinsic diagonal ambiguity

See the proof of Lemma 4.10 [`lem:periodic-locality`]: sum the weight-preserving equivalence of the actual
quotient configurations with a prescribed disagreement support.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

theorem quotientDiagonalShiftSupport_injective (Q : FiniteTransverseQuotient) (k : ℤ) :
    Function.Injective (quotientDiagonalShiftSupport Q k) := by
  intro D E hDE
  ext v
  have he := Set.ext_iff.mp hDE (v - QuotientAddGroup.mk (k, k))
  simpa [quotientDiagonalShiftSupport] using he

/-- The common diagonal shift is an equivalence of the actual fixed-support fibers. -/
def quotientFixedSupportDiagonalShiftEquiv (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) :
    {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D} ≃
      {s : QuotientOneStepFiber Q (quotientDiagonalShiftHeight Q k h) //
        quotientFiberDefectSupport Q (quotientDiagonalShiftHeight Q k h) s =
          quotientDiagonalShiftSupport Q k D} :=
  (quotientFiberDiagonalShiftEquiv Q k h).subtypeEquiv (by
    intro σ
    change quotientFiberDefectSupport Q h σ = D ↔
      quotientFiberDefectSupport Q (quotientDiagonalShiftHeight Q k h)
        (quotientFiberDiagonalShift Q k h σ) = quotientDiagonalShiftSupport Q k D
    rw [quotientFiberDiagonalShift_support]
    exact ⟨congrArg _, fun he => quotientDiagonalShiftSupport_injective Q k he⟩)

/-- Actual quotient defect activity is invariant under the common diagonal
translation, including supports winding around the torus; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem quotientDefectActivity_diagonalShift (β : ℝ) (Q : FiniteTransverseQuotient) (k : ℤ)
    (h : QuotientPeriodicHeight Q) (D : Set (TransverseQuotientSites Q)) :
    quotientDefectActivity β Q h D =
      quotientDefectActivity β Q (quotientDiagonalShiftHeight Q k h)
        (quotientDiagonalShiftSupport Q k D) := by
  let e := quotientFixedSupportDiagonalShiftEquiv Q k h D
  unfold quotientDefectActivity
  calc
    (∑' σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D},
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q h σ.val)) =
      ∑' σ : {s : QuotientOneStepFiber Q h // quotientFiberDefectSupport Q h s = D},
        ENNReal.ofReal (quotientFiberBoltzmannWeight β Q
          (quotientDiagonalShiftHeight Q k h) (e σ).val) := by
          apply tsum_congr
          intro σ
          unfold quotientFiberBoltzmannWeight
          change ENNReal.ofReal (Real.exp (-β * (quotientFiberExcess Q h σ.val : ℝ))) =
            ENNReal.ofReal (Real.exp (-β * (quotientFiberExcess Q
              (quotientDiagonalShiftHeight Q k h) (quotientFiberDiagonalShift Q k h σ.val) : ℝ)))
          rw [quotientFiberDiagonalShift_excess]
    _ = _ := e.tsum_eq (fun σ => ENNReal.ofReal (quotientFiberBoltzmannWeight β Q
      (quotientDiagonalShiftHeight Q k h) σ.val))

end
end TiltedIsing.Impl.RG
