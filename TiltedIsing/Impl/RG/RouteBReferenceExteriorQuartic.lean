-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.Reference.PositionQuarticSignReadout
import all TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Read one signed native quartic contact on the full exterior -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private def quarticColourMatrix (α β : Fin 4 → Bool × Bool) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => if β j = α i then 1 else 0

private theorem quarticColourMatrix_det (α β : Fin 4 → Bool × Bool) :
    (quarticColourMatrix α β).det =
      ∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) * (if β = α ∘ π then 1 else 0) := by
  classical
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl (fun π _ => ?_)
  simp only [quarticColourMatrix, Fintype.prod_boole, ← funext_iff]
  rfl

private theorem quarticColourMatrix_mul (α β : Fin 4 → Bool × Bool) :
    quarticColourMatrix α nativePositionLocalQuarticColors *
      quarticColourMatrix nativePositionLocalQuarticColors β = quarticColourMatrix α β := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  simp only [quarticColourMatrix]
  let k := nativePositionLocalQuarticEquiv.symm (β j)
  have hk : nativePositionLocalQuarticColors k = β j :=
    nativePositionLocalQuarticEquiv.apply_symm_apply (β j)
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro l _ hl
    have hne : β j ≠ nativePositionLocalQuarticColors l := by
      intro he
      exact hl (nativePositionLocalQuarticEquiv.injective (he.symm.trans hk.symm))
    simp [hne]
  · simp

/-- The local polynomial of one native quartic row gives the canonical
quartic amplitude with the full exterior sign, for any test colours.
The outgoing normalization is the one used in the native Taylor series. -/
theorem packet9RouteB_exterior_quarticContact
    (D : AdaptedInfraredCutoffData) (ζ : ℂ) {d : Fin 4 → List (Fin 2)}
    (tr : NativePositionTrim 4 0 d) (U : VM 4 0) (β : ReceiverLegs 4)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane) :
    ζ⁻¹ ^ 2 * receiverAlt α μ
        (fun γ p => if γ = β then receiverLocal D d U p else 0) =
      (∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
        (if nativePositionLocalQuarticColors = α ∘ π then 1 else 0)) *
      nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP
        (Prod.fst ∘ β) ζ U (.inr nativePositionLocalQuarticColors) := by
  classical
  rw [receiverAlt_singleWord, nativePositionContactAmplitude_canonical_quartic]
  simp only [receiverLocal, planeTrimLocal, Nat.reduceEqDiff, false_and, ite_false, true_and]
  by_cases h : ordinaryJetOrder d = 0
  · simp only [h, ite_true]
    change ζ⁻¹ ^ 2 * (∑ π : Equiv.Perm (Fin 4), (π.sign : ℂ) *
        ((if (Prod.fst ∘ β) = α ∘ π then 1 else 0) * U Set.univ)) = _
    simp only [← mul_assoc, ← Finset.sum_mul, ← quarticColourMatrix_det]
    have hSign : nativePositionQuarticContactSign (Prod.fst ∘ β)
        nativePositionLocalQuarticColors =
          (quarticColourMatrix nativePositionLocalQuarticColors (Prod.fst ∘ β)).det := by
      rw [nativePositionQuarticContactSign_canonical, quarticColourMatrix_det]
      refine Finset.sum_congr rfl (fun π _ => ?_)
      split <;> simp_all
    rw [hSign, ← quarticColourMatrix_mul α (Prod.fst ∘ β), Matrix.det_mul]
    rw [show nativePositionTrimFirstContact nativePositionTrimGeometryP (.inl 0) U = U Set.univ from rfl]
    ring
  · simp [h]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
