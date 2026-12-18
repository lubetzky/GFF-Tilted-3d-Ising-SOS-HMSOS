-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllocations
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawAlternation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridOddDegree
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Exterior permutation on the literal native source slot -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Packet3 Transfer Lozenge

private theorem sourceRawGaussianStep_comp_of_carry {p : Fin 2 → ℝ × ℝ} {n : ℕ}
    (g : JetKernelOneStepPairingData p) (S : SourceRGRawKernel)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n))
    (h : S n (a ∘ π) (x ∘ π) = (π.sign : ℂ) * S n a x) :
    sourceRGRawGaussianStep g S n (a ∘ π) (x ∘ π) =
      (π.sign : ℂ) * sourceRGRawGaussianStep g S n a x := by
  simp only [sourceRGRawGaussianStep, h, sourceRGRawColorContraction_comp,
    mul_left_comm (_ : ℂ) (π.sign : ℂ), tsum_mul_left, mul_add]

private theorem correctedOrderedField_comp_of_carry {p : Fin 2 → ℝ × ℝ} {n : ℕ}
    (g : JetKernelOneStepPairingData p) (S : SourceWord → Raw) (e : SourceWord)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n))
    (h : S e n (a ∘ π) (x ∘ π) = (π.sign : ℂ) * S e n a x) :
    orderedField g S e n (a ∘ π) (x ∘ π) =
      (π.sign : ℂ) * orderedField g S e n a x := by
  simp only [orderedField, allocate, h, sourceRGRawColorContraction_comp,
    mul_left_comm (_ : ℂ) (π.sign : ℂ), ← Finset.mul_sum, tsum_mul_left, mul_add]

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

local instance packet8ExteriorFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem correctedSource_cons_comp (T : Packet8NativeTrajectoryAt hb hx w d)
    (e : CoefficientRgEdge) (es : SourceWord) {n : ℕ} (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (π : Equiv.Perm (Fin n)) :
    T.correctedSource (e :: es) n (α ∘ π) (z ∘ π) =
      (π.sign : ℂ) * T.correctedSource (e :: es) n α z := by
  unfold correctedSource physicalT2CorrectedSource physicalNativeUVBulkSource
  apply correctedOrderedField_comp_of_carry
  change firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es) n (α ∘ π) (z ∘ π) =
    (π.sign : ℂ) * firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es) n α z
  let E := coefficientRgSourceTupleSupport (e :: es).get
  let G (U : CoefficientRgFiniteSource E) := coefficientRgFirstStepSourceField T.bulk T.outer.shell.p U n α z
  let u : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom π.sign
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft u
  have hfun : (fun U : CoefficientRgFiniteSource E =>
      coefficientRgFirstStepSourceField T.bulk T.outer.shell.p U n (α ∘ π) (z ∘ π)) = L ∘ G := by
    funext U
    exact (coefficientRgFirstStepSourceField_exteriorField_of_balancedSupports T.bulk T.outer.shell.p U
      (fun S hS m => movingFirstStepBulkKernel_unbalanced T.split (T.packetOne.K T.weight)
        T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter S hS m)).1 n α z π
  unfold firstStepOrderedSourceEndpoint coefficientRgSourceTupleReadout coefficientRgSourceTaylorReadout
  dsimp only
  rw [hfun, L.iteratedFDeriv_comp_left]
  change _ * ((π.sign : ℂ) * _) = (π.sign : ℂ) * (_ * _)
  exact mul_left_comm _ _ _

private theorem sourceField_comp (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {n : ℕ} (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    T.sourceField X n (α ∘ π) (z ∘ π) = (π.sign : ℂ) * T.sourceField X n α z := by
  unfold sourceField
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  unfold coefficientRgSourceTaylorSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [List.ofFn_succ, T.correctedSource_cons_comp, mul_assoc]

/-- The actual running planar source has the exterior sign at every
shell, including its corrected ultraviolet seed. -/
theorem sourceFieldDifference_comp (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (j : ℕ) (X : CoefficientRgFiniteSource E)
    {n : ℕ} (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
    δ j X n (α ∘ π) (z ∘ π) = (π.sign : ℂ) * δ j X n α z := by
  intro δ
  induction j with
  | zero => exact T.sourceField_comp X α z π
  | succ j ih =>
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let G := sourceRGPairing T.native T.shells j
    have hv := sourceRawGaussianStep_comp_of_carry G V.value α z π (V.antisymmetric n α z π)
    have hw := sourceRawGaussianStep_comp_of_carry G (sourceRGRawAdd V.value (δ j X)) α z π
      (by simp only [sourceRGRawAdd, V.antisymmetric n α z π, ih, mul_add])
    change (T.prescription.normalization j)⁻¹ ^ (n / 2) *
      (sourceRGRawGaussianStep G (sourceRGRawAdd V.value (δ j X)) n (α ∘ π) (z ∘ π) -
        sourceRGRawGaussianStep G V.value n (α ∘ π) (z ∘ π)) = _
    rw [hw, hv, ← mul_sub, mul_left_comm]
    rfl

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
