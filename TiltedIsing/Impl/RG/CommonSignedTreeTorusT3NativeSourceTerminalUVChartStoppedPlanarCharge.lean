-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedPlanar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Lozenge Packet3 Transfer Weak51
open scoped Classical

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

local instance packet8StoppedChargeFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem orderedEndpoint_exteriorField (T : Packet8NativeTrajectoryAt hb hx w d) (e : PosWord) :
    SourceRGRawExteriorField (firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p e) := by
  let E := coefficientRgSourceTupleSupport (e.1 :: e.2).get
  have hBase (U : CoefficientRgFiniteSource E) :
      SourceRGRawExteriorField (coefficientRgFirstStepSourceField T.bulk T.outer.shell.p U) :=
    coefficientRgFirstStepSourceField_exteriorField_of_balancedSupports T.bulk T.outer.shell.p U
      (fun S hS m => movingFirstStepBulkKernel_unbalanced T.split (T.packetOne.K T.weight)
        T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter S hS m)
  constructor
  · intro n a z π
    let G (U : CoefficientRgFiniteSource E) :=
      coefficientRgFirstStepSourceField T.bulk T.outer.shell.p U n a z
    let u : ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom π.sign
    let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft u
    have hfun : (fun U : CoefficientRgFiniteSource E =>
        coefficientRgFirstStepSourceField T.bulk T.outer.shell.p U n (a ∘ π) (z ∘ π)) = L ∘ G :=
      funext fun U => (hBase U).1 n a z π
    unfold firstStepOrderedSourceEndpoint coefficientRgSourceTupleReadout coefficientRgSourceTaylorReadout
    dsimp only
    rw [hfun, L.iteratedFDeriv_comp_left]
    change _ * ((π.sign : ℂ) * _) = (π.sign : ℂ) * (_ * _)
    exact mul_left_comm _ _ _
  · intro n a z ha
    have hfun : (fun U : CoefficientRgFiniteSource E =>
        coefficientRgFirstStepSourceField T.bulk T.outer.shell.p U n a z) = fun _ => 0 :=
      funext fun U => (hBase U).2 n a z ha
    unfold firstStepOrderedSourceEndpoint coefficientRgSourceTupleReadout coefficientRgSourceTaylorReadout
    dsimp only
    rw [hfun, iteratedFDeriv_fun_zero]
    simp

private theorem correctedSource_eq_zero_of_nonzeroCharge (T : Packet8NativeTrajectoryAt hb hx w d)
    (word : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → Pt)
    (ha : (∑ i, jetKernelOneStepColorCharge (a i)) ≠ 0) :
    T.correctedSource word n a z = 0 := by
  let input : SourceWord → Raw
    | [] => T.outerInput.value
    | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es)
  have hInput : ∀ e, SourceRGRawExteriorField (input e) := by
    intro e
    cases e with
    | nil =>
      exact ⟨T.outerInput.antisymmetric, fun k b x hb =>
        T.outerInput.support k b
          (fun h => hb ((jetKernelOneStep_balanced_iff_charge b).mp h.2.2)) x⟩
    | cons e es => exact orderedEndpoint_exteriorField T (e, es)
  let g := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
  change orderedField g input word n a z = 0
  have hSelf (u : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction g 1 u.datum (fun _ => input word) n a z = 0 :=
    (sourceRGRawColorContraction_exteriorField_of_slots g u.datum _ (fun _ => hInput word)).2 n a z ha
  have hBranch (r : ℕ) (u : JetKernelOneStepColorDatum (r+2)) :
      allocate word input (fun K => sourceRGRawColorContraction g (r+2) u K n a z) = 0 := by
    have hrow (f : Fin word.length → Fin (r+2)) :
        sourceRGRawColorContraction g (r+2) u (fun i => input (subword word f i)) n a z = 0 :=
      (sourceRGRawColorContraction_exteriorField_of_slots g u _
        (fun i => hInput (subword word f i))).2 n a z ha
    simp only [allocate, hrow, mul_zero, Finset.sum_const_zero]
  simp only [orderedField, (hInput word).2 n a z ha, hSelf, hBranch, mul_zero, tsum_zero, add_zero]

/-- The corrected native source field has no coefficients of nonzero charge,
including when a contracted child carries the empty source word. -/
theorem sourceField_eq_zero_of_unbalanced (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {n : ℕ} (a : Fin n → JetLeg) (z : Fin n → Pt)
    (ha : ¬ InfraredBalancedLabels (fun i => (a i).1)) :
    T.sourceField X n a z = 0 := by
  have hCharge : (∑ i, jetKernelOneStepColorCharge (a i)) ≠ 0 :=
    fun h => ha ((jetKernelOneStep_balanced_iff_charge a).mpr h)
  unfold sourceField
  have hOrder (m : ℕ) : coefficientRgSourceTaylorSum (m + 1)
      (fun e => T.correctedSource (List.ofFn fun i => (e i).val) n a z) X = 0 := by
    unfold coefficientRgSourceTaylorSum
    exact Finset.sum_eq_zero fun e _ => by
      beta_reduce
      rw [T.correctedSource_eq_zero_of_nonzeroCharge _ n a z hCharge, zero_mul]
  simp only [hOrder, tsum_zero]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
