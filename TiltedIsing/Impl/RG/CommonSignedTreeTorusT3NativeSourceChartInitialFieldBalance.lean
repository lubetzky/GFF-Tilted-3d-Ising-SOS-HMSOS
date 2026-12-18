-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceFieldSymmetry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior

public section

namespace TiltedIsing.Impl.RG

open Grassmann Packet3 Transfer Weak51
open scoped Classical

private theorem rawColorContraction_zero_of_unbalanced
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (U : Fin r → SourceRGRawKernel)
    (hU : ∀ i n a x, ¬ InfraredBalancedLabels (fun j => (a j).1) → U i n a x = 0)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (ha : ¬ InfraredBalancedLabels (fun j => (a j).1)) :
    sourceRGRawColorContraction g r d U n a x = 0 := by
  unfold sourceRGRawColorContraction sourceRGRawSector
  split
  · rename_i hn
    subst n
    apply jetKernelOneStepAlternating_charge_support _ jetKernelOneStepColorCharge
    · intro b y hb
      let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
      have h := jetKernelOneStepContraction_charge_support d.family
        (fun i => (d.length i).symm ▸ d.even i) g.value jetKernelOneStepColorCharge
          g.color (sourceRGRawMaskedInput d.family d.mask U)
          (fun i α z hnz => by
            by_contra hc
            have hzero := hU i _ α z (fun hBal => hc ((jetKernelOneStep_balanced_iff_charge α).mp hBal))
            exact hnz (by simp [sourceRGRawMaskedInput, hzero]))
          b y hb
      unfold jetKernelOneStepNormalizedContraction
      rw [h, mul_zero]
    · exact fun h => ha ((jetKernelOneStep_balanced_iff_charge a).mpr h)
  · rfl

namespace Packet8NativeTrajectoryAt

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

local instance initialFieldBalanceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem correctedSource_eq_zero_of_unbalanced (T : Packet8NativeTrajectoryAt hb hx w d)
    (e : SourceWord) {n : ℕ} (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (ha : ¬ InfraredBalancedLabels (fun i => (a i).1)) :
    T.correctedSource e n a z = 0 := by
  let U : SourceWord → Raw
    | [] => T.outerInput.value
    | e :: es => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (e, es)
  have hU (word : SourceWord) (l : ℕ) (α : Fin l → JetLeg) (q : Fin l → ℤ × ℤ)
      (hα : ¬ InfraredBalancedLabels (fun i => (α i).1)) : U word l α q = 0 := by
    cases word with
    | nil => exact T.outerInput.support l α (fun h => hα h.2.2) q
    | cons f fs =>
      change firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs) l α q = 0
      have h0 : (fun X : CoefficientRgFiniteSource
          (coefficientRgSourceTupleSupport (f :: fs).get) =>
            coefficientRgFirstStepSourceField T.bulk T.outer.shell.p X l α q) = fun _ => 0 := by
        funext X
        exact (coefficientRgFirstStepSourceField_exteriorField_of_balancedSupports T.bulk
          T.outer.shell.p X (fun S hS m => movingFirstStepBulkKernel_unbalanced T.split
            (T.packetOne.K T.weight) T.packetOne.packingSize (T.packetOne.packing T.weight)
            T.sites T.parameter S hS m)).2 l α q
          (fun h => hα ((jetKernelOneStep_balanced_iff_charge α).mpr h))
      unfold firstStepOrderedSourceEndpoint coefficientRgSourceTupleReadout coefficientRgSourceTaylorReadout
      dsimp only
      rw [h0, iteratedFDeriv_fun_zero]
      simp
  change orderedField (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)) U e n a z = 0
  have hC (r : ℕ) (D : JetKernelOneStepColorDatum r) (f : Fin r → SourceWord) :
      sourceRGRawColorContraction (sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer))
        r D (fun i => U (f i)) n a z = 0 :=
    rawColorContraction_zero_of_unbalanced _ D _ (fun i => hU (f i)) a z ha
  simp only [orderedField, allocate, hU e n a z ha, hC, mul_zero, Finset.sum_const_zero, tsum_zero, add_zero]

/-- On every supplied physical trajectory the corrected positive-source
field at shell zero has zero rows in unbalanced external sectors. -/
theorem initialSourceField_eq_zero_of_unbalanced (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) {n : ℕ}
    (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (ha : ¬ InfraredBalancedLabels (fun i => (a i).1)) : T.sourceField X n a z = 0 := by
  simp only [sourceField, coefficientRgSourceTaylorSum, T.correctedSource_eq_zero_of_unbalanced _ a z ha,
    zero_mul, Finset.sum_const_zero, tsum_zero]

/-- The exact charge support of the corrected seed persists along the
running physical planar recursion. -/
theorem sourceFieldDifference_eq_zero_of_unbalanced (T : Packet8NativeTrajectoryAt hb hx w d)
    {E : Finset CoefficientRgEdge} (j : ℕ) (X : CoefficientRgFiniteSource E) {n : ℕ}
    (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ)
    (ha : ¬ InfraredBalancedLabels (fun i => (a i).1)) :
    sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
      T.sourceField j X n a z = 0 := by
  have hSeed (Y : CoefficientRgFiniteSource E) : SourceRGRawExteriorField (T.sourceField Y) :=
    ⟨fun _ b q π => T.sourceFieldDifference_comp 0 Y b q π,
      fun _ b q hb => T.initialSourceField_eq_zero_of_unbalanced Y b q
        (fun h => hb ((jetKernelOneStep_balanced_iff_charge b).mp h))⟩
  exact (sourceRGSourceFieldDifference_exteriorField_of_initial
    T.native T.shells T.prescription T.compensated T.sourceField hSeed j X).2 n a z
    (fun h => ha ((jetKernelOneStep_balanced_iff_charge a).mpr h))

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
