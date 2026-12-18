-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYCountedRecurrence
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarNativeExterior
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartInitialFieldBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeMarked

/-! # Exterior sign and charge support of the native receiving fields -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The actual native source coefficients have the exterior sign and
balanced charge. The empty allocation reads the ordinary incoming field. -/
theorem Packet8NativeTrajectoryAt.signedLatticeReadout_exteriorField_of_analytic
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (hA : ∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) :
    SourceRGRawExteriorField (fun n α x => T.signedLatticeReadout j n α x e) := by
  cases m with
  | zero =>
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    have hRead (n α x) : T.signedLatticeReadout j n α x e = V.value n α x := by
      unfold Packet8NativeTrajectoryAt.signedLatticeReadout coefficientRgSourceTupleReadout
      rw [coefficientRgSourceTaylorReadout_zero_order]
      exact congrFun (congrFun (congrFun (T.runningSourceInput_zero j _) n) α) x
    refine ⟨fun n α x π => ?_, fun n α x h => ?_⟩
    · simp only [hRead, V.antisymmetric]
    · change T.signedLatticeReadout j n α x e = 0
      rw [hRead]
      exact V.support n α (fun hn => h ((jetKernelOneStep_balanced_iff_charge α).mp hn.2.2)) x
  | succ m =>
    refine ⟨fun n α x π => ?_, fun n α x h => ?_⟩
    · simp only [T.signedLatticeReadout_eq_fieldDifference _ _ _ _ (Nat.succ_pos m)]
      unfold coefficientRgSourceTupleReadout
      have hRow : ∀ {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E),
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
            j A n (α ∘ π) (x ∘ π) =
          (π.sign : ℂ) * sourceRGSourceFieldDifference T.native T.shells T.prescription
            T.compensated T.sourceField j A n α x := fun A => T.sourceFieldDifference_comp j A α x π
      simp_rw [hRow]
      have hδ {E : Finset CoefficientRgEdge} :
          AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
            sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
              T.sourceField j A n α x) 0 := by
        convert (hA E n α x).sub (analyticAt_const (v :=
          (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value n α x)) using 1
        funext A
        simp [Packet8NativeTrajectoryAt.runningSourceInput, sourceRGRawAdd]
      exact Packet8NativeTrajectoryAt.taylorReadout_const_mul (π.sign : ℂ) hδ _
    · change T.signedLatticeReadout j n α x e = 0
      rw [T.signedLatticeReadout_eq_fieldDifference _ _ _ _ (Nat.succ_pos m)]
      have hRow : ∀ {E : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource E),
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField j A n α x = 0 := fun A =>
        T.sourceFieldDifference_eq_zero_of_unbalanced j A α x
          (fun hb => h ((jetKernelOneStep_balanced_iff_charge α).mp hb))
      simp [coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout,
        hRow, iteratedFDeriv_fun_zero]

end TiltedIsing.Impl.RG
