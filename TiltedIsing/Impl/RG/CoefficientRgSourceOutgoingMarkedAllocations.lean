-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingTaylorRow
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedTaylor
import Mathlib.Tactic

/-! # The signed Taylor sum on all nonempty sets of marked outgoing slots -/

public section

namespace TiltedIsing.Impl.RG

/-- The derivative of the sum over nonempty marked sets is a single
sum over the allocations of the labelled marks. Each allocation
is in the fiber of its image, including when several marks are
at the same physical edge. -/
theorem sourceRGOutgoingRow_markedTaylorSum_eq_allocations_of_analytic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    {E : Finset CoefficientRgEdge} {m : ℕ} (hm : 0 < m) (e : Fin m → E)
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) :
    ∃ count : (Fin m → Fin (r + 1)) → Fin (r + 1) → ℕ,
      ∃ labels : ∀ (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)),
        Fin (count owner i) ≃ {l : Fin m // owner l = i},
      ∀ z : Fin (q + q + n) → JetLeg × (ℤ × ℤ),
        let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value (fun k => z (Fin.castAdd n k))
        let B := jetKernelOneStepDatumNormalization a * renormalizedVertexBBFChannel a C h.1.val h.2.val
        let row (M : Finset (Fin (r + 1))) (t : CoefficientRgFiniteSource E) :=
          B * jetKernelOneStepInputProduct a (sourceRGRawMaskedInput a mask (fun i =>
            if i ∈ M then sourceRGSourceFieldDifference D g H V
              (coefficientRgFirstStepSourceField w D.shell.p) j t
            else (sourceRGSourceFreeInput D g H V j).value)) z
        (∑ M ∈ Finset.univ.filter Finset.Nonempty,
          coefficientRgSourceTaylorReadout (row M) e) =
          (m.factorial : ℂ)⁻¹ * B * ∑ owner, ∏ i, ((count owner i).factorial : ℂ) *
            sourceRGMixedRunningChild D g H V w j (mask i)
              (fun l => (z ((a.words i).get l)).1) (fun l => (z ((a.words i).get l)).2)
              (fun l => (e (labels owner i l).val).val) := by
  classical
  let marks (owner : Fin m → Fin (r + 1)) := Finset.univ.image owner
  have hMarks (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :
      i ∈ marks owner ↔ ∃ k, owner k = i := by simp [marks]
  choose count labels hD using fun (owner : Fin m → Fin (r + 1)) (i : Fin (r + 1)) =>
    sourceRGRunningAllocatedDerivative_eq_factorial_mul_of_analytic D g H V w j hAnalytic (marks owner)
      owner (hMarks owner) e i
  refine ⟨count, labels, ?_⟩
  intro z C B row
  let child (M : Finset (Fin (r + 1))) (i : Fin (r + 1)) (t : CoefficientRgFiniteSource E) :=
    sourceRGRawMaskedInput a mask (fun k => if k ∈ M then
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p) j t
      else (sourceRGSourceFreeInput D g H V j).value) i
      (fun l => (z ((a.words i).get l)).1) (fun l => (z ((a.words i).get l)).2)
  let dirs (l : Fin m) : CoefficientRgFiniteSource E := Pi.single (e l) (1 : ℂ)
  let term (owner : Fin m → Fin (r + 1)) :=
    ∏ i, sourceDirectionalDerivative (sourceAllocatedDirections owner dirs i) (child (marks owner) i) 0
  have hChild (M : Finset (Fin (r + 1))) (i : Fin (r + 1)) : AnalyticAt ℂ (child M i) 0 := by
    dsimp only [child, sourceRGRawMaskedInput]
    split_ifs
    · exact hAnalytic _ _ _
    · exact analyticAt_const
    · exact analyticAt_const
  have hZero := sourceRGSourceFieldDifference_zero D g H V
    (coefficientRgFirstStepSourceField w D.shell.p) (coefficientRgFirstStepSourceField_zero w _ E) j
  have hRow (M : Finset (Fin (r + 1))) :
      coefficientRgSourceTaylorReadout (row M) e =
        (m.factorial : ℂ)⁻¹ * B * ∑ owner ∈ Finset.univ.filter (fun o => marks o = M), term owner := by
    have hMarked (i : Fin (r + 1)) (hi : i ∈ M) : child M i 0 = 0 := by
      simp [child, sourceRGRawMaskedInput, hi, hZero]
    have hConst (i : Fin (r + 1)) (hi : i ∉ M) : ∃ c, child M i = fun _ => c :=
      ⟨child M i 0, funext fun t => by simp [child, sourceRGRawMaskedInput, hi]⟩
    have he : row M = fun t => B • ∏ i, child M i t := rfl
    unfold coefficientRgSourceTaylorReadout
    rw [he, iteratedFDeriv_const_smul_apply'
      (Finset.univ.analyticAt_fun_prod (fun i _ => hChild M i)).contDiffAt]
    simp only [smul_apply, smul_eq_mul, ← mul_assoc]
    change _ * _ * iteratedFDeriv ℂ m (fun t => ∏ i, child M i t) 0 dirs = _
    rw [iteratedFDeriv_prod_eq_sourceAllocations _ (hChild M)]
    rw [sourceAllocation_product_sum_eq_filtered M (child M) hMarked hConst]
    apply congrArg (fun t : ℂ => (m.factorial : ℂ)⁻¹ * B * t)
    apply Finset.sum_congr
    · ext o
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.ext_iff]
      exact forall_congr' fun i => by rw [hMarks]; exact iff_comm
    · intro owner ho
      have h := (Finset.mem_filter.mp ho).2
      change (∏ i, sourceDirectionalDerivative (sourceAllocatedDirections owner dirs i) (child M i) 0) =
        term owner
      rw [← h]
  simp_rw [hRow]
  rw [← Finset.mul_sum]
  apply congrArg (fun t : ℂ => (m.factorial : ℂ)⁻¹ * B * t)
  have hmap (owner : Fin m → Fin (r + 1)) (_ : owner ∈ Finset.univ) :
      marks owner ∈ Finset.univ.filter Finset.Nonempty := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, owner ⟨0, hm⟩, ?_⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [Finset.sum_fiberwise_of_maps_to hmap term]
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ marks owner <;>
    simpa only [term, child, sourceRGRawMaskedInput, dirs, hi, ite_true, ite_false] using hD owner i
      (fun l => (z ((a.words i).get l)).1) (fun l => (z ((a.words i).get l)).2) (mask i)

end TiltedIsing.Impl.RG

end
