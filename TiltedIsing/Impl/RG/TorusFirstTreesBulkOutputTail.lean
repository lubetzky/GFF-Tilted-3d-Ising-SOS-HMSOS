-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkFixedOutputTail
import Mathlib.Tactic

/-! # Rooted tails in the actual quotient output norm -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge

/-- Large-output tails inherit the full-footprint reserve. The Taylor
factor and actual source multipliers are included before the output sum. -/
theorem torusFirstTrees_bulkOutputTail_le
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (c a s η ρ Q : ℝ)
    (ha : 0 ≤ a) (hs : 0 ≤ s/2-a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (source : RGTorusEdgeOrbit T → ℂ) (hsource : ∀ e, ‖source e‖ ≤ ρ)
    (tail : Finset (Fin (2*d)) → Prop) :
    let Γ := rgPeriodLattice T.basis
    let ell := torusFirstTreesQuotientTreeLength Γ Prod.fst
    let base (p : TorusFirstTreesInput T F) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT cut.cutoff.weights y p
    (∀ U, out.symm root ∈ U → tail U → Q ≤ ell (U.image out)) →
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      ∑ U : Finset (Fin (2*d)), if out.symm root ∈ U ∧ tail U then
        ENNReal.ofReal (‖torusFirstTreesTorusKernelTerm A β ξ hT cut y c source out U i‖ *
          Real.exp (a * ell (U.image out))) else 0) ≤
      ENNReal.ofReal (Real.exp (-(s/2-a)*Q)) *
        torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root := by
  intro Γ ell base htail
  unfold torusFirstTreesFullFootprintRootedMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  simp only [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro U _
  by_cases h : out.symm root ∈ U ∧ tail U
  · let support := (Finset.univ.biUnion fun j => torusFirstTreesInputSupport (i.2 j)) ∪ U.image out
    let size : ℝ := ∑ j, ((torusFirstTreesInputSupport (i.2 j)).card : ℝ)
    have hsub : (U.image out).Nonempty :=
      ⟨root, out.apply_symm_apply root ▸ Finset.mem_image_of_mem _ h.1⟩
    have hlen := torusFirstTrees_quotientTreeLength_subset_le_twice Γ Prod.fst
      (U.image out) support hsub Finset.subset_union_right
    have hbig := htail U h.1 h.2
    have hx : a*ell (U.image out) ≤ -(s/2-a)*Q + η*size + s*ell support := by
      have hsize : 0 ≤ size := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hs₀ : 0 ≤ s/2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hlen hs₀,
        mul_le_mul_of_nonneg_left hbig hs, mul_nonneg hη hsize]
    rw [if_pos h, if_pos h.1, ← Finset.mul_sum]
    unfold torusFirstTreesTorusKernelTerm
    rw [norm_div,Complex.norm_natCast,div_mul_eq_mul_div,
      ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos (i.1+1)),ENNReal.ofReal_natCast,
      div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ bot_le
    change ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base source U‖ *
        Real.exp (a*ell (U.image out))) ≤
      (ENNReal.ofReal (Real.exp (-(s/2-a)*Q)) * ENNReal.ofReal (Real.exp (η*size))) *
        ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
          (fun _ => (ρ : ℂ)) U‖ * Real.exp (s*ell support))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_add, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
    exact mul_le_mul
      (torusFirstTrees_actualSiteTupleCoefficient_norm_le_saturated cut y c ρ hρ
        out i.2 base source hsource U)
      (Real.exp_le_exp.mpr (by linarith only [hx])) (Real.exp_nonneg _) (norm_nonneg _)
  · rw [if_neg h]
    exact bot_le

/-- A finite uniform bound on the tuple mass gives the same bound after
summing the connected input tuples in the effective kernel. -/
theorem torusFirstTrees_outputSum_norm_le {I J : Type*} [Fintype J]
    (k : I → J → ℂ) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (S : Finset J)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (h : (∑' i, ∑ j ∈ S, ENNReal.ofReal (‖k i j‖ * w j)) ≤ B) :
      (∑ j ∈ S, ENNReal.ofReal (‖∑' i, k i j‖ * w j)) ≤ B := by
  have he : (∑ j ∈ S, ∑' i, ENNReal.ofReal (‖k i j‖ * w j)) ≤ B := by
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    exact h
  refine le_trans (Finset.sum_le_sum ?_) he
  intro j hj
  by_cases hwj : w j = 0
  · simp [hwj]
  have hx : (∑' i, ENNReal.ofReal (‖k i j‖ * w j)) ≠ ⊤ :=
    ne_top_of_le_ne_top hB ((Finset.single_le_sum (fun _ _ => bot_le) hj).trans he)
  have hh : (∑' i, ENNReal.ofReal ‖k i j‖) ≠ ⊤ := by
    intro hn
    apply hx
    simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
    rw [ENNReal.tsum_mul_right,hn,ENNReal.top_mul (by
      intro hz
      exact hwj ((ENNReal.ofReal_eq_zero.mp hz).antisymm (hw j)))]
  have hsum : Summable fun i => ‖k i j‖ := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hh
  calc
    _ ≤ ENNReal.ofReal ((∑' i, ‖k i j‖) * w j) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsum) (hw j))
    _ = _ := by
      rw [ENNReal.ofReal_mul (tsum_nonneg fun _ => norm_nonneg _),
        ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
      simp_rw [ENNReal.ofReal_mul (norm_nonneg _)]
      rw [ENNReal.tsum_mul_right]

end TiltedIsing.Impl.RG
