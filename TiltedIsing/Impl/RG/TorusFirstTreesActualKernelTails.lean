-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkReservedMass
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! # Absolute uniform tails for actual torus coefficients -/

public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

private theorem sourceFactor_norm_le_saturated {T : RGTorusShape}
    {F : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A e‖ ≤ ρ) (p : TorusFirstTreesInput T F) :
    ‖torusFirstTreesInputSourceFactor A p‖ ≤
      ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) p‖ := by
  cases p with
  | inl P =>
    simp only [torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro e _
    simp only [Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hA e))
  | inr e =>
    simp only [torusFirstTreesInputSourceFactor]
    have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (A e.val) 1
    refine (by simpa using h : ‖Complex.exp (A e.val) - 1‖ ≤ Real.exp ‖A e.val‖ - 1).trans ?_
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hρ))]
    exact sub_le_sub_right (Real.exp_le_exp.mpr (hA e.val)) _

/-- On the closed source polydisc every connected tuple coefficient is
bounded by its absolute Taylor mass at the saturated real radius. -/
theorem torusFirstTrees_actualSiteTupleCoefficient_norm_le_saturated
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c ρ : ℝ) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ) (U : Finset (Fin (2*d))) :
    ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base A U‖ ≤
      ‖torusFirstTreesActualSiteTupleCoefficient cut y c out p base (fun _ => (ρ : ℂ)) U‖ := by
  simp only [torusFirstTrees_actualSiteTupleCoefficient_eq, norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
    sourceFactor_norm_le_saturated A ρ hρ hA (p j))

/-- The two exponential reserves make the actual connected coefficients
outside the common finite chart uniformly small. Large order and large
individual patterns are included in the total-size tail. The spatial tail
uses the full footprint, including sites contracted away from the output
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_actualKernelTail_le_of_reservedMass
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c a s η ρ R L : ℝ)
    (ha : 0 ≤ a) (hspatial : 0 ≤ s - 2*a) (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ) :
    let Γ := rgPeriodLattice T.basis
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑ U : Finset (Fin (2*d)),
        let S := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out
        let ell : Finset (QuotientHexVertex Γ) → ℝ := torusFirstTreesQuotientTreeLength Γ Prod.fst
        if out.symm root ∈ U ∧
          (R ≤ ∑ j, ((support (i.2 j)).card : ℝ) ∨ L ≤ ell S) then
          ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U‖ *
            Real.exp (a * ell (U.image out))) else 0) / ((i.1+1).factorial : ℝ≥0∞)) ≤
      (ENNReal.ofReal (Real.exp (-η*R)) + ENNReal.ofReal (Real.exp (-(s-2*a)*L))) *
        torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root := by
  intro Γ support
  let cut₁ := ENNReal.ofReal (Real.exp (-η*R))
  let cut₂ := ENNReal.ofReal (Real.exp (-(s-2*a)*L))
  change _ ≤ (cut₁+cut₂) * _
  unfold torusFirstTreesFullFootprintRootedMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  simp only [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply Finset.sum_le_sum
  intro U _
  let ell : Finset (QuotientHexVertex Γ) → ℝ := torusFirstTreesQuotientTreeLength Γ Prod.fst
  let S := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out
  let size := ∑ j, ((support (i.2 j)).card : ℝ)
  have hscale : (∑ j, η * ((torusFirstTreesInputSupport (i.2 j)).card : ℝ)) = η*size :=
    (Finset.mul_sum _ _ _).symm
  rw [hscale]
  let b := ENNReal.ofReal (Real.exp (η*size))
  let W := ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
      (fun _ => (ρ : ℂ)) U‖ * Real.exp (s*ell S))
  by_cases hroot : out.symm root ∈ U
  · by_cases htail : R ≤ size ∨ L ≤ ell S
    · have hcast : (U.image out).Nonempty :=
        ⟨root, out.apply_symm_apply root ▸ Finset.mem_image_of_mem _ hroot⟩
      have hlen := torusFirstTrees_quotientTreeLength_subset_le_twice Γ Prod.fst
        (U.image out) S hcast Finset.subset_union_right
      have hlen₀ : 0 ≤ ell S := by
        apply Real.sInf_nonneg
        rintro _ ⟨G, _, rfl⟩
        apply Finset.sum_nonneg
        intro e _
        induction e using Sym2.inductionOn
        exact Real.sqrt_nonneg _
      have hsize : 0 ≤ size := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have hterm (t : ℝ) (ht : a * ell (U.image out) ≤ t + η*size + s*ell S) :
          ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U‖ *
            Real.exp (a * ell (U.image out))) ≤ ENNReal.ofReal (Real.exp t) * b * W := by
        dsimp only [b, W]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [← Real.exp_add, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        exact mul_le_mul
          (torusFirstTrees_actualSiteTupleCoefficient_norm_le_saturated cut y c ρ hρ
            out i.2 base A hA U)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (norm_nonneg _)
      change (if out.symm root ∈ U ∧ (R ≤ size ∨ L ≤ ell S) then _ else 0) ≤
        (cut₁+cut₂) * b * (if out.symm root ∈ U then W else 0)
      rw [if_pos ⟨hroot, htail⟩, if_pos hroot]
      rcases htail with ht | ht
      · refine (hterm (-η*R) ?_).trans ?_
        · nlinarith [mul_le_mul_of_nonneg_left hlen ha,
            mul_nonneg hspatial hlen₀, mul_le_mul_of_nonneg_left ht hη]
        · gcongr
          exact le_self_add
      · refine (hterm (-(s-2*a)*L) ?_).trans ?_
        · nlinarith [mul_le_mul_of_nonneg_left hlen ha, mul_nonneg hη hsize,
            mul_le_mul_of_nonneg_left ht hspatial]
        · gcongr
          exact le_add_self
    · change (if out.symm root ∈ U ∧ (R ≤ size ∨ L ≤ ell S) then _ else 0) ≤ _
      simp [htail]
  · simp [hroot]

/-- An initial pattern outside the common-bulk coefficient rule pays
the reserved pattern-size exponent. The bound is taken over all output
degrees at the fixed root, with the actual connected coefficients and
the original tuple factorials (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstTrees_exceptionalInitialMass_le_of_reserve
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c s η ρ threshold : ℝ)
    (hη : 0 ≤ η) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ) :
    let Γ := rgPeriodLattice T.basis
    let support := torusFirstTreesInputSupport (T := T) (F := F)
    (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      if ∃ (j : Fin (i.1 + 1)) (P : RGTorusPattern T),
          i.2 j = Sum.inl P ∧ threshold ≤ rgTorusPatternSize P then
        (∑ U : Finset (Fin (2*d)), if out.symm root ∈ U then
          let S := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out
          ENNReal.ofReal (‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base A U‖ *
            Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst S))
        else 0) / ((i.1+1).factorial : ℝ≥0∞)
      else 0) ≤ ENNReal.ofReal (Real.exp (-η * (2 * threshold))) *
        torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root := by
  intro Γ support
  unfold torusFirstTreesFullFootprintRootedMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  split_ifs with hi
  · obtain ⟨j, P, hP, hsize⟩ := hi
    have hcard : ((support (i.2 j)).card : ℝ) = 2 * (rgTorusPatternSize P : ℝ) := by
      rw [hP]
      exact_mod_cast rgTorusPatternSupport_card P
    have hsum : 2 * threshold ≤ ∑ v, ((support (i.2 v)).card : ℝ) :=
      (by linarith : 2 * threshold ≤ (support (i.2 j)).card).trans
        (Finset.single_le_sum (fun v _ => Nat.cast_nonneg (α := ℝ) (support (i.2 v)).card)
          (Finset.mem_univ j))
    have hmul : 1 ≤ ENNReal.ofReal (Real.exp (-η * 2 * threshold)) *
        ENNReal.ofReal (Real.exp (η * ∑ v, ((torusFirstTreesInputSupport (i.2 v)).card : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hsum hη]))
    simp only [div_eq_mul_inv, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ bot_le
    refine le_trans ?_ (le_mul_of_one_le_left' hmul)
    apply Finset.sum_le_sum
    intro U _
    split_ifs
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (torusFirstTrees_actualSiteTupleCoefficient_norm_le_saturated
          cut y c ρ hρ out i.2 base A hA U) (Real.exp_nonneg _))
    · exact le_rfl
  · exact bot_le

end TiltedIsing.Impl.RG
