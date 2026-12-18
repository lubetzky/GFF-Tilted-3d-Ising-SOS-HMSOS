-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickRoutingPhase
public import Mathlib.MeasureTheory.Integral.Pi
import all TiltedIsing.Impl.RG.CoefficientRgReferenceVertexSymbols
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Interchanging graph center sums with loop Fourier integrals -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem reference_tsum_independent_rows {I Y : Type*} [Fintype I]
    (F : I → Y → ℂ) (hF : ∀ i, Summable (fun y => ‖F i y‖)) :
    (∑' x : I → Y, ∏ i, F i (x i)) = ∏ i, ∑' y, F i y := by
  let e := Fintype.equivFin I
  let E : (I → Y) ≃ (Fin (Fintype.card I) → Y) := Equiv.piCongrLeft (fun _ => Y) e
  rw [← E.symm.tsum_eq]
  simp_rw [show ∀ x : Fin (Fintype.card I) → Y, ∀ i : I, E.symm x i = x (e i) from fun _ _ => rfl]
  simp_rw [← e.symm.prod_comp]
  simpa only [Equiv.apply_symm_apply, Function.comp_apply] using
    reference_tsum_fin_prod (fun _ : Fin (Fintype.card I) => Y) (F ∘ e.symm) (fun i => hF _)

private theorem reference_shifted_fourierRow {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (B : X →+ Y →+ ℂ) (g : Y → ℂ) (k : X) (b : Y) :
    (∑' y, g (y + b) * Complex.exp (-B k y)) =
      Complex.exp (B k b) * ∑' y, g y * Complex.exp (-B k y) := by
  rw [← (Equiv.addRight b).symm.tsum_eq (fun y => g (y + b) * Complex.exp (-B k y)),
    ← tsum_mul_left]
  apply tsum_congr
  intro y
  rw [show (Equiv.addRight b).symm y = y - b by simp [Equiv.addRight, sub_eq_add_neg],
    sub_add_cancel, map_sub, neg_sub, sub_eq_add_neg, Complex.exp_add]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- At fixed internal offsets, the full anchored graph center sum
equals an integral with exactly one momentum per non-tree Wick line.
Each tree spectrum is evaluated at its constrained momentum. All
shifts are carried by their Fourier characters, and the external
center character is included before expressing the vertex constraints.
The input transform identities can use a periodized tree spectrum,
which retains aliases when an inherited word has many legs
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem DiracConnectedIncidence.centerSum_eq_loopIntegral_of_fourierRows
    {V X Y : Type*} [Fintype V] [AddCommGroup X] [AddCommGroup Y] [Countable Y]
    [MeasurableSpace X] {q : ℕ} (G : DiracConnectedIncidence V q)
    (μ : Measure X) [SigmaFinite μ] (B : X →+ Y →+ ℂ)
    (hB : ∀ y, Measurable (fun k => Complex.exp (B k y)))
    (hunit : ∀ k y, ‖Complex.exp (B k y)‖ = 1)
    (a : V → X) (b : Fin q → Y) (g : Fin q → Y → ℂ) (F : Fin q → X → ℂ)
    (hg : ∀ v : {v : V // v ≠ G.root}, Summable (fun y => ‖g (G.parentLine v) y‖))
    (hF : ∀ e : {e : Fin q // e ∉ Set.range G.parentLine}, Integrable (F e.val) μ)
    (hloop : ∀ (e : {e : Fin q // e ∉ Set.range G.parentLine}) y,
      g e.val y = ∫ k, Complex.exp (B k y) * F e.val k ∂μ)
    (htree : ∀ (v : {v : V // v ≠ G.root}) k,
      (∑' y, g (G.parentLine v) y * Complex.exp (-B k y)) = F (G.parentLine v) k) :
    (∑' x : {x : V → Y // x G.root = 0},
        Complex.exp (∑ u, B (a u) (x.val u)) *
          ∏ e, g e (x.val (G.source e) - x.val (G.target e) + b e)) =
      ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → X,
        (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
          Complex.exp (B (k e) (b e.val)) * F e.val (k e)) *
        ∏ v : {v : V // v ≠ G.root},
          let e := G.parentLine v
          let p := G.routeMomenta a k e
          Complex.exp (B p (b e)) * F e p ∂(Measure.pi fun _ => μ) := by
  let T := {v : V // v ≠ G.root}
  let L := {e : Fin q // e ∉ Set.range G.parentLine}
  let ν := Measure.pi (fun _ : L => μ)
  let E := G.orientedAnchorEquiv (X := Y)
  let W (d : T → Y) := ∏ v : T, g (G.parentLine v) (d v + b (G.parentLine v))
  let u (d : T → Y) (e : L) :=
    (E d).val (G.source e.val) - (E d).val (G.target e.val) + b e.val
  let P (d : T → Y) := Complex.exp (∑ v, B (a v) ((E d).val v))
  let A (d : T → Y) (k : L → X) := (P d * W d) *
    ∏ e : L, Complex.exp (B (k e) (u d e)) * F e.val (k e)
  have hcenter (d : T → Y) (v : T) :
      (E d).val (G.source (G.parentLine v)) - (E d).val (G.target (G.parentLine v)) = d v :=
    (G.orientedAnchorEquiv_symm_apply (E d) v).symm.trans (congrFun (E.left_inv d) v)
  have hW : Summable (fun d => ‖W d‖) := by
    simp only [W, norm_prod]
    let f (v : T) (y : Y) := ‖g (G.parentLine v) (y + b (G.parentLine v))‖
    have hf (v : T) : Summable (f v) :=
      (hg v).comp_injective (Equiv.addRight (b (G.parentLine v))).injective
    exact (jetKernelOneStep_fintype_product_rows f (fun v => ∑' y, f v y)
      (fun _ _ => norm_nonneg _) hf (fun _ => le_rfl)).1
  have hP (d : T → Y) : ‖P d‖ = 1 := by
    rw [show P d = ∏ v, Complex.exp (B (a v) ((E d).val v)) from Complex.exp_sum _ _]
    simp only [norm_prod, hunit, Finset.prod_const_one]
  have hA (d : T → Y) : Integrable (A d) ν := by
    apply Integrable.const_mul
    apply Integrable.fintype_prod
      (f := fun e : L => fun t : X => Complex.exp (B t (u d e)) * F e.val t)
      (μ := fun _ => μ)
    intro e
    apply (hF e).norm.mono' ((hB (u d e)).aestronglyMeasurable.mul (hF e).aestronglyMeasurable)
    exact ae_of_all _ (fun k => by simp [hunit])
  have hAnorm (d : T → Y) (k : L → X) : ‖A d k‖ = ‖W d‖ * ∏ e : L, ‖F e.val (k e)‖ := by
    simp only [A, norm_mul, norm_prod, hP, hunit, one_mul]
  have hAsum : Summable (fun d => ∫ k, ‖A d k‖ ∂ν) := by
    simp_rw [hAnorm, integral_const_mul]
    exact hW.mul_right _
  have hAint (d : T → Y) : (∫ k, A d k ∂ν) = P d *
      ∏ e : Fin q, g e ((E d).val (G.source e) - (E d).val (G.target e) + b e) := by
    rw [← G.treeLoopEquiv.prod_comp, Fintype.prod_sum_type]
    simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr, hcenter]
    change (∫ k, (P d * W d) * ∏ e : L, Complex.exp (B (k e) (u d e)) * F e.val (k e) ∂ν) =
      P d * (W d * ∏ e : L, g e.val (u d e))
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (fun e : L => fun t : X => Complex.exp (B t (u d e)) * F e.val t)
      (μ := fun _ => μ), mul_assoc]
    simp_rw [← hloop]
  rw [← E.tsum_eq]
  change (∑' d : T → Y, P d * ∏ e, g e ((E d).val (G.source e) -
    (E d).val (G.target e) + b e)) = _
  simp_rw [← hAint]
  rw [integral_tsum_of_summable_integral_norm hA hAsum]
  apply integral_congr_ae
  filter_upwards with k
  let C (v : T) := G.routeMomenta a k (G.parentLine v)
  let M (e : L) := Complex.exp (B (k e) (b e.val)) * F e.val (k e)
  let J (v : T) (y : Y) := g (G.parentLine v) (y + b (G.parentLine v)) *
    Complex.exp (-B (C v) y)
  have hphase (d : T → Y) :
      P d * ∏ e : L, Complex.exp (B (k e) ((E d).val (G.source e.val) - (E d).val (G.target e.val))) =
        ∏ v : T, Complex.exp (-B (C v) (d v)) := by
    simp only [P, ← Complex.exp_sum, ← Complex.exp_add, C]
    congr 1
    simpa only [E, Equiv.symm_apply_apply, Finset.sum_neg_distrib] using G.routedPhase_eq B a k (E d)
  have hterm (d : T → Y) : A d k = (∏ e : L, M e) * ∏ v : T, J v (d v) := by
    have hloopprod :
        (∏ e : L, Complex.exp (B (k e) (u d e)) * F e.val (k e)) =
          (∏ e : L, Complex.exp (B (k e) ((E d).val (G.source e.val) - (E d).val (G.target e.val)))) *
            ∏ e : L, M e := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro e _
      simp only [u, map_add, Complex.exp_add, M, mul_assoc]
    change (P d * W d) * (∏ e : L, Complex.exp (B (k e) (u d e)) * F e.val (k e)) = _
    rw [hloopprod]
    simp only [J, Finset.prod_mul_distrib]
    calc
      _ = (∏ e : L, M e) * W d *
        (P d * ∏ e : L, Complex.exp (B (k e) ((E d).val (G.source e.val) - (E d).val (G.target e.val)))) := by
          unfold W
          ring
      _ = _ := by rw [hphase, mul_assoc]
  have hJ (v : T) : Summable (fun y => ‖J v y‖) := by
    have hneg (y : Y) : ‖Complex.exp (-B (C v) y)‖ = 1 := by
      rw [← map_neg, hunit]
    simp only [J, norm_mul, hneg, mul_one]
    exact (hg v).comp_injective (Equiv.addRight (b (G.parentLine v))).injective
  change (∑' d : T → Y, A d k) = (∏ e : L, M e) * _
  simp_rw [hterm, tsum_mul_left, reference_tsum_independent_rows J hJ]
  simp only [J, reference_shifted_fourierRow, htree, C]
  rfl

end TiltedIsing.Impl.RG
