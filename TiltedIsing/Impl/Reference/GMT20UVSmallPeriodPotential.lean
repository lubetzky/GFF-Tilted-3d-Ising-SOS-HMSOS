-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthPotentialBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # Periodized Gaussian bounds below the Gaussian width -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped ContDiff ENNReal

private def residueEquiv (k : ℕ) (hk : 0 < k) : Fin k × ℤ ≃ ℤ where
  toFun p := (p.1.val : ℤ) + k * p.2
  invFun n := (⟨(n % (k : ℤ)).toNat, by
    have h := Int.emod_lt_of_pos n (by exact_mod_cast hk : (0 : ℤ) < k)
    omega⟩, n / (k : ℤ))
  left_inv := by
    rintro ⟨i, n⟩
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    have hi : (i.val : ℤ) < k := by exact_mod_cast i.isLt
    have hi₀ : (0 : ℤ) ≤ i.val := by positivity
    apply Prod.ext
    · apply Fin.ext
      change (((i.val : ℤ) + k * n) % k).toNat = i.val
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hi₀ hi]
      simp
    · change ((i.val : ℤ) + k * n) / k = n
      rw [Int.add_mul_ediv_left _ _ hk'.ne', Int.ediv_eq_zero_of_lt hi₀ hi, zero_add]
  right_inv n := by
    have hn := Int.emod_nonneg n (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)
    change ((n % (k : ℤ)).toNat : ℤ) + k * (n / (k : ℤ)) = n
    rw [Int.toNat_of_nonneg hn, Int.emod_add_mul_ediv]

private theorem theta_eq_cover_sum (T : ℝ) (k : ℕ) (hk : 0 < k)
    (hT : 1 ≤ (k : ℝ) * T) :
    referenceUV_theta T =
      fun u => ∑ i : Fin k, referenceUV_theta ((k : ℝ) * T) (u + T * (i.val : ℝ)) := by
  funext u
  let F : Fin k × ℤ → ℝ := fun p =>
    referenceUV_gauss0 ((u + T * (p.1.val : ℝ)) + ((k : ℝ) * T) * (p.2 : ℝ))
  have hs : Summable F := (summable_prod_of_nonneg (fun p => by
    exact (Real.exp_pos _).le)).mpr
    ⟨fun i => referenceUV_thetaSum_summable (fun x => (referenceUV_gaussJet_le x).1)
      hT (u + T * (i.val : ℝ)), Summable.of_finite⟩
  unfold referenceUV_theta referenceUV_thetaSum
  rw [← (residueEquiv k hk).tsum_eq, ← tsum_fintype (L := .unconditional _)
    (fun i : Fin k => ∑' n : ℤ, F (i,n)), ← hs.tsum_prod]
  apply tsum_congr
  rintro ⟨i, n⟩
  simp only [residueEquiv, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, Int.cast_natCast, F]
  congr 1
  ring

private theorem theta_iterated_norm_of_cover (T : ℝ) (k : ℕ) (hk : 0 < k)
    (hT : 1 ≤ (k : ℝ) * T) :
    let B := (k : ℝ) * (10 * ∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ)^2))
    ContDiff ℝ 2 (referenceUV_theta T) ∧
      ∀ (i : ℕ), i ≤ 2 → ∀ u, ‖iteratedFDeriv ℝ i (referenceUV_theta T) u‖ ≤ B := by
  intro B
  let t := referenceUV_theta ((k : ℝ) * T)
  have ht : ContDiff ℝ 2 t := referenceUV_theta_contDiff hT
  have htr (i : Fin k) : ContDiff ℝ 2 (fun u : ℝ => t (u + T * (i.val : ℝ))) :=
    ht.comp (contDiff_id.add contDiff_const)
  have hnorm (i : ℕ) (hi : i ≤ 2) (u : ℝ) :
      ‖iteratedFDeriv ℝ i t u‖ ≤ 10 * ∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ)^2) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have h := referenceUV_theta_jets_le hT u
    dsimp only at h
    let M := 10 * ∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ)^2)
    have hM : 0 ≤ M := by positivity
    have he : Real.exp (-‖(u : AddCircle ((k : ℝ) * T))‖ ^ 2 / 4) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    refine le_trans ?_ (mul_le_of_le_one_right hM he)
    dsimp only [t]
    interval_cases i
    · exact h.1
    · simpa only [iteratedDeriv_one] using h.2.1
    · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h.2.2
  rw [theta_eq_cover_sum T k hk hT]
  refine ⟨ContDiff.sum (fun i _ => htr i), fun i hi u => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun j _ =>
    ((htr j).of_le (by exact_mod_cast hi)).contDiffAt)]
  calc
    _ ≤ ∑ j : Fin k, ‖iteratedFDeriv ℝ i (fun u => t (u + T * (j.val : ℝ))) u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin k, (10 * ∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ)^2)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa only [iteratedFDeriv_comp_add_right] using hnorm i hi (u + T * (j.val : ℝ))
    _ = B := by simp [B]

private theorem theta_even (T u : ℝ) : referenceUV_theta T (-u) = referenceUV_theta T u := by
  unfold referenceUV_theta referenceUV_thetaSum
  rw [← (Equiv.neg ℤ).tsum_eq]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply, Int.cast_neg, referenceUV_gauss0]
  ring_nf

private theorem iteratedFDeriv_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] F) {f : F → G} (hf : ContDiff ℝ 2 f) {i : ℕ} (hi : i ≤ 2) (x : E) :
    ‖iteratedFDeriv ℝ i (f ∘ A) x‖ ≤ ‖iteratedFDeriv ℝ i f (A x)‖ * ‖A‖^i := by
  rw [A.iteratedFDeriv_comp_right hf x (by exact_mod_cast hi)]
  simpa using (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i f (A x)) (fun _ => A))

/-- At fixed width, the same periodized Gaussian has uniform potential and
Hessian budgets on the additional periods between one and the width. -/
theorem gmt20_widthTorusPotential_bounds_small (w κ : ℝ) (hw : 0 < w) (hκ : 0 ≤ κ) :
    ∃ vInf v₁ v₂ : ℝ, 0 ≤ vInf ∧ 0 ≤ v₁ ∧ 0 ≤ v₂ ∧
      ∀ (T : ℝ) [Fact (0 < T)] [Fact (0 < w * T)] (hT : 0 < T),
        1 ≤ w * T → T ≤ 1 →
        ReferenceUVTorusPotentialBounds (w * T) κ vInf v₁ v₂
          (referencePlanar_widthTorusPotential T w hT hw) := by
  let k := ⌈w⌉₊ + 1
  let B := (k : ℝ) * (10 * ∑' a : ℤ, Real.exp (-(1 / 16) * (a : ℝ)^2))
  let M := (w^2)⁻¹ * Real.pi⁻¹ * B^2
  let H := (w^2)⁻¹ * Real.pi⁻¹ * (4 * B^2) * (w⁻¹)^2
  let W := referenceUV_edgeWeight κ (w / 2)
  have hB : 0 ≤ B := by positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hW : 0 ≤ W := by dsimp [W, referenceUV_edgeWeight]; positivity
  refine ⟨M, M * W * w^2, H * W * w^2, hM, by positivity, by positivity, ?_⟩
  intro T factT factL hT hside hT₁
  let L := w * T
  let v := referencePlanar_widthTorusPotential T w hT hw
  have hL : 0 < L := mul_pos hw hT
  have hLw : L ≤ w := mul_le_of_le_one_right hw.le hT₁
  have hk : 0 < k := by dsimp [k]; omega
  have hwk : w ≤ (k : ℝ) := (Nat.le_ceil w).trans (by dsimp [k]; push_cast; linarith)
  have hcover : 1 ≤ (k : ℝ) * T := hside.trans (mul_le_mul_of_nonneg_right hwk hT.le)
  obtain ⟨hc, hb⟩ := theta_iterated_norm_of_cover T k hk hcover
  change ∀ (i : ℕ), i ≤ 2 → ∀ u, ‖iteratedFDeriv ℝ i (referenceUV_theta T) u‖ ≤ B at hb
  let t := referenceUV_theta T
  let tc := referenceUV_thetaCircle T
  have htc : Continuous tc := by
    rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff]
    exact hc.continuous.congr (fun u => (referenceUV_thetaCircle_coe T u).symm)
  have htce (z : AddCircle T) : tc (-z) = tc z := by
    induction z using QuotientAddGroup.induction_on with
    | H u =>
      change tc (-QuotientAddGroup.mk u) = tc (QuotientAddGroup.mk u)
      simp only [← QuotientAddGroup.mk_neg, tc, referenceUV_thetaCircle_coe, theta_even]
  have htcb (z : AddCircle T) : |tc z| ≤ B := by
    induction z using QuotientAddGroup.induction_on with
    | H u =>
      simpa only [tc, referenceUV_thetaCircle_coe, iteratedFDeriv_zero_eq_comp,
        LinearIsometryEquiv.norm_map, Real.norm_eq_abs, Function.comp_apply] using hb 0 (by omega) u
  let b := referencePlanar_widthTorusBack T w hT hw
  have hbc : Continuous b := referencePlanar_widthTorusBack_continuous T w hT hw
  have hvc : Continuous v := by
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    exact (continuous_const.mul (htc.comp (continuous_fst.comp hbc))).mul
      (htc.comp (continuous_snd.comp hbc))
  have hvs (z : ReferenceUVSquareTorus L) : ‖v z‖ ≤ M := by
    change ‖((w^2)⁻¹ : ℂ) * ((Real.pi⁻¹ * tc (b z).1 * tc (b z).2 : ℝ) : ℂ)‖ ≤ M
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw.le,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    dsimp [M]
    rw [pow_two B]
    calc
      _ = ((w^2)⁻¹ * Real.pi⁻¹) * (|tc (b z).1| * |tc (b z).2|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (htcb _) (htcb _) (abs_nonneg _) hB)
        (by positivity)
  have hweight (z : ReferenceUVSquareTorus L) : referenceUV_torusScalarEdgeWeight L κ z ≤
      ENNReal.ofReal W := by
    have hn : ‖z‖ ≤ L / 2 := by
      apply norm_prod_le_iff.mpr
      constructor
      · simpa [abs_of_pos hL] using AddCircle.norm_le_half_period L hL.ne' (x := z.1)
      · simpa [abs_of_pos hL] using AddCircle.norm_le_half_period L hL.ne' (x := z.2)
    have hn' : ‖z‖ ≤ w / 2 := hn.trans (by linarith)
    unfold referenceUV_torusScalarEdgeWeight W referenceUV_edgeWeight
    apply ENNReal.ofReal_le_ofReal
    gcongr
  have hmass (D : ReferenceUVSquareTorus L → ℝ≥0∞) (C : ℝ) (hC : 0 ≤ C)
      (hD : ∀ z, D z ≤ ENNReal.ofReal C) :
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * D z) ≤ ENNReal.ofReal (C * W * w^2) := by
    have hvol : (volume : Measure (ReferenceUVSquareTorus L)) univ = ENNReal.ofReal (L^2) := by
      rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
        AddCircle.measure_univ,
        ← ENNReal.ofReal_mul hL.le, pow_two]
    calc
      _ ≤ ∫⁻ _z : ReferenceUVSquareTorus L, ENNReal.ofReal (C * W) := by
        apply lintegral_mono
        intro z
        rw [ENNReal.ofReal_mul hC, mul_comm]
        exact mul_le_mul' (hweight z) (hD z)
      _ = ENNReal.ofReal (C * W * L^2) := by
        rw [lintegral_const, hvol, ENNReal.ofReal_mul (mul_nonneg hC hW)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        gcongr
  refine ⟨hvc, ?_, hvs, ?_, ?_⟩
  · intro z
    have hneg : b (-z) = -b z := by
      unfold b referencePlanar_widthTorusBack
      apply Prod.ext <;> simp [map_neg]
    change ((w ^ 2)⁻¹ : ℂ) * ((Real.pi⁻¹ * tc (b (-z)).1 * tc (b (-z)).2 : ℝ) : ℂ) = _
    rw [hneg]
    simp only [Prod.fst_neg, Prod.snd_neg, htce]
    rfl
  · have hvi : Integrable v volume :=
      hvc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Measure.variation_withDensityᵥ hvi, lintegral_withDensity_eq_lintegral_mul₀
      hvc.measurable.enorm.aemeasurable
      (referenceUV_torusScalarEdgeWeight_measurable L κ).aemeasurable]
    simp_rw [Pi.mul_apply, mul_comm (‖v _‖ₑ)]
    exact hmass (fun z => ‖v z‖ₑ) M hM fun z => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hvs z)
  · let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := w⁻¹ • ContinuousLinearMap.id ℝ _
    let f : ℝ × ℝ → ℝ := t ∘ ContinuousLinearMap.fst ℝ ℝ ℝ
    let g : ℝ × ℝ → ℝ := t ∘ ContinuousLinearMap.snd ℝ ℝ ℝ
    let P : ℝ × ℝ → ℝ := f * g
    have hfc : ContDiff ℝ 2 f := hc.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff
    have hgc : ContDiff ℝ 2 g := hc.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff
    have hPc : ContDiff ℝ 2 P := hfc.mul hgc
    have hPA : ContDiff ℝ 2 (P ∘ A) := hPc.comp A.contDiff
    have hA : ‖A‖ ≤ w⁻¹ := by
      refine (norm_smul_le _ _).trans ?_
      rw [Real.norm_of_nonneg (inv_pos.mpr hw).le]
      exact mul_le_of_le_one_right (inv_pos.mpr hw).le ContinuousLinearMap.norm_id_le
    have hPb (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 P x‖ ≤ 4 * B^2 := by
      have hf (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i f x‖ ≤ B :=
        (iteratedFDeriv_comp_le _ hc hi x).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
            (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ))).trans (hb i hi _))
      have hg (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i g x‖ ≤ B :=
        (iteratedFDeriv_comp_le _ hc hi x).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
            (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ))).trans (hb i hi _))
      refine (norm_iteratedFDeriv_mul_le hfc hgc x (n := 2) le_rfl).trans ?_
      calc
        _ ≤ ∑ i ∈ Finset.range (2 + 1), ((2 : ℕ).choose i : ℝ) * B * B := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ 2 := by have := Finset.mem_range.mp hi; omega
          gcongr
          · exact hf i hi'
          · exact hg (2-i) (by omega)
        _ = _ := by norm_num [Finset.sum_range_succ]; ring
    have hfun : v ∘ referenceUV_toSquareTorus L =
        Complex.ofRealLI ∘ (((w^2)⁻¹ * Real.pi⁻¹) • (P ∘ A)) := by
      funext x
      rw [referencePlanar_widthTorusPotential_lift T w hT hw]
      simp only [referencePlanar_widthPeriodicLift, referenceUV_gaussianTorusPotential_toSquareTorus,
        Function.comp_apply, Complex.ofRealLI_apply, Pi.smul_apply, smul_eq_mul, P, Pi.mul_apply,
        A, smul_apply, ContinuousLinearMap.id_apply, f, g, t]
      rw [show w * T / w = T by field_simp]
      push_cast
      ring
    have hscaled : ContDiff ℝ 2 (((w^2)⁻¹ * Real.pi⁻¹) • (P ∘ A)) := by
      change ContDiff ℝ 2 (fun x : ℝ × ℝ => ((w^2)⁻¹ * Real.pi⁻¹) • P (A x))
      exact hPA.const_smul ((w^2)⁻¹ * Real.pi⁻¹)
    refine ⟨by rw [hfun]; exact Complex.ofRealLI.contDiff.comp hscaled,
      fun _ => ENNReal.ofReal H, measurable_const, ?_, ?_⟩
    · intro x
      rw [← ofReal_norm, hfun, Complex.ofRealLI.norm_iteratedFDeriv_comp_left hscaled.contDiffAt le_rfl,
        iteratedFDeriv_const_smul_apply hPA.contDiffAt, norm_smul, Real.norm_of_nonneg (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (iteratedFDeriv_comp_le A hPc le_rfl x)
        (by positivity)).trans ?_
      dsimp [H]
      rw [← mul_assoc]
      gcongr
      exact hPb _
    · simpa only [mul_comm (ENNReal.ofReal H)] using hmass (fun _ => ENNReal.ofReal H) H hH
        (fun _ => le_rfl)

end TiltedIsing.Impl.RG
