-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReferencePaired
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Reference prefix comparison and the flat-history limit -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Metric Set Weak51
open scoped Topology

private theorem referencePrefix_sub_le_of_marks {J : ℕ}
    (F : (Fin (J + 1) → ℂ) → ℂ) {e C : ℝ} (he : 0 < e)
    (hF : AnalyticOnNhd ℂ F (ball 0 (4*e)))
    (hMark : ∀ p, ‖p‖ ≤ 3*e → ∀ k : Fin (J + 1),
      ‖fderiv ℂ F p (Pi.single k 1)‖ ≤ C * e * memory (3 / 4) J k.val)
    (p q : Fin (J + 1) → ℂ) (hp : ‖p‖ ≤ 3*e) (hq : ‖q‖ ≤ 3*e) :
    ‖F q - F p‖ ≤ ∑ k : Fin (J + 1), (C * e * memory (3 / 4) J k.val) * ‖q k - p k‖ := by
  let path (t : ℝ) := p + t • (q - p)
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖path t‖ ≤ 3*e := by
    have hEq : path t = (1-t) • p + t • q := by
      simp only [path, smul_sub, sub_smul, one_smul]
      abel
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hq ht.1)).trans_eq (by ring)
  have hDir (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => F (path u)) (fderiv ℂ F (path t) (q-p)) t := by
    have hP : HasDerivAt path (q-p) t := by
      simpa only [path,one_smul] using ((hasDerivAt_id' t).smul_const (q-p)).const_add p
    have hBall := mem_ball_zero_iff.mpr ((hpath t ht).trans_lt (by linarith : 3*e < 4*e))
    exact ((hF (path t) hBall).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hP
  have hWeight (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℂ F (path t) (q-p)‖ ≤
        ∑ k : Fin (J + 1), (C * e * memory (3 / 4) J k.val) * ‖q k - p k‖ := by
    let L := fderiv ℂ F (path t)
    have hExpand : (∑ k : Fin (J + 1), (q k-p k) • Pi.single k (1 : ℂ)) = q-p := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    change ‖L (q-p)‖ ≤ _
    conv_lhs => rw [← hExpand]
    simp only [map_sum,map_smul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul,mul_comm ‖q k-p k‖]
    exact mul_le_mul_of_nonneg_right (hMark _ (hpath t ht) k) (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hDir t ht).hasDerivWithinAt)
    (fun t ht => hWeight t ⟨ht.1,ht.2.le⟩)
  simpa only [path,zero_smul,add_zero,one_smul,add_sub_cancel] using h

/-- Compare two prescribed quartic prefixes using the same reference
scalar and normalized beta. Each shell keeps its own memory weight.
The chart constants and the radius precede the member and the depth
(Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalItem4_causalReferenceScalarBeta_difference_on_member
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ Cq Cβ : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < Cq ∧ 0 < Cβ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ), 0 < e → e ≤ e₀ →
        let A := movingNativeChart (P.O i y)
        ∀ J : ℕ,
          let Z (q : Fin (J + 1) → ℂ) := item4PhysicalCausalRatios A (physicalT2ExtendPrefix q) (J + 1)
          let β := coefficientRgComplexReferencePrefixBeta (physicalNativeShellChart A) J
          ∀ (p q : Fin (J + 1) → ℂ), ‖p‖ ≤ 3*e → ‖q‖ ≤ 3*e →
            ‖Z q - Z p‖ ≤ ∑ k : Fin (J + 1), (Cq * e * memory (3 / 4) J k.val) * ‖q k - p k‖ ∧
            ‖β q - β p‖ ≤ ∑ k : Fin (J + 1), (Cβ * e * memory (3 / 4) J k.val) * ‖q k - p k‖ := by
  obtain ⟨S,e₀,Cq,Cβ,hS,he₀,hCq,hCβ,h⟩ :=
    physicalItem4_causalReferenceScalarBeta_on_member support hsupport
  refine ⟨S,e₀,Cq,Cβ,hS,he₀,hCq,hCβ,?_⟩
  intro W s b P hs i y e he he' A J Z β p q hp hq
  obtain ⟨hZ,hβ,hMark⟩ := h W s b P hs i y e he he' J
  exact ⟨referencePrefix_sub_le_of_marks Z he hZ (fun x hx k => (hMark x hx k).1) p q hp hq,
    referencePrefix_sub_le_of_marks β he hβ (fun x hx k => (hMark x hx k).2) p q hp hq⟩

private theorem referenceMemory_tendsto_zero {θ M : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1)
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (hM : 0 ≤ M) (hBound : ∀ k, ‖x k‖ ≤ M) :
    Tendsto (fun j => ∑ k ∈ Finset.range (j+1), θ^(j-k) * x k) atTop (𝓝 0) := by
  let f (j k : ℕ) := if k ≤ j then θ^k * x (j-k) else 0
  have hLim (k : ℕ) : Tendsto (fun j => f j k) atTop (𝓝 0) := by
    have h := (hx.comp (tendsto_sub_atTop_nat k)).const_mul (θ^k)
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop k] with j hj
    simp only [f,ite_eq_left hj,Function.comp_apply]
  have hDom : ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, ‖f j k‖ ≤ θ^k*M := Eventually.of_forall fun j k => by
    by_cases hj : k ≤ j
    · change ‖(if k ≤ j then θ^k * x (j-k) else 0)‖ ≤ _
      rw [ite_eq_left hj,norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hθ _)]
      exact mul_le_mul_of_nonneg_left (hBound _) (pow_nonneg hθ _)
    · simpa only [f,ite_eq_right hj,norm_zero] using mul_nonneg (pow_nonneg hθ k) hM
  have h := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hθ hθ').mul_right M) (g := fun _ => 0) hLim hDom
  rw [tsum_zero] at h
  refine h.congr' (Eventually.of_forall fun j => ?_)
  change (∑' k, f j k) = ∑ k ∈ Finset.range (j+1), θ^(j-k) * x k
  rw [tsum_eq_sum (s := Finset.range (j+1)) (fun k hk => by
    simp only [f,ite_eq_right (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hk)])]
  rw [← Finset.sum_range_reflect (fun k => θ^(j-k) * x k) (j+1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hj : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [f,ite_eq_left hj,Nat.add_sub_cancel,Nat.sub_sub_self hj]

/-- The flat reference limit vanishes once the same Taylor functional
is compared with an actual convergent quartic trajectory. Summable
birth weights transfer the vanishing increments to the constant
profile (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem referenceFlat_tendsto_zero_of_trajectoryComparison
    (D : AdaptedInfraredCutoffData) (l : ℕ → ℝ) (t : ℝ)
    {e Cm Cg : ℝ} (he : 0 < e)
    (ht : |t| ≤ 3*e) (hl : ∀ k, |l k| ≤ 3*e) (hlim : Tendsto l atTop (𝓝 t))
    (hCompare : ∀ j,
      |(coefficientRgComplexReferencePrefixBeta D j (fun k => (l k.val : ℂ))).re -
        (l (j+1) - l j)| ≤ Cg * ((2 : ℝ)^(-(1 / 2 : ℝ)))^j)
    (hAna : ∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4*e)))
    (hMark : ∀ j p, ‖p‖ ≤ 3*e → ∀ k : Fin (j + 1),
      ‖fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) p (Pi.single k 1)‖ ≤
        Cm * e * memory (3 / 4) j k.val) :
    Tendsto (fun j => (coefficientRgComplexReferencePrefixBeta D j (fun _ => (t : ℂ))).re) atTop (𝓝 0) := by
  let β (j : ℕ) := coefficientRgComplexReferencePrefixBeta D j
  let q (j : ℕ) (k : Fin (j + 1)) := (l k.val : ℂ)
  let p (j : ℕ) (_ : Fin (j + 1)) := (t : ℂ)
  let θ := (2 : ℝ)^(-(3 / 4 : ℝ))
  let a := (2 : ℝ)^(-(1 / 2 : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha' : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hθ : 0 ≤ θ := Real.rpow_nonneg (by norm_num) _
  have hθ' : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hMem (j k : ℕ) : memory (3/4) j k = θ^(j-k) := by
    unfold memory θ
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hx : Tendsto (fun j => ‖l j - t‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hconv := referenceMemory_tendsto_zero hθ hθ' hx (M := 6*e) (by positivity)
    (fun k => by
      rw [norm_norm]
      exact (norm_sub_le _ _).trans (by rw [Real.norm_eq_abs,Real.norm_eq_abs]; linarith [hl k]))
  have hDiff (j : ℕ) : ‖β j (q j) - β j (p j)‖ ≤
      (Cm*e) * ∑ k ∈ Finset.range (j+1), θ^(j-k) * ‖l k-t‖ := by
    have hp : ‖p j‖ ≤ 3*e := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ => by
      simpa only [p,Complex.norm_real,Real.norm_eq_abs] using ht
    have hq : ‖q j‖ ≤ 3*e := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => by
      simpa only [q,Complex.norm_real,Real.norm_eq_abs] using hl k.val
    refine (referencePrefix_sub_le_of_marks (β j) he (hAna j) (hMark j) _ _ hp hq).trans_eq ?_
    simp only [q,p,← Complex.ofReal_sub,Complex.norm_real,hMem,mul_assoc,← Finset.mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun k => θ^(j-k) * ‖l k-t‖)]
  have hDiff' : Tendsto (fun j => (β j (q j)).re - (β j (p j)).re) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa only [mul_zero] using hconv.const_mul (Cm*e))
    rw [Real.norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hDiff j)
  have hInc : Tendsto (fun j => l (j+1) - l j) atTop (𝓝 0) := by
    simpa only [sub_self,Function.comp_apply] using (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
  have hComp : Tendsto (fun j => (β j (q j)).re - (l (j+1) - l j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun j => by simpa only [Real.norm_eq_abs] using hCompare j)
      (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').const_mul Cg)
  have h := (hComp.add hInc).sub hDiff'
  simpa only [add_zero,sub_zero,sub_add_cancel,sub_sub_cancel] using h

end TiltedIsing.Impl.RG.Packet3
