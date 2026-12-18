-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Cauchy on the actual nonreference beta history line -/

public section

namespace TiltedIsing.Impl.RG

open Set Metric

/-- The complex affine line through the two prescribed RG histories. -/
@[expose] def coefficientRgComplexHistoryLine
    (H₀ H₁ : SourceCriticalComplexHistory) (z : ℂ) : SourceCriticalComplexHistory :=
  ⟨fun k => H₀.q k + z • (H₁.q k - H₀.q k),
    fun k => H₀.lambda k + z • (H₁.lambda k - H₀.lambda k)⟩

private theorem complexHistoryLine_weighted_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u v : E) {m e d a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : m * ‖u‖ ≤ e) (hv : m * ‖v‖ ≤ e)
    (hdir : m * ‖v - u‖ ≤ d) (z : ℂ) :
    m * ‖u + z • (v - u)‖ ≤ e + ‖z - (b : ℂ)‖ * d := by
  have heq : u + z • (v - u) =
      (a : ℂ) • u + (b : ℂ) • v + (z - (b : ℂ)) • (v - u) := by
    have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    calc
      _ = ((a : ℂ) + (b : ℂ)) • u + z • (v - u) := by rw [hab', one_smul]
      _ = _ := by module
  rw [heq]
  calc
    _ ≤ m * (‖(a : ℂ) • u + (b : ℂ) • v‖ + ‖(z - (b : ℂ)) • (v - u)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) hm
    _ ≤ m * (‖(a : ℂ) • u‖ + ‖(b : ℂ) • v‖ + ‖(z - (b : ℂ)) • (v - u)‖) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_add_le _ _) le_rfl) hm
    _ = a * (m * ‖u‖) + b * (m * ‖v‖) + ‖z - (b : ℂ)‖ * (m * ‖v - u‖) := by
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      ring
    _ ≤ a * e + b * e + ‖z - (b : ℂ)‖ * d :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb))
        (mul_le_mul_of_nonneg_left hdir (norm_nonneg _))
    _ = _ := by rw [← add_mul, hab, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The complex beta bound on the twice-enlarged history ball gives
the nonreference part of the two-history estimate by Cauchy's inequality
(§5.4.2 [`sec:critical-flow`]). Both endpoints are in the same history ball. The
direction bounds and radius are independent of the terminal prefix.
The analytic premise is on the actual sampled affine history line. -/
theorem coefficientRgComplexNonreferenceBeta_twoHistory_of_complexBound
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H₀ H₁ : SourceCriticalComplexHistory) (j : ℕ)
    {e hq hl C δ : ℝ} (he : 0 < e) (hq₀ : 0 ≤ hq) (hl₀ : 0 ≤ hl)
    (hdir : 0 < hq + hl) (h₀ : H₀.InDomain e) (h₁ : H₁.InDomain e)
    (hq' : ∀ k, criticalFlowHistoryWeight k * ‖H₁.q k - H₀.q k‖ ≤ hq)
    (hl' : ∀ k, ‖H₁.lambda k - H₀.lambda k‖ ≤ hl)
    (hanalytic : ∀ c ∈ segment ℝ (0 : ℂ) 1, DiffContOnCl ℂ
      (fun z => sourceCriticalComplexNonreferenceBeta D V (coefficientRgComplexHistoryLine H₀ H₁ z) j)
      (ball c (e / (hq + hl))))
    (hcomplex : ∀ H : SourceCriticalComplexHistory, H.InDomain (2 * e) →
      ‖sourceCriticalComplexNonreferenceBeta D V H j‖ ≤
        C * (δ + (2 * e) ^ 2 + 2 * e * D.shell.dStar.val) * criticalHistoryDecay ^ j) :
    ‖sourceCriticalComplexNonreferenceBeta D V H₁ j -
      sourceCriticalComplexNonreferenceBeta D V H₀ j‖ ≤
      C * (δ / e + 4 * e + 2 * D.shell.dStar.val) * (hq + hl) * criticalHistoryDecay ^ j := by
  let f z := sourceCriticalComplexNonreferenceBeta D V (coefficientRgComplexHistoryLine H₀ H₁ z) j
  let R := e / (hq + hl)
  have hR : 0 < R := div_pos he hdir
  have hdom (c : ℂ) (hc : c ∈ segment ℝ (0 : ℂ) 1) (z : ℂ) (hz : z ∈ sphere c R) :
      (coefficientRgComplexHistoryLine H₀ H₁ z).InDomain (2 * e) := by
    obtain ⟨a, b, ha, hb, hab, hcb⟩ := hc
    have hcb' : (b : ℂ) = c := by simpa [Complex.real_smul] using hcb
    have hr : ‖z - (b : ℂ)‖ = R := by
      rw [hcb', ← dist_eq_norm]
      exact hz
    have hqd : R * hq ≤ e := by
      dsimp only [R]
      calc
        _ ≤ (e / (hq + hl)) * (hq + hl) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl₀) hR.le
        _ = _ := div_mul_cancel₀ _ hdir.ne'
    have hld : R * hl ≤ e := by
      dsimp only [R]
      calc
        _ ≤ (e / (hq + hl)) * (hq + hl) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hq₀) hR.le
        _ = _ := div_mul_cancel₀ _ hdir.ne'
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have hw : 0 ≤ criticalFlowHistoryWeight k :=
        pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
      have h := complexHistoryLine_weighted_norm_le (H₀.q k) (H₁.q k) hw ha hb hab
        (h₀.1 k) (h₁.1 k) (hq' k) z
      change criticalFlowHistoryWeight k * ‖H₀.q k + z • (H₁.q k - H₀.q k)‖ ≤ _
      rw [hr] at h
      linarith
    · have h := complexHistoryLine_weighted_norm_le (H₀.lambda k) (H₁.lambda k)
        (m := 1) zero_le_one ha hb hab
        (by simpa using h₀.2 k) (by simpa using h₁.2 k) (by simpa using hl' k) z
      change ‖H₀.lambda k + z • (H₁.lambda k - H₀.lambda k)‖ ≤ _
      rw [hr, one_mul] at h
      linarith
  have hd (c : ℂ) (hc : c ∈ segment ℝ (0 : ℂ) 1) :
      ‖deriv f c‖ ≤ C * (δ / e + 4 * e + 2 * D.shell.dStar.val) *
        (hq + hl) * criticalHistoryDecay ^ j := by
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hanalytic c hc)
      (fun z hz => hcomplex _ (hdom c hc z hz))).trans_eq ?_
    dsimp only [R]
    field_simp [he.ne', hdir.ne']
    ring
  have hdiff (c : ℂ) (hc : c ∈ segment ℝ (0 : ℂ) 1) : DifferentiableAt ℂ f c :=
    (hanalytic c hc).differentiableAt isOpen_ball (mem_ball_self hR)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hdiff hd
    (convex_segment (0 : ℂ) 1) (left_mem_segment ℝ (0 : ℂ) 1)
    (right_mem_segment ℝ (0 : ℂ) 1)
  have hleft : coefficientRgComplexHistoryLine H₀ H₁ 0 = H₀ := by
    cases H₀
    simp [coefficientRgComplexHistoryLine]
  have hright : coefficientRgComplexHistoryLine H₀ H₁ 1 = H₁ := by
    cases H₁
    simp [coefficientRgComplexHistoryLine, add_sub_cancel]
  simpa only [f, hleft, hright, sub_zero, norm_one, mul_one] using h

end TiltedIsing.Impl.RG
