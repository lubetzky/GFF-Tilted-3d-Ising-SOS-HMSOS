-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorSymbolJets
public import TiltedIsing.Impl.Sector.FreeCentralSectorCellStencil

import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceLogTaylor

/-! # Logarithmic quadrature on cells separated from the nodes -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Set
open scoped ContDiff

noncomputable section

private theorem angular_logLinePolynomial (T : RGTorusShape) {f : (ℝ × ℝ) → ℝ}
    (hf : ContDiff ℝ 3 f) (x : (ℝ × ℝ)) :
    ∃ q : Fin 6 → ℝ, ∀ u : (ℝ × ℝ),
      let v := freeSectorReciprocalShift T u
      let F := fun t : ℝ => f (x + t • v)
      Real.log (F 0) + deriv F 0 / F 0 +
        (iteratedDeriv 2 F 0 / F 0 - (deriv F 0 / F 0) ^ 2) / 2 =
        freeSectorOffsetQuadratic q u := by
  let a : (ℝ × ℝ) := (T.basis.i₁₁, -T.basis.i₁₂)
  let b : (ℝ × ℝ) := (T.basis.i₂₁, -T.basis.i₂₂)
  let L := fderiv ℝ f x
  let Q := fderiv ℝ (fderiv ℝ f) x
  let l₁ := L a / f x
  let l₂ := L b / f x
  refine ⟨![Real.log (f x), l₁, l₂, (Q a a / f x - l₁ ^ 2) / 2,
    ((Q a b + Q b a) / f x - 2 * l₁ * l₂) / 2, (Q b b / f x - l₂ ^ 2) / 2], ?_⟩
  intro u v F
  have hv : v = u.1 • a + u.2 • b := by
    apply Prod.ext <;> simp [v, a, b, freeSectorReciprocalShift, freeSectorLogWeightTilt] <;> ring
  have h₁ : deriv F 0 = L v := by
    rw [← iteratedDeriv_one, freeSector_iteratedDeriv_line hf (by decide)]
    simp [L]
  have h₂ : iteratedDeriv 2 F 0 = Q v v := by
    rw [freeSector_iteratedDeriv_line hf (by decide), iteratedFDeriv_two_apply]
    simp [Q]
  rw [h₁, h₂, show F 0 = f x by simp [F], hv]
  simp [freeSectorOffsetQuadratic, l₁, l₂, div_eq_mul_inv, mul_add]
  ring

private theorem relative_jet_bounds {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 3 f)
    (x v : (ℝ × ℝ)) {c C d s : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hd : 0 < d)
    (hds : d ≤ s) (hs : s ≤ Real.pi) (t : ℝ)
    (hval : c * s ^ 2 ≤ f (x + t • v))
    (h₁ : ‖iteratedFDeriv ℝ 1 f (x + t • v)‖ ≤ C * s)
    (h₂ : ‖iteratedFDeriv ℝ 2 f (x + t • v)‖ ≤ C)
    (h₃ : ‖iteratedFDeriv ℝ 3 f (x + t • v)‖ ≤ C) :
    let F := fun u : ℝ => f (x + u • v)
    let L := ((1 + Real.pi) * (1 + C / c)) * (‖v‖ / d)
    ∀ j ∈ ({1, 2, 3} : Finset ℕ), |iteratedDeriv j F t / F t| ≤ L ^ j := by
  intro F L j hj
  have hsp := hd.trans_le hds
  have hfpos : 0 < F t := (mul_pos hc (sq_pos_of_pos hsp)).trans_le hval
  let M := (1 + Real.pi) * (1 + C / c)
  have hq := div_nonneg hC hc.le
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [Real.pi_pos]
  have hqM : C / c ≤ M := by dsimp [M]; nlinarith [Real.pi_pos]
  have hδM : C / c * d ≤ M := by
    dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_left (hds.trans hs) hq, Real.pi_pos, hq,
      mul_nonneg Real.pi_pos.le hq]
  have hM₂ : M ≤ M ^ 2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M by linarith)]
  have hM₃ : M ^ 2 ≤ M ^ 3 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg M)]
  have hcast : j ≤ 3 := by simp at hj; rcases hj with rfl | rfl | rfl <;> decide
  have hjet : |iteratedDeriv j F t| ≤ ‖iteratedFDeriv ℝ j f (x + t • v)‖ * ‖v‖ ^ j := by
    change |iteratedDeriv j (fun u : ℝ => f (x + u • v)) t| ≤ _
    rw [freeSector_iteratedDeriv_line hf hcast, ← Real.norm_eq_abs]
    simpa using (iteratedFDeriv ℝ j f (x + t • v)).le_opNorm (fun _ => v)
  have hb : c * d ^ 2 ≤ F t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hds 2) hc.le).trans hval
  rw [abs_div, abs_of_pos hfpos]
  simp at hj
  rcases hj with rfl | rfl | rfl
  · rw [pow_one]
    refine (div_le_div₀ (by positivity : 0 ≤ C * s * ‖v‖)
      (hjet.trans (by rw [pow_one]; gcongr)) (mul_pos hc (sq_pos_of_pos hsp)) hval).trans ?_
    have he : C * s * ‖v‖ / (c * s ^ 2) = (C / c) * (‖v‖ / s) := by
      field_simp [hc.ne', hsp.ne']
    rw [he]
    exact mul_le_mul hqM (div_le_div_of_nonneg_left (norm_nonneg _) hd hds)
      (by positivity) (zero_le_one.trans hM)
  · refine (div_le_div₀ (by positivity : 0 ≤ C * ‖v‖ ^ 2)
      (hjet.trans (by gcongr)) (mul_pos hc (sq_pos_of_pos hd)) hb).trans ?_
    have he : C * ‖v‖ ^ 2 / (c * d ^ 2) = (C / c) * (‖v‖ / d) ^ 2 := by
      field_simp
    rw [he, show L = M * (‖v‖ / d) from rfl, mul_pow]
    exact mul_le_mul_of_nonneg_right (hqM.trans hM₂) (by positivity)
  · refine (div_le_div₀ (by positivity : 0 ≤ C * ‖v‖ ^ 3)
      (hjet.trans (by gcongr)) (mul_pos hc (sq_pos_of_pos hd)) hb).trans ?_
    have he : C * ‖v‖ ^ 3 / (c * d ^ 2) = (C / c * d) * (‖v‖ / d) ^ 3 := by
      field_simp
    rw [he, show L = M * (‖v‖ / d) from rfl, mul_pow]
    exact mul_le_mul_of_nonneg_right (hδM.trans (hM₂.trans hM₃)) (by positivity)

/-- Control of the first three derivatives away from quadratic zeros gives
a cubic stencil bound when every angle on the far cell has distance at
least d to the nearest zero. -/
theorem freeSector_angularLog_stencil_le (T : RGTorusShape) (H : ℝ)
    (hT : rgTorusShapeNorm T ≤ H) {f : (ℝ × ℝ) → ℝ} (hf : ContDiff ℝ 3 f)
    (x : (ℝ × ℝ)) (distToZero : (ℝ × ℝ) → ℝ) {c C d : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hd : 0 < d)
    (hdist : ∀ v, ‖v‖ ≤ freeSectorFarRadius T H → d ≤ distToZero (x + v))
    (hπ : ∀ y, distToZero y ≤ Real.pi)
    (hval : ∀ y, c * distToZero y ^ 2 ≤ f y)
    (h₁ : ∀ y, ‖iteratedFDeriv ℝ 1 f y‖ ≤ C * distToZero y)
    (h₂ : ∀ y, ‖iteratedFDeriv ℝ 2 f y‖ ≤ C)
    (h₃ : ∀ y, ‖iteratedFDeriv ℝ 3 f y‖ ≤ C) :
    let g := fun u => Real.log (f (x + freeSectorReciprocalShift T u))
    IntegrableOn g freeSectorPrincipalSquare (volume.prod volume) ∧
      |freeSectorOffsetStencil g - freeSectorOffsetMean g| ≤
        2 * (((1 + Real.pi) * (1 + C / c)) * (freeSectorFarRadius T H / d)) ^ 3 := by
  intro g
  let M := (1 + Real.pi) * (1 + C / c)
  let R := freeSectorFarRadius T H
  let E := (M * (R / d)) ^ 3
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hR : 0 < R := freeSectorFarRadius_pos T H
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hnorm {u : (ℝ × ℝ)} (hu : u ∈ freeSectorPrincipalSquare) :
      ‖freeSectorReciprocalShift T u‖ ≤ R := by
    refine (freeSectorReciprocalShift_norm_of_mem T H hT hu).trans ?_
    exact div_le_div_of_nonneg_right (by gcongr; exact le_max_right 1 H)
      (show 0 ≤ (T.scale : ℝ) by exact_mod_cast T.scale.pos.le)
  have hpos (v : (ℝ × ℝ)) (hv : ‖v‖ ≤ R) : 0 < f (x + v) :=
    (mul_pos hc (sq_pos_of_pos (hd.trans_le (hdist v hv)))).trans_le (hval _)
  have hshift : Continuous (freeSectorReciprocalShift T) := by
    change Continuous (fun u : ℝ × ℝ => freeSectorReciprocalShift T u)
    simp only [freeSectorReciprocalShift, freeSectorLogWeightTilt]
    fun_prop
  have hcont : Continuous (fun u => f (x + freeSectorReciprocalShift T u)) :=
    hf.continuous.comp (continuous_const.add hshift)
  have hint : IntegrableOn g freeSectorPrincipalSquare (volume.prod volume) := by
    let U := (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) ∩
      {u | ‖freeSectorReciprocalShift T u‖ ≤ R}
    have hU : IsCompact U := (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le hshift.norm continuous_const)
    have hcontU : ContinuousOn g U := fun u hu =>
      (hcont.continuousAt.log (hpos _ hu.2).ne').continuousWithinAt
    exact (hcontU.integrableOn_compact hU).mono_set
      (fun u hu => ⟨Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hu, hnorm hu⟩)
  obtain ⟨q, hq⟩ := angular_logLinePolynomial T hf x
  have hTaylor (u : (ℝ × ℝ)) (hu : ‖freeSectorReciprocalShift T u‖ ≤ R) :
      |g u - freeSectorOffsetQuadratic q u| ≤ E := by
    let v := freeSectorReciprocalShift T u
    let F := fun t : ℝ => f (x + t • v)
    have hF : ContDiff ℝ 3 F := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have ht (t : ℝ) (hm : t ∈ Icc (0 : ℝ) 1) : ‖t • v‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm.2).trans hu
    have hrel (t : ℝ) (hm : t ∈ Icc (0 : ℝ) 1) :=
      relative_jet_bounds hf x v hc hC hd (hdist _ (ht t hm)) (hπ _) t
        (hval _) (h₁ _) (h₂ _) (h₃ _)
    have he := freeSector_positive_logTaylor_le hF (fun t hm => hpos _ (ht t hm))
      (show 0 ≤ M * (‖v‖ / d) by positivity)
      (fun t hm => by simpa only [pow_one] using hrel t hm 1 (by decide))
      (fun t hm => hrel t hm 2 (by decide)) (fun t hm => hrel t hm 3 (by decide))
    have hq' := hq u
    change Real.log (F 0) + deriv F 0 / F 0 +
      (iteratedDeriv 2 F 0 / F 0 - (deriv F 0 / F 0) ^ 2) / 2 =
      freeSectorOffsetQuadratic q u at hq'
    rw [hq'] at he
    exact (by simpa only [F, one_smul] using he : |g u - freeSectorOffsetQuadratic q u| ≤
      (M * (‖v‖ / d)) ^ 3).trans (by
        dsimp [E]
        gcongr)
  have hzero : g 0 = freeSectorOffsetQuadratic q 0 := by
    rw [← hq]
    have hz : freeSectorReciprocalShift T 0 = 0 := by
      apply Prod.ext <;> simp [freeSectorReciprocalShift, freeSectorLogWeightTilt]
    simp [g, hz, iteratedDeriv_succ]
  refine ⟨hint, ?_⟩
  rw [abs_sub_comm]
  exact freeSectorOffsetMean_sub_stencil_le g q hint hE (fun u hu => hTaylor u (hnorm hu))
    hzero (fun b => hTaylor _ (freeSectorReciprocalShift_periodStep_le T H hT b))
    (fun b => hTaylor _ (by rw [freeSectorReciprocalShift_neg, norm_neg]; exact
      freeSectorReciprocalShift_periodStep_le T H hT b))

end

end TiltedIsing.Impl.RG

end
