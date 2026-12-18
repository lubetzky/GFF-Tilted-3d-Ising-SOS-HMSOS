-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Taylor bounds for the logarithmic free symbol along a reciprocal displacement -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set Filter
open scoped Topology

noncomputable section

/-- The angular symbol along a real line, and its successive derivatives. -/
def freeSectorLineJet (a b : ℂ) (v : ℝ × ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (if j = 0 then 1 else 0) +
    a * ((v.1 : ℂ) * Complex.I) ^ j * Complex.exp ((t : ℂ) * ((v.1 : ℂ) * Complex.I)) +
    b * ((v.2 : ℂ) * Complex.I) ^ j * Complex.exp ((t : ℂ) * ((v.2 : ℂ) * Complex.I))

private theorem hasDerivAt_freeSectorLineJet (a b : ℂ) (v : ℝ × ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (freeSectorLineJet a b v j) (freeSectorLineJet a b v (j + 1) t) t := by
  have hExp (x : ℝ) :
      HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * ((x : ℂ) * Complex.I)))
        (Complex.exp ((t : ℂ) * ((x : ℂ) * Complex.I)) * ((x : ℂ) * Complex.I)) t := by
    have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! Complex.ofRealCLM.hasDerivAt (x := t)
    simpa using (h.mul_const ((x : ℂ) * Complex.I)).cexp
  have h := ((hasDerivAt_const t (if j = 0 then (1 : ℂ) else 0)).add
    ((hExp v.1).const_mul (a * ((v.1 : ℂ) * Complex.I) ^ j))).add
    ((hExp v.2).const_mul (b * ((v.2 : ℂ) * Complex.I) ^ j))
  have he :
      0 + a * ((v.1 : ℂ) * Complex.I) ^ j *
          (Complex.exp ((t : ℂ) * ((v.1 : ℂ) * Complex.I)) * ((v.1 : ℂ) * Complex.I)) +
        b * ((v.2 : ℂ) * Complex.I) ^ j *
          (Complex.exp ((t : ℂ) * ((v.2 : ℂ) * Complex.I)) * ((v.2 : ℂ) * Complex.I)) =
        freeSectorLineJet a b v (j + 1) t := by
    simp only [freeSectorLineJet, Nat.add_one_ne_zero, ite_false, zero_add, pow_succ]
    ring
  exact h.congr_deriv he

private theorem norm_freeSectorLineJet_le (a b : ℂ) (v : ℝ × ℝ) (j : ℕ)
    (hj : j ≠ 0) (t : ℝ) :
    ‖freeSectorLineJet a b v j t‖ ≤ (‖a‖ + ‖b‖) * ‖v‖ ^ j := by
  have he (x : ℝ) : ‖Complex.exp ((t : ℂ) * ((x : ℂ) * Complex.I))‖ = 1 := by
    rw [← mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  simp only [freeSectorLineJet, ite_eq_right hj, zero_add]
  refine (norm_add_le _ _).trans ?_
  simp only [Complex.norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, mul_one, he]
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le v) _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) _) (norm_nonneg _))

private theorem hasDerivAt_realPart {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hd : HasDerivAt f f' t) : HasDerivAt (fun s => (f s).re) f'.re t := by
  simpa using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd

private theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hd : HasDerivAt f f' t) (ht : f t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖f s‖) (f' / f t).re t := by
  have hnorm : f t / f t ∈ Complex.slitPlane := by
    rw [div_self ht]
    exact Complex.one_mem_slitPlane
  have h := (hasDerivAt_realPart ((hd.div_const (f t)).clog_real hnorm)).add_const (Real.log ‖f t‖)
  have hne : ∀ᶠ s in 𝓝 t, f s ≠ 0 := hd.continuousAt.eventually_ne ht
  have heq : (fun s => Real.log ‖f s‖) =ᶠ[𝓝 t]
      (fun s => (Complex.log (f s / f t)).re + Real.log ‖f t‖) := by
    filter_upwards [hne] with s hs
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hs)
      (norm_ne_zero_iff.mpr ht), sub_add_cancel]
  simpa [div_self ht] using h.congr_of_eventuallyEq heq

private theorem contDiffAt_log_norm {f : ℝ → ℂ} {t : ℝ} {n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f t) (ht : f t ≠ 0) : ContDiffAt ℝ n (fun s => Real.log ‖f s‖) t := by
  have he : (fun s => Real.log ‖f s‖) = fun s => (2 : ℝ)⁻¹ * Real.log (Complex.normSq (f s)) := by
    funext s
    rw [← Complex.sq_norm, Real.log_pow]
    ring
  rw [he]
  have hnorm : ContDiffAt ℝ n (fun s => Complex.normSq (f s)) t := by
    simp only [Complex.normSq_apply]
    have hr : ContDiffAt ℝ n (fun s => (f s).re) t :=
      Complex.reCLM.contDiff.contDiffAt.comp t hf
    have hi : ContDiffAt ℝ n (fun s => (f s).im) t :=
      Complex.imCLM.contDiff.contDiffAt.comp t hf
    exact (hr.mul hr).add (hi.mul hi)
  exact contDiffAt_const.mul (hnorm.log ((Complex.normSq_pos.mpr ht).ne'))

private theorem freeSectorLog_jet (a b : ℂ) (v : ℝ × ℝ) (t : ℝ)
    (ht : freeSectorLineJet a b v 0 t ≠ 0) :
    let F := freeSectorLineJet a b v
    let g := fun s : ℝ => Real.log ‖F 0 s‖
    let R := fun j s => F j s / F 0 s
    deriv g t = (R 1 t).re ∧
    iteratedDeriv 2 g t = (R 2 t - (R 1 t) ^ 2).re ∧
    iteratedDeriv 3 g t = (R 3 t - 3 * (R 2 t * R 1 t) + 2 * (R 1 t) ^ 3).re := by
  let F := freeSectorLineJet a b v
  let g := fun s : ℝ => Real.log ‖F 0 s‖
  let R := fun j s => F j s / F 0 s
  have hne : ∀ᶠ s in 𝓝 t, F 0 s ≠ 0 :=
    (hasDerivAt_freeSectorLineJet a b v 0 t).continuousAt.eventually_ne ht
  have hg (s : ℝ) (hs : F 0 s ≠ 0) : deriv g s = (R 1 s).re :=
    (hasDerivAt_log_norm (hasDerivAt_freeSectorLineJet a b v 0 s) hs).deriv
  have hR (j : ℕ) (s : ℝ) (hs : F 0 s ≠ 0) :
      HasDerivAt (R j) (R (j + 1) s - R j s * R 1 s) s := by
    convert (hasDerivAt_freeSectorLineJet a b v j s).div
      (hasDerivAt_freeSectorLineJet a b v 0 s) hs using 1
    dsimp [R, F] at hs ⊢
    field_simp [hs]
  have hg₂ (s : ℝ) (hs : F 0 s ≠ 0) :
      iteratedDeriv 2 g s = (R 2 s - (R 1 s) ^ 2).re := by
    have hn : ∀ᶠ u in 𝓝 s, F 0 u ≠ 0 :=
      (hasDerivAt_freeSectorLineJet a b v 0 s).continuousAt.eventually_ne hs
    have he : deriv g =ᶠ[𝓝 s] fun u => (R 1 u).re := hn.mono fun u hu => hg u hu
    have hd := ((hasDerivAt_realPart (hR 1 s hs)).congr_of_eventuallyEq he).deriv
    rw [show iteratedDeriv 2 g = deriv (iteratedDeriv 1 g) from iteratedDeriv_succ, iteratedDeriv_one]
    simpa only [pow_two, Nat.reduceAdd] using hd
  refine ⟨hg t ht, hg₂ t ht, ?_⟩
  have he : iteratedDeriv 2 g =ᶠ[𝓝 t] fun u => (R 2 u - R 1 u * R 1 u).re :=
    hne.mono fun u hu => by simpa only [pow_two] using hg₂ u hu
  rw [show iteratedDeriv 3 g = deriv (iteratedDeriv 2 g) from iteratedDeriv_succ]
  rw [((hasDerivAt_realPart ((hR 2 t ht).sub ((hR 1 t ht).mul (hR 1 t ht)))).congr_of_eventuallyEq he).deriv]
  congr 1
  ring

/-- The Taylor polynomial of the logarithmic symbol, read at parameter one
in direction v from the symbol coefficients at the cell center. -/
def freeSectorLogLinePolynomial (a b : ℂ) (v : ℝ × ℝ) : ℝ :=
  let F := freeSectorLineJet a b v
  let R := fun j => F j 0 / F 0 0
  Real.log ‖F 0 0‖ + (R 1).re + (R 2 - (R 1) ^ 2).re / 2

/-- The logarithmic symbol differs from its quadratic polynomial by at
most the inverse cube of the lower bound along the segment times the
cube of its length. -/
theorem freeSector_logLine_taylor_bound (a b : ℂ) (v : ℝ × ℝ) {A δ : ℝ}
    (hA : ‖a‖ + ‖b‖ ≤ A) (hδ : 0 < δ) (hδA : δ ≤ A)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, δ ≤ ‖freeSectorLineJet a b v 0 t‖) :
    |Real.log ‖freeSectorLineJet a b v 0 1‖ - freeSectorLogLinePolynomial a b v| ≤
      (A / δ) ^ 3 * ‖v‖ ^ 3 := by
  let F := freeSectorLineJet a b v
  let g := fun s : ℝ => Real.log ‖F 0 s‖
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F 0 t ≠ 0 :=
    norm_pos_iff.mp (hδ.trans_le (hF t ht))
  have hsmooth : ContDiff ℝ 3 (F 0) := by
    have hExp (x : ℝ) : ContDiff ℝ 3 (fun s : ℝ => Complex.exp ((s : ℂ) * ((x : ℂ) * Complex.I))) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    change ContDiff ℝ 3 (fun s => freeSectorLineJet a b v 0 s)
    simp only [freeSectorLineJet, ite_true, pow_zero, mul_one]
    exact (contDiff_const.add (contDiff_const.mul (hExp v.1))).add (contDiff_const.mul (hExp v.2))
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ 3 g t :=
    contDiffAt_log_norm hsmooth.contDiffAt (hne t ht)
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  obtain ⟨t, ht, hTaylor⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := g) (n := 2) (by norm_num : (0 : ℝ) ≠ 1)
    (hI ▸ (fun t ht => (hg t ht).contDiffWithinAt : ContDiffOn ℝ 3 g (Icc 0 1)))
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rw [← hI]
    exact uIoo_subset_uIcc_self ht
  have h0 (j : ℕ) (hj : j ≤ 3) :
      iteratedDerivWithin j g (uIcc 0 1) 0 = iteratedDeriv j g 0 := by
    rw [hI]
    apply iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    · exact (hg 0 ⟨le_rfl, zero_le_one⟩).of_le (by exact_mod_cast hj)
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨h₁, h₂, _⟩ := freeSectorLog_jet a b v 0 (hne 0 ⟨le_rfl, zero_le_one⟩)
  have hz : taylorWithinEval g 2 (uIcc 0 1) 0 1 = freeSectorLogLinePolynomial a b v := by
    rw [show 2 = 1 + 1 by decide, taylorWithinEval_succ, show 1 = 0 + 1 by decide,
      taylorWithinEval_succ]
    simp only [Nat.reduceAdd, h0 1 (by decide), h0 2 (by decide), iteratedDeriv_one]
    rw [h₁, h₂]
    simp [taylorWithinEval, taylorWithin, taylorCoeffWithin, freeSectorLogLinePolynomial, g, F, smul_eq_mul]
    ring
  rw [hz] at hTaylor
  change |g 1 - freeSectorLogLinePolynomial a b v| ≤ _
  rw [hTaylor]
  norm_num
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  let q := A / δ
  have hq₁ : 1 ≤ q := (le_div_iff₀ hδ).mpr (by simpa using hδA)
  let R := fun j => F j t / F 0 t
  have hR (j : ℕ) (hj : j ≠ 0) : ‖R j‖ ≤ q * ‖v‖ ^ j := by
    rw [show q * ‖v‖ ^ j = (A * ‖v‖ ^ j) / δ by dsimp [q]; ring, show R j = F j t / F 0 t from rfl,
      norm_div]
    exact div_le_div₀ (mul_nonneg (hδ.le.trans hδA) (pow_nonneg (norm_nonneg v) j))
      ((norm_freeSectorLineJet_le a b v j hj t).trans
        (mul_le_mul_of_nonneg_right hA (by positivity))) hδ (hF t ht')
  have hR₁ := hR 1 (by decide)
  have hR₂ := hR 2 (by decide)
  have hR₃ := hR 3 (by decide)
  simp only [pow_one] at hR₁
  have hjet := (freeSectorLog_jet a b v t (hne t ht')).2.2
  have h3 : |iteratedDeriv 3 g t| ≤ 6 * (q ^ 3 * ‖v‖ ^ 3) := by
    rw [hjet]
    calc
      _ ≤ ‖R 3 - 3 * (R 2 * R 1) + 2 * (R 1) ^ 3‖ := Complex.abs_re_le_norm _
      _ ≤ ‖R 3‖ + ‖3 * (R 2 * R 1)‖ + ‖2 * (R 1) ^ 3‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = ‖R 3‖ + 3 * (‖R 2‖ * ‖R 1‖) + 2 * ‖R 1‖ ^ 3 := by
        simp [norm_pow]
      _ ≤ q * ‖v‖ ^ 3 + 3 * (q * ‖v‖ ^ 2 * (q * ‖v‖)) + 2 * (q * ‖v‖) ^ 3 := by
        gcongr
      _ ≤ 6 * (q ^ 3 * ‖v‖ ^ 3) := by
        have hq₂ : q ≤ q ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) (show 0 ≤ q by linarith)]
        have hq₃ : q ^ 2 ≤ q ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq₁) (sq_nonneg q)]
        nlinarith [mul_le_mul_of_nonneg_right (hq₂.trans hq₃) (pow_nonneg (norm_nonneg v) 3),
          mul_le_mul_of_nonneg_right hq₃ (pow_nonneg (norm_nonneg v) 3)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by linarith)

end

end TiltedIsing.Impl.RG

end
