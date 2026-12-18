-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyExternalUniform
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalProfiles
public import TiltedIsing.Impl.RG.FirstParametersProfile
import TiltedIsing.Impl.RG.InfraredTorusSymbolFourier
import Mathlib.Tactic

/-! # Nonzero exterior columns on the common cutoff plateau -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

private noncomputable def exteriorPhase (p : ℝ × ℝ) (x : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * (momentumPairing p (x.1, x.2) : ℂ))

private theorem exteriorPhase_add (p : ℝ × ℝ) (x y : ℤ × ℤ) :
    exteriorPhase p (x + y) = exteriorPhase p x * exteriorPhase p y := by
  unfold exteriorPhase
  rw [← Complex.exp_add]
  congr 1
  simp only [momentumPairing, Prod.fst_add, Prod.snd_add, Int.cast_add]
  push_cast
  ring

private theorem exteriorPhase_norm (p : ℝ × ℝ) (x : ℤ × ℤ) :
    ‖exteriorPhase p x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem exterior_nonzero_shift {x s : ℝ}
    (hx : -Real.pi < x) (hx' : x + s ≤ Real.pi) (hs : 0 < s) :
    Complex.exp (Complex.I * (x + s : ℝ)) ≠ Complex.exp (Complex.I * (x : ℂ)) := by
  intro he
  have he' := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (x := Complex.I * ((x + s : ℝ) : ℂ)) (y := Complex.I * (x : ℂ))
    (by simp; linarith) (by simpa using hx') (by simpa using hx) (by simp; linarith) he
  have hi := congrArg Complex.im he'
  simp at hi
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary exterior row and every restriction to a nonempty set
of directions have at least one nonzero lattice entry. Fourier inversion
on the cutoff plateau tests the constant and the two independent
coordinate phases. Step 1 of the proof of Proposition 5.12 [`st:first-external`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgExternalKernelFamily_nonzero_of_separation
    (w : LiquidHoneycombWeights) (ζ : FirstParametersProfile) {d : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hsmall : d < firstIntegrationBoundaryScale w)
    (hsep : 3 * d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (j : FirstTreeExternalKernelType) (hj : j ≠ some ∅) :
    ∃ x, firstStepFamilyExternalKernelFamily w
      (firstIntegrationExternalKernel w ζ.toFun d 0) j x ≠ 0 := by
  let f := firstIntegrationExternalKernel w ζ.toFun d 0
  let m := firstIntegrationExternalCutoffSymbol w ζ.toFun d
  have hζ := ζ.gevrey.1.continuous
  have hm : Continuous m := by
    unfold m firstIntegrationExternalCutoffSymbol firstIntegrationRescaledSymbol
    simp only [pow_zero, one_mul]
    exact (hζ.comp ((continuous_id.sub continuous_const).const_smul (d⁻¹ : ℝ))).add
      (hζ.comp ((continuous_id.sub continuous_const).const_smul (d⁻¹ : ℝ)))
  have hf' (x : ℤ × ℤ) : f x = shellInverseFourierInterpolation m (x.1, x.2) := by
    simp [f, m, firstIntegrationExternalKernel]
  have hzero : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart m x = 0 := by
    rintro x ⟨i, hi⟩
    apply firstStepFamily_external_zero_boundary w ζ.support hd hsmall
    change Real.pi ≤ ‖(2 * Real.pi * x 0, 2 * Real.pi * x 1)‖
    have hscale : Real.pi ≤ |2 * Real.pi * x i| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      linarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * Real.pi by positivity)]
    have hi' : i = 0 ∨ i = 1 := by omega
    let k : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
    rcases hi' with rfl | rfl
    · have h : Real.pi ≤ ‖k.1‖ := by rw [Real.norm_eq_abs]; exact hscale
      exact h.trans (norm_fst_le k)
    · have h : Real.pi ≤ ‖k.2‖ := by rw [Real.norm_eq_abs]; exact hscale
      exact h.trans (norm_snd_le k)
  have hs : Summable f := by
    obtain ⟨_, a, _, ha, hbound⟩ := firstIntegrationExternalKernel_bounds_uniform ζ.gevrey ζ.support
    have hsum := (hbound w d hd hd₁ 0 0 (by positivity)).2.1
    exact Summable.of_norm (by simpa [f, firstIntegrationSpatialWeight] using hsum)
  have hF (p : ℝ × ℝ) (hp : ‖p‖ ≤ Real.pi) :
      (∑' z : ℤ × ℤ, f z * exteriorPhase p (-z)) = m p := by
    have hz (z : ℤ × ℤ) : exteriorPhase p (-z) =
        Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ)) := by
      unfold exteriorPhase
      congr 1
      simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, momentumPairing]
      push_cast
      ring
    simp_rw [hz, hf']
    exact infraredSymbol_lattice_fourier m hm hzero (hs.congr hf')
      p ⟨(norm_fst_le p).trans hp, (norm_snd_le p).trans hp⟩
  let p := liquidRootPlus w
  have hpn : ‖p‖ + 2 * d < Real.pi := by
    change ‖liquidRootPlus w‖ + 2 * d < Real.pi
    rw [(firstIntegration_liquidRoot_norm w).1]
    unfold firstIntegrationBoundaryScale at hsmall
    linarith
  have hball (k : ℝ × ℝ) (hk : ‖k - p‖ ≤ d) : ‖k‖ ≤ Real.pi := by
    have htri := norm_add_le (k - p) p
    rw [sub_add_cancel] at htri
    linarith
  have hplateau (k : ℝ × ℝ) (hk : ‖k - p‖ ≤ d) : m k = 1 := by
    have hplus : ‖d⁻¹ • (k - p)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
      exact (inv_mul_le_iff₀ hd).mpr (by simpa using hk)
    have hminus : ζ.toFun (d⁻¹ • (k - liquidRootMinus w)) = 0 := by
      by_contra hn
      have hh : ‖d⁻¹ • (k - liquidRootMinus w)‖ ≤ 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using ζ.support hn
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le)] at hh
      have htri := norm_add_le (p - k) (k - liquidRootMinus w)
      rw [sub_add_sub_cancel, norm_sub_rev p k] at htri
      have hbound := htri.trans (add_le_add hk ((inv_mul_le_iff₀ hd).mp hh))
      change ‖liquidRootPlus w - liquidRootMinus w‖ ≤ d + d * 2 at hbound
      linarith
    simp [m, firstIntegrationExternalCutoffSymbol, firstIntegrationRescaledSymbol, p, hminus,
      ζ.plateau _ hplus]
  by_contra! hall
  cases j with
  | none =>
    have hp := hF p (hball p (by simp [hd.le]))
    have hf0 (z : ℤ × ℤ) : f z = 0 := hall z
    simp only [hf0, zero_mul, tsum_zero, hplateau p (by simp [hd.le])] at hp
    exact zero_ne_one hp
  | some R =>
    let offset : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]
    let coeff (r : Fin 3) : ℂ := if r.rev ∈ R then (fatPatternSymbolWeight w r : ℂ) else 0
    have hrow (z : ℤ × ℤ) : (∑ r, coeff r * f (z + offset r)) = 0 := by
      have he (r : Fin 3) :
          (if r ∈ R then ((![w.c, w.b, w.a] r : ℝ) : ℂ) *
            f (fatPatternSymbolNeighbor z r.rev) else 0) =
            coeff r.rev * f (z + offset r.rev) := by
        fin_cases r <;> simp [Fin.rev, coeff, offset, fatPatternSymbolWeight,
          fatPatternSymbolNeighbor, show (0, 0) = (0 : ℤ × ℤ) from rfl]
      have heq := Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin 3))
        (fun r => if r ∈ R then ((![w.c, w.b, w.a] r : ℝ) : ℂ) *
          f (fatPatternSymbolNeighbor z r.rev) else 0)
        (fun r => coeff r * f (z + offset r)) he
      exact heq.symm.trans (hall z)
    have hshift (k : ℝ × ℝ) (q : ℤ × ℤ) (hk : ‖k‖ ≤ Real.pi) :
        (∑' z : ℤ × ℤ, f (z + q) * exteriorPhase k (-z)) =
          exteriorPhase k q * m k := by
      calc
        _ = ∑' z : ℤ × ℤ,
            exteriorPhase k q * (f (z + q) * exteriorPhase k (-(z + q))) := by
          apply tsum_congr
          intro z
          rw [← mul_assoc, mul_comm (exteriorPhase k q), mul_assoc, ← exteriorPhase_add]
          congr 2
          abel
        _ = _ := by
          rw [tsum_mul_left]
          have he := (Equiv.addRight q).tsum_eq (fun z => f z * exteriorPhase k (-z))
          change (∑' z : ℤ × ℤ, f (z + q) * exteriorPhase k (-(z + q))) = _ at he
          rw [he, hF k hk]
    have hpoly (k : ℝ × ℝ) (hk : ‖k - p‖ ≤ d) : (∑ r, coeff r * exteriorPhase k (offset r)) = 0 := by
      have hsum (r : Fin 3) : Summable (fun z : ℤ × ℤ =>
          coeff r * (f (z + offset r) * exteriorPhase k (-z))) := by
        apply Summable.mul_left
        apply Summable.of_norm
        have h := hs.norm.comp_injective (show Function.Injective
          (fun z : ℤ × ℤ => z + offset r) from fun _ _ he => add_right_cancel he)
        change Summable (fun z : ℤ × ℤ => ‖f (z + offset r)‖) at h
        simpa only [norm_mul, exteriorPhase_norm, mul_one] using h
      have he : (∑' z : ℤ × ℤ, ∑ r, coeff r * (f (z + offset r) * exteriorPhase k (-z))) = 0 := by
        simp only [← mul_assoc, ← Finset.sum_mul, hrow, zero_mul, tsum_zero]
      rw [Summable.tsum_finsetSum (fun r _ => hsum r)] at he
      simpa only [tsum_mul_left, hshift k _ (hball k hk), hplateau k hk, mul_one] using he
    have hlin (k : ℝ × ℝ) (hk : ‖k - p‖ ≤ d) :
        coeff 0 + coeff 1 * Complex.exp (Complex.I * (k.1 : ℂ)) +
          coeff 2 * Complex.exp (Complex.I * (k.2 : ℂ)) = 0 := by
      simpa [Fin.sum_univ_three, offset, exteriorPhase, momentumPairing] using hpoly k hk
    let k₁ := p + (d, 0)
    let k₂ := p + (0, d)
    have hdist₁ : ‖k₁ - p‖ ≤ d := by simp [k₁, Prod.norm_def, abs_of_pos hd, hd.le]
    have hdist₂ : ‖k₂ - p‖ ≤ d := by simp [k₂, Prod.norm_def, abs_of_pos hd, hd.le]
    have hp₀ : ‖p - p‖ ≤ d := by simpa using hd.le
    have hpos₁ : -Real.pi < p.1 := by
      have h := norm_fst_le p
      change |p.1| ≤ ‖p‖ at h
      linarith [neg_abs_le p.1]
    have hpos₂ : -Real.pi < p.2 := by
      have h := norm_snd_le p
      change |p.2| ≤ ‖p‖ at h
      linarith [neg_abs_le p.2]
    have hupper₁ : p.1 + d ≤ Real.pi :=
      (le_abs_self _).trans ((norm_fst_le k₁).trans (hball k₁ hdist₁))
    have hupper₂ : p.2 + d ≤ Real.pi :=
      (le_abs_self _).trans ((norm_snd_le k₂).trans (hball k₂ hdist₂))
    have hchange₁ := exterior_nonzero_shift hpos₁ hupper₁ hd
    have hchange₂ := exterior_nonzero_shift hpos₂ hupper₂ hd
    have hc₁ : coeff 1 = 0 := by
      have he := congrArg₂ (· - ·) (hlin k₁ hdist₁) (hlin p hp₀)
      simp only [k₁, Prod.fst_add, Prod.snd_add, add_zero] at he
      have he' : coeff 1 * (Complex.exp (Complex.I * ((p.1 + d : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (p.1 : ℂ))) = 0 := by
        linear_combination (norm := ring) he
      exact (mul_eq_zero.mp he').resolve_right (sub_ne_zero.mpr hchange₁)
    have hc₂ : coeff 2 = 0 := by
      have he := congrArg₂ (· - ·) (hlin k₂ hdist₂) (hlin p hp₀)
      simp only [k₂, Prod.fst_add, Prod.snd_add, add_zero] at he
      have he' : coeff 2 * (Complex.exp (Complex.I * ((p.2 + d : ℝ) : ℂ)) -
          Complex.exp (Complex.I * (p.2 : ℂ))) = 0 := by
        linear_combination (norm := ring) he
      exact (mul_eq_zero.mp he').resolve_right (sub_ne_zero.mpr hchange₂)
    have hc₀ : coeff 0 = 0 := by simpa [hc₁, hc₂] using hlin p hp₀
    have hr : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun he => hj (congrArg some he))
    obtain ⟨r, hr⟩ := hr
    have he : coeff r.rev ≠ 0 := by
      simp only [coeff, Fin.rev_rev, hr, ite_true, Complex.ofReal_ne_zero]
      fin_cases r <;> simp [fatPatternSymbolWeight, Fin.rev, w.a_pos.ne', w.b_pos.ne', w.c_pos.ne']
    exact he (by fin_cases r <;> first | exact hc₂ | exact hc₁ | exact hc₀)

end TiltedIsing.Impl.RG
