-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellDecay
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import all TiltedIsing.Impl.RG.ReferenceUVShellDecay
import Mathlib.Tactic

/-! # Antiperiodic images and pointwise decay for the absorbed torus shell -/

public section

open scoped ContDiff

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters

private theorem o4SpatialRetained_iff_irModes (L : ℝ) (hL : 0 < L) (N : ℕ)
    (k : ℤ × ℤ) :
    k ∈ referenceDensityRetainedModeSet L N ↔ k ∈ irModes (2*(2 : ℝ)^N) L := by
  let s : ℝ := (2 : ℝ)^N
  let p := adaptedMode L k
  let q := s⁻¹ • p
  have hs : 0 < s := by dsimp [s]; positivity
  have hS : 0 < 2*s := by positivity
  change honeycombShellCutoff q ≠ 0 ↔ _
  have hχ : honeycombShellCutoff q ≠ 0 ↔ momentumNorm q < 2 := by
    rw [honeycombShellCutoff, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le,
      ← sq_lt_sq₀ (momentumNorm_nonneg q) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 from Real.sq_sqrt (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hχ, show momentumNorm q = s⁻¹ * momentumNorm p from
    momentumNorm_scale p s⁻¹ (inv_pos.mpr hs), inv_mul_eq_div, div_lt_iff₀ hs]
  change planeNorm (adaptedMode L k) < 2*s ↔ _
  constructor
  · intro hk
    by_contra h
    exact (not_le_of_gt hk) (le_planeNorm_of_not_mem_irModes hS hL h)
  · classical
    intro hk
    exact (Finset.mem_filter.mp hk).2

/-- The actual absorbed torus line is the signed antiperiodic
periodization of its planar inverse Fourier transform. -/
theorem o4SpatialAbsorbedShell_eq_reflected_image (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (chirality : Bool) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (x : ℝ × ℝ) :
    o4SpatialWeightedShellKernel L hL N h chirality (o4SpatialAbsorptionFactor h z) x =
      ∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
        shellInverseFourierInterpolation (o4SpatialAbsorbedSymbol h chirality z)
          (-(x + (L*(k.1 : ℝ), L*(k.2 : ℝ)))) := by
  classical
  let b : ℝ := 2*(2 : ℝ)^N
  let m := o4SpatialAbsorbedSymbol h chirality z
  let s : ℝ := (2 : ℝ)^(-h)
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨_,_,_,_,H⟩ := o4SpatialAbsorbedSymbol_zero_jets
  have hm : ContDiff ℝ ∞ m := by
    have he : m = fun q => (s : ℂ) * o4SpatialAbsorbedSymbol 0 chirality z (s • q) := by
      funext q
      simpa only [s, m, Complex.ofReal_zpow] using o4SpatialAbsorbedSymbol_rescale h chirality z q
    rw [he]
    exact contDiff_const.mul ((H z hz chirality).1.comp (by fun_prop))
  have hzero (q : ℝ × ℝ) (hq : b ≤ planeNorm q) : m q = 0 := by
    have hsq : 2 ≤ momentumNorm (s • q) := by
      change 2 ≤ momentumNorm (s*q.1,s*q.2)
      rw [momentumNorm_scale _ _ hs]
      have hb : 1 ≤ s * (2 : ℝ)^N := by
        change 1 ≤ (2 : ℝ)^(-h) * (2 : ℝ)^N
        rw [← zpow_natCast (2 : ℝ) N, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        exact one_le_zpow₀ (by norm_num) (by omega)
      change b ≤ momentumNorm q at hq
      calc
        (2 : ℝ) ≤ 2 * (s * (2 : ℝ)^N) := by linarith
        _ = s*b := by dsimp only [b]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq hs.le
    change o4SpatialAbsorbedSymbol h chirality z q = 0
    rw [o4SpatialAbsorbedSymbol_rescale]
    change _ * o4SpatialAbsorbedSymbol 0 chirality z (s • q) = _
    rw [o4SpatialAbsorbedSymbol, referenceDensityShellProfilePropagator,
      referenceDensityShellProfileCutoff_zero_above _ hsq]
    simp
  have H := irModeSum_eq_image (c0 := b) (by dsimp [b]; positivity) m hm hzero hL (-x)
  let e : ReferenceDensityRetainedMode L hL N ≃ {k // k ∈ irModes b L} :=
    Equiv.subtypeEquiv (Equiv.refl (ℤ × ℤ)) (o4SpatialRetained_iff_irModes L hL N)
  unfold o4SpatialWeightedShellKernel
  rw [← e.symm.sum_comp]
  have he (k : {k // k ∈ irModes b L}) :
      Complex.exp (referenceDensityTorusRawFourierPhase L (e.symm k).1 x) *
          (referenceDensityShellPropagator L h chirality (e.symm k).1 *
            o4SpatialAbsorptionFactor h z (referenceDensityShellMomentum L (e.symm k).1)) =
        m (adaptedMode L k.1) *
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L k.1) (-x) : ℂ)) := by
    change Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) * m (adaptedMode L k.1) = _
    rw [mul_comm]
    congr 2
    unfold referenceDensityTorusRawFourierPhase momentumPairing
    change -Complex.I * ((adaptedMode L k.1).1*x.1 + (adaptedMode L k.1).2*x.2 : ℝ) =
      Complex.I * ((adaptedMode L k.1).1*(-x).1 + (adaptedMode L k.1).2*(-x).2 : ℝ)
    simp only [Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  simp_rw [he]
  rw [← Finset.sum_attach, Finset.attach_eq_univ] at H
  push_cast at H
  rw [H]
  apply tsum_congr
  intro k
  rw [neg_add, ← sub_eq_add_neg]
  rfl

/-- Central-cell decay with a uniform rate and prefactor on the
scalar half-disc. The lower period guard is in units of the shell. -/
theorem o4SpatialAbsorbedShell_decay (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (chirality : Bool) (z : ℂ),
        h ≤ N → ‖z‖ ≤ 1/2 → cstar ≤ L * (2 : ℝ)^h →
        ∀ x : ℝ × ℝ, ‖x‖ ≤ L/2 →
        ‖o4SpatialWeightedShellKernel L hL N h chirality (o4SpatialAbsorptionFactor h z) x‖ ≤
          C * (2 : ℝ)^h * Real.exp (-c * Real.sqrt ((2 : ℝ)^h * ‖x‖)) := by
  obtain ⟨A,a,hA,ha,H⟩ := o4SpatialAbsorbedSymbol_inverse_fourier_decay
  let σ := cstar/8
  have hσ : 0 < σ := by dsimp [σ]; positivity
  obtain ⟨K,hK,hSum⟩ := infrared_exp_sqrt_lattice_sum (a/2) σ (by positivity) hσ
  obtain ⟨hSummable,hMass⟩ := hSum σ hσ le_rfl
  refine ⟨A*(K/σ^2),a/2,by positivity,by positivity,?_⟩
  intro L hL N h w z hh hz hstop x hx
  rw [o4SpatialAbsorbedShell_eq_reflected_image L hL N h hh w z hz x]
  let s : ℝ := (2 : ℝ)^h
  have hs : 0 < s := by dsimp [s]; positivity
  let E := A*s*Real.exp (-(a/2)*Real.sqrt (s*‖x‖))
  let G (k : ℤ × ℤ) := Real.exp (-(a/2)*Real.sqrt (σ*momentumNorm (k.1,k.2)))
  let F (k : ℤ × ℤ) := referenceDensityTorusImageSign k *
    shellInverseFourierInterpolation (o4SpatialAbsorbedSymbol h w z)
      (-(x + (L*(k.1 : ℝ),L*(k.2 : ℝ))))
  have hbound (k : ℤ × ℤ) : ‖F k‖ ≤ E*G k := by
    let u := x + (L*(k.1 : ℝ),L*(k.2 : ℝ))
    obtain ⟨hmin,himage⟩ := referenceUV_central_image_distances L hL x hx k
    have hα := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmin hs.le)
    have hβ : Real.sqrt (σ*momentumNorm (k.1,k.2)) ≤ Real.sqrt (s*‖u‖) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ (L*s/4)*momentumNorm (k.1,k.2) := by
          apply mul_le_mul_of_nonneg_right _ (momentumNorm_nonneg _)
          change cstar/8 ≤ L*s/4
          linarith [show cstar ≤ L*s from hstop]
        _ = s*(L/4*momentumNorm (k.1,k.2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left himage hs.le
    have hsign : ‖referenceDensityTorusImageSign k‖ = 1 := by
      unfold referenceDensityTorusImageSign
      split_ifs <;> simp
    change ‖referenceDensityTorusImageSign k *
      shellInverseFourierInterpolation (o4SpatialAbsorbedSymbol h w z) (-u)‖ ≤ _
    rw [norm_mul, hsign, one_mul]
    refine (H z hz h w (-u)).trans ?_
    rw [norm_neg]
    change (A*s)*Real.exp (-a*Real.sqrt (s*‖u‖)) ≤
      ((A*s)*Real.exp (-(a/2)*Real.sqrt (s*‖x‖))) *
        Real.exp (-(a/2)*Real.sqrt (σ*momentumNorm (k.1,k.2)))
    rw [mul_assoc (A*s), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hα ha.le, mul_le_mul_of_nonneg_left hβ ha.le]
  have hmajor : Summable (fun k => E*G k) := hSummable.mul_left E
  have hnorm : Summable (fun k => ‖F k‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  change ‖∑' k, F k‖ ≤ _
  calc
    _ ≤ ∑' k, ‖F k‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, E*G k := hnorm.tsum_le_tsum hbound hmajor
    _ = E * ∑' k, G k := tsum_mul_left
    _ ≤ E * (K/σ^2) := mul_le_mul_of_nonneg_left hMass (by dsimp [E]; positivity)
    _ = _ := by dsimp only [E,s]; ring

end TiltedIsing.Impl.RG
