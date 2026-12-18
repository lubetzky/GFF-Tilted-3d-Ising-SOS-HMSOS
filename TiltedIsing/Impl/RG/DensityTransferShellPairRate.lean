-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferShellPairLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleGram
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus

/-! # Decay of the two-line plane contribution -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory Set GMT20Parameters TiltedIsing.Impl.RG

/-- The two-line planar loop spends the full lag exponent when the
receiving line is on the deeper shell. The bound is uniform in the
periodic transfer and in the two ratios on the half disc. -/
theorem norm_nativeReceivingShellPair_plane_le
    (D : AdaptedInfraredCutoffData) (g : ℂ) {j k : ℕ} (hkj : k ≤ j)
    (u v : ℤˣ) (p : ℝ × ℝ)
    (hj : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (hk : ‖nativeStepRatio D g k‖ ≤ 1 / 2) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let G := P.shellMultiplier c j (nativeStepRatio D g j) u
    let H := P.shellMultiplier c k (nativeStepRatio D g k) v
    ‖((((2 * Real.pi : ℝ) : ℂ)^2)⁻¹) *
        ∫ x : Fin 1 → ℝ × ℝ, G (x 0) * H (x 0 + p)‖ ≤
      (576 / (P.sqrtDisc^2 * (2 * Real.pi)^2)) * ((2 : ℝ)^(j-k))⁻¹ := by
  intro c P G H
  have hc : 0 < c := by
    unfold c packet7InitialRadius
    exact div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  let r := c / (2 : ℝ)^j
  have hr : 0 < r := div_pos hc (by positivity)
  let box : Set (Fin 1 → ℝ × ℝ) := univ.pi fun _ => Icc (-r) r ×ˢ Icc (-r) r
  let f (x : Fin 1 → ℝ × ℝ) := G (x 0) * H (x 0 + p)
  have hBoxVol : volume box = ENNReal.ofReal (2*r)^2 := by
    rw [show box = univ.pi (fun _ : Fin 1 => Icc (-r) r ×ˢ Icc (-r) r) from rfl,
      volume_pi_pi, Fin.prod_univ_one, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [show r - -r = 2*r by ring, pow_two]
  have hZero (x : Fin 1 → ℝ × ℝ) (hx : x ∉ box) : f x = 0 := by
    have hx' : r ≤ planeNorm (x 0) := by
      by_contra! h
      apply hx
      intro i _
      rw [Fin.eq_zero i, mem_prod, mem_Icc, mem_Icc]
      exact ⟨abs_le.mp ((abs_fst_le_planeNorm _).trans h.le),
        abs_le.mp ((abs_snd_le_planeNorm _).trans h.le)⟩
    have ht : c ≤ planeNorm ((2 : ℝ)^j • x 0) := by
      rw [planeNorm_smul, abs_of_pos (by positivity : 0 < (2 : ℝ)^j), mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mp hx'
    dsimp only [f, G]
    rw [P.shellMultiplier_scale c j, P.shellMultiplier_eq_zero_of_le c hc 0 _ _ ht, mul_zero, zero_mul]
  let A (h : ℕ) : ℝ := 12 * 2^h / (P.sqrtDisc * c)
  have hA (h : ℕ) : 0 ≤ A h := by dsimp [A]; positivity [P.sqrtDisc_pos]
  have hV : volume box < ⊤ := by
    rw [hBoxVol, pow_two]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hF : ‖∫ x, f x‖ ≤ (A j * A k) * (2*r)^2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
    have h := norm_setIntegral_le_of_norm_le_const (f := f) (C := A j * A k) hV (fun x _ => by
      rw [show f x = G (x 0) * H (x 0 + p) from rfl, norm_mul]
      exact mul_le_mul (P.norm_shellMultiplier_le_scale c hc j hj u _)
        (P.norm_shellMultiplier_le_scale c hc k hk v _) (norm_nonneg _) (hA j))
    simpa [Measure.real, hBoxVol, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le] using h
  have hZ : 0 < P.sqrtDisc := P.sqrtDisc_pos
  change ‖_ * ∫ x, f x‖ ≤ _
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  refine (mul_le_mul_of_nonneg_left hF (by positivity)).trans_eq ?_
  have hPow : (2 : ℝ)^j = (2 : ℝ)^k * (2 : ℝ)^(j-k) := by
    rw [← pow_add, Nat.add_sub_of_le hkj]
  dsimp only [A, r]
  rw [hPow]
  field_simp <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
