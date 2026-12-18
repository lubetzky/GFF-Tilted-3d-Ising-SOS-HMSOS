-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledStopping
import all TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticBounds
import TiltedIsing.Impl.Transfer.WitnessLastModeWaveFunction
import Mathlib.Tactic

/-! # Uniform bounds on the restored bare quadratic coefficients -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter Dimers
open scoped Topology

set_option backward.isDefEq.respectTransparency false in
/-- The actual sampled bare coefficients are bounded on every twist and
bounded away from zero at a separated twist. The constants use the
uniform dispersion bounds and the same normalization as the sampled
stop (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem lastMode_sampledBare_bounds_of_uniformDispersion
    (H lo S c A B : ℝ) (hH : 0 < H) (hlo : 0 < lo)
    (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ g K : ℝ, 0 < g ∧ 0 ≤ K ∧ ∃ N₀ : ℕ,
      ∀ (D : AdaptedInfraredCutoffData) (history : SourceCriticalHistory),
      D.shell.dStar.val ≤ S →
      (∀ (ν : Fin 2) (q : ℝ × ℝ),
        c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
        ‖D.shell.differential ν‖ ≤ B ∧
        ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤ A * momentumNorm q ^ 2) →
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
      (∀ j, 0 < R.Z j) → (∀ j, |R.z (j + 1)| ≤ 1 / 4) →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (M : LastModeMovingCoordinates T y),
      rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      lo ≤ (T.scale : ℝ) * infraredScale D.shell (M.J + 1) →
      ∀ ν : Fin 2,
        IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (D.shell.p ν)) (M.mode ν) →
        ‖M.q ν‖ = dist (M.mode ν) (rgFourierProjection (D.shell.p ν)) →
        let L := linearDispersion D.shell ν (M.q ν)
        let a := (T.scale : ℂ) * (L + (localDispersion D.shell ν (M.q ν) - L) / (R.Z M.J : ℂ))
        ‖a‖ ≤ K ∧
          (Real.pi / (2 * H * T.scale) ≤ dist (M.mode ν) (rgFourierProjection (D.shell.p ν)) →
            g ≤ ‖a‖) := by
  let b := (2 * Real.pi) * H
  let E := Real.sqrt (S / lo) + 2
  let g := c * (Real.pi / (2 * H)) / 2
  have hg : 0 < g := by dsimp [g]; positivity
  have hsmall : ∀ᶠ n : ℕ in atTop,
      (2 * A * b ^ 2 * E) * (n : ℝ) ^ (-(1 - (1 / 2 : ℝ))) < g := by
    have ht : Tendsto (fun x : ℝ => (2 * A * b ^ 2 * E) * x ^ (-(1 - (1 / 2 : ℝ))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (show 0 < 1 - (1 / 2 : ℝ) by norm_num)).const_mul (2 * A * b ^ 2 * E)
    exact (ht.comp tendsto_natCast_atTop_atTop).eventually_lt_const hg
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsmall
  refine ⟨g, B * b + g, hg, by dsimp [b]; positivity, N₀, ?_⟩
  intro D history hS' hdisp R hZ hz T y M hshape hN hstop ν hnear hq L a
  let N : ℝ := T.scale
  have hN₁ : 1 ≤ N := by
    change (1 : ℝ) ≤ ((T.scale : ℕ) : ℝ)
    exact_mod_cast (Nat.succ_le_iff.mpr T.scale.pos)
  have hNp : 0 < N := zero_lt_one.trans_le hN₁
  let Q : FiniteTorusPrescribedHistory :=
    { nu := fun _ _ => 0
      z := fun j => R.z j
      lambda := fun j => history.lambda j
      Z := fun j => R.Z j
      fieldScale := fun j => Real.sqrt (R.Z j / R.Z (j + 1))
      Z_zero := by exact_mod_cast R.Z_zero
      Z_ne_zero := fun j => Complex.ofReal_ne_zero.mpr (hZ j).ne'
      z_recursion := fun j => by exact_mod_cast (R.step j).2
      fieldScale_sq := fun j => by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (hZ j).le (hZ (j + 1)).le),
          ← Complex.ofReal_mul, div_mul_cancel₀ _ (hZ (j + 1)).ne'] }
  have hstop' : lo ≤ N * (D.shell.dStar.val / 2 ^ M.J) := by
    refine hstop.trans (mul_le_mul_of_nonneg_left ?_ hNp.le)
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
  have hinv := witnessLastMode_waveFunction_bound_of_ratio Q M.J N D.shell.dStar.val lo hN₁ hlo hstop'
    (fun j _ => by simpa only [Q, Complex.norm_real, Real.norm_eq_abs] using hz j)
  have hInv : ‖(R.Z M.J : ℂ)⁻¹‖ ≤ E * N ^ (1 / 2 : ℝ) := by
    have hsqrt : 1 ≤ N ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow]; exact Real.one_le_sqrt.mpr hN₁
    have hconst : Real.sqrt (D.shell.dStar.val / lo) ≤ Real.sqrt (S / lo) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hS' hlo.le)
    have htri := norm_add_le ((R.Z M.J : ℂ)⁻¹ - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    exact htri.trans (by
      have h := mul_le_mul_of_nonneg_right (add_le_add_right hconst 1)
        (Real.rpow_nonneg hNp.le (1 / 2 : ℝ))
      dsimp only [Q] at hinv
      dsimp only [E]
      linarith only [hinv, h, hsqrt])
  have hshape' := (rgKasteleynModeTorus_shapeNorm T).trans_le hshape
  obtain ⟨k, hk, hdist⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
    hshape' (rgKasteleynModeShift T y) (rgFourierProjection (D.shell.p ν))
  have hq' : ‖M.q ν‖ ≤ b / N := by
    rw [hq]
    change dist k (rgFourierProjection (D.shell.p ν)) ≤ (2 * Real.pi) * (H / N) at hdist
    exact (hnear.2 k hk).trans (by simpa only [b, mul_div_assoc] using hdist)
  let e := localDispersion D.shell ν (M.q ν) - L
  let l := (T.scale : ℂ) * L
  have hR : ‖e‖ ≤ (2 * A) * ‖M.q ν‖ ^ 2 := by
    refine (hdisp ν (M.q ν)).2.2.trans ?_
    calc
      _ ≤ A * (Real.sqrt 2 * ‖M.q ν‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (momentumNorm_nonneg _)
          (momentumNorm_le_sqrt_two_mul_productNorm _ ) 2) hA
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have ha : ‖a - l‖ ≤ g := by
    rw [show a - l = (T.scale : ℂ) * (e * (R.Z M.J : ℂ)⁻¹) by
      dsimp only [a, l, e]; rw [div_eq_mul_inv, mul_add, add_sub_cancel_left]]
    rw [norm_mul, Complex.norm_natCast]
    have h := scaledRemainder_bound hNp (norm_nonneg _) (show 0 ≤ 2 * A by positivity)
      hq' (R := e) hR (z := ((R.Z M.J : ℂ)⁻¹ + 1)⁻¹) (by
        rw [inv_inv, add_sub_cancel_right]; exact hInv)
    rw [inv_inv, add_sub_cancel_right] at h
    exact h.trans (hN₀ T.scale hN).le
  have hl : ‖l‖ ≤ B * b := by
    rw [show ‖l‖ = N * ‖L‖ by simp [l, N]]
    calc
      _ ≤ N * (B * (b / N)) := by
        refine mul_le_mul_of_nonneg_left (((D.shell.differential ν).le_opNorm _).trans ?_) hNp.le
        exact mul_le_mul (hdisp ν (M.q ν)).2.1 hq' (norm_nonneg _) hB
      _ = _ := by field_simp
  constructor
  · have h := norm_add_le (a - l) l
    rw [sub_add_cancel] at h
    linarith only [h, ha, hl]
  · intro hgap
    have hll : 2 * g ≤ ‖l‖ := by
      rw [show ‖l‖ = N * ‖L‖ by simp [l, N]]
      calc
        _ = N * (c * (Real.pi / (2 * H * N))) := by dsimp only [g]; field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hNp.le
          refine (mul_le_mul_of_nonneg_left (hgap.trans ?_) hc.le).trans (hdisp ν (M.q ν)).1
          rw [← hq]
          exact momentumProductNorm_le _
    have h := norm_sub_le a (a - l)
    rw [sub_sub_cancel] at h
    linarith only [h, hll, ha]

end TiltedIsing.Impl.Transfer
