-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBandDecay
public import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussianImages
import TiltedIsing.Impl.RG.ReferencePlanarLineValues
import Mathlib.Tactic

/-! # Common line majorant at a fixed transported cutoff

The signed BBF term uses the same integrable envelope on tree lines
of either kind. The constants are uniform over the Gaussian width
interval and over real periods, at the chosen upper scale.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The C.3 band and the periodic Gaussian have one even, bounded,
integrable majorant on the cell. -/
theorem nativeUVC3Top_lineMajorant_on_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (M : ℕ) :
    ∃ G : ℝ × ℝ → ℝ≥0∞, Measurable G ∧ (∫⁻ y, G y) ≠ ⊤ ∧
      (∀ y, G (-y) = G y) ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ 1 ≤ B ∧ (∀ y, G y ≤ B) ∧
      ∀ (w : ℝ) (haw : a ≤ w), w ≤ b →
      ∀ (L : ℝ) (hL : 0 < L), max 1 b ≤ L →
      ∀ (t : NativeUVC3TopDilation) (h : ℕ), h ≤ M →
      (∀ ω x, ‖x‖ ≤ L/2 → ‖nativeUVC3TopSpatialBand L hL t h M ω x‖ₑ ≤ G x) ∧
      (∀ x, ‖x‖ ≤ L/2 → ‖referencePlanar_widthPeriodicLift w L x‖ₑ ≤ G x) := by
  obtain ⟨C,d,hC,hd,HC⟩ := nativeUVC3TopSpatialBand_cellDecay
  obtain ⟨D,hD,e,he,HD⟩ := nativeUVTorusPotential_cellDecay_on_interval ha hab
  let c := min d e
  have hc : 0 < c := lt_min hd he
  obtain ⟨Q, hQ, HQ⟩ := referencePlanar_exp_neg_sqrt_le c hc
  let A := Q*(1+C*(2 : ℝ)^M+D)
  have hA : 0 ≤ A := by unfold A; positivity
  let F (x : ℝ × ℝ) := (1+‖x‖)^(-3 : ℝ)
  let G (x : ℝ × ℝ) := ENNReal.ofReal (A*F x)
  have hF : Measurable F := (measurable_const.add continuous_norm.measurable).pow_const _
  have hG : G = (fun x => ENNReal.ofReal A * ENNReal.ofReal (F x)) := by
    funext x
    exact ENNReal.ofReal_mul hA
  refine ⟨G, (measurable_const.mul hF).ennreal_ofReal, ?_,
    fun y => by simp [G,F,norm_neg], ENNReal.ofReal (max 1 A), ENNReal.ofReal_ne_top, ?_, ?_, ?_⟩
  · rw [hG, lintegral_const_mul _ hF.ennreal_ofReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top referencePlanar_decayProfile_lintegral_ne_top
  · simp
  · intro y
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_of_le_one_right hA ?_).trans (le_max_right _ _)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  · intro w haw hwb L hL hL₀ t h hh
    have hdom (p P : ℝ) (hp : c ≤ p) (hP : 0 ≤ P) (HP : P ≤ 1+C*(2 : ℝ)^M+D)
        (x : ℝ × ℝ) : P*Real.exp (-p*Real.sqrt ‖x‖) ≤ A*F x := by
      have hE : Real.exp (-p*Real.sqrt ‖x‖) ≤ Real.exp (-c*Real.sqrt ‖x‖) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hp) (Real.sqrt_nonneg _))
      calc
        _ ≤ P * Real.exp (-c*Real.sqrt ‖x‖) := mul_le_mul_of_nonneg_left hE hP
        _ ≤ (1+C*(2 : ℝ)^M+D) * (Q*F x) :=
          mul_le_mul HP (HQ ‖x‖ (norm_nonneg x)) (Real.exp_pos _).le (by positivity)
        _ = A*F x := by unfold A; ring
    constructor
    · intro ω x hx
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((HC L hL ((le_max_left _ _).trans hL₀) t h M hh ω x hx).trans
        (hdom d _ (min_le_left _ _) (by positivity) (by linarith [show 0 ≤ C*(2 : ℝ)^M by positivity]) x))
    · intro x hx
      have hp := HD w haw hwb L hL ((le_max_right _ _).trans hL₀) x hx
      rw [show nativeUVTorusPotential L w hL (ha.trans_le haw) (referenceUV_toSquareTorus L x) =
        referencePlanar_widthPeriodicLift w L x from congrFun (nativeUVTorusPotential_lift _ _ _ _) x] at hp
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hp.trans
        (hdom e D (min_le_right _ _) hD.le (by linarith [show 0 ≤ C*(2 : ℝ)^M by positivity]) x))

end TiltedIsing.Impl.Reference
