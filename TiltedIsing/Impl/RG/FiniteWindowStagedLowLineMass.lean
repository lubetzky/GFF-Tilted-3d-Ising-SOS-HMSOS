-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedLowCovariance
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import Mathlib.Tactic

/-! # The terminal covariance as an integrated line -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

/-- The scaled side of the Haar cell of the last shell has an absolute
upper bound at the joint stop. -/
theorem staged_jointStop_scaledTorus_lt (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0) :
    stagedTorus w * stagedScale (jointStop w) < 16 := by
  let x := packet9TorusSize w.D w.L 0 / 8
  have hx : 1 ≤ x := by dsimp only [x]; linarith
  have hn : 0 < ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hnlt : ⌊x⌋₊ < 2^(jointStop w + 1) := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)
  have hpow : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ)^(jointStop w + 1) := by
    exact_mod_cast Nat.succ_le_of_lt hnlt
  have ht : stagedTorus w = packet9TorusSize w.D w.L 0 := by
    rw [packet9TorusSize_zero_eq_uvTorusSize]
    unfold stagedTorus packet8UVTorusSize packet8UVLengthUnit packet7InitialRadius
    ring
  have h := (Nat.lt_floor_add_one x).trans_le hpow
  rw [pow_succ] at h
  rw [stagedScale, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  have hx' : x = stagedTorus w / 8 := by dsimp only [x]; rw [ht]
  rw [hx'] at h
  linarith

/-- Pointwise terminal covariance bound in the staged derivative weights. -/
theorem stagedLowCovPair_jets_le (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0)
    (β γ : Bool × Bool) (d e : List (ℝ × ℝ))
    (hd : ∀ z ∈ d, z = (1,0) ∨ z = (0,1)) (he : ∀ z ∈ e, z = (1,0) ∨ z = (0,1))
    (x y : ℝ × ℝ) :
    let j := jointStop w
    ‖stagedCovPair (low w j) (stagedJet w β d x) (stagedJet w γ e y)‖ ≤
      (169 / (4 * Real.pi)) * stagedScale j * (2 * stagedScale j)^(d.length + e.length) := by
  intro j
  let A : ℝ := 169 / (4 * Real.pi)
  let R := stagedScale j
  have hA : 0 < A := by dsimp only [A]; positivity
  have hR : 0 < R := stagedScale_pos j
  refine (norm_stagedCovPair_le _ _ _).trans ?_
  have h1 := Real.sqrt_le_sqrt (stagedLowCov_jet_normSq_le w hSize β d hd x false)
  have h2 := Real.sqrt_le_sqrt (stagedLowCov_jet_normSq_le w hSize γ e he y true)
  change _ ≤ Real.sqrt (A*R*(2*R)^(2*d.length)) at h1
  change _ ≤ Real.sqrt (A*R*(2*R)^(2*e.length)) at h2
  have hSqrt (l : ℕ) : Real.sqrt (A*R*(2*R)^(2*l)) =
      Real.sqrt (A*R) * (2*R)^l := by
    rw [Real.sqrt_mul (by positivity), pow_mul', Real.sqrt_sq (by positivity)]
  rw [hSqrt] at h1 h2
  refine (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  change _ = A * R * (2*R)^(d.length+e.length)
  rw [pow_add, show Real.sqrt (A*R) * (2*R)^d.length *
      (Real.sqrt (A*R) * (2*R)^e.length) =
      (Real.sqrt (A*R) * Real.sqrt (A*R)) * ((2*R)^d.length * (2*R)^e.length) by ring,
    Real.mul_self_sqrt (by positivity)]

/-- The terminal line spends the Haar area at the last scale, so its
integrated cost has the same inverse-scale power as the regular lines. -/
theorem stagedLowCovPair_lintegral_le (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0)
    (β γ : Bool × Bool) (d e : List (ℝ × ℝ))
    (hd : ∀ z ∈ d, z = (1,0) ∨ z = (0,1)) (he : ∀ z ∈ e, z = (1,0) ∨ z = (0,1))
    (x y : ℝ × ℝ) :
    let j := jointStop w
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    (∫⁻ a : ReferenceUVSquareTorus T,
      ‖stagedCovPair (low w j) (stagedJet w β d x)
        (stagedJet w γ e (y + referenceUV_squareCellLift T a))‖ₑ) ≤
      ENNReal.ofReal ((256 * (169 / (4 * Real.pi))) / stagedScale j *
        (2 * stagedScale j)^(d.length + e.length)) := by
  intro j T
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let A : ℝ := 169 / (4 * Real.pi)
  let R := stagedScale j
  have hA : 0 < A := by dsimp only [A]; positivity
  have hR : 0 < R := stagedScale_pos j
  let B := A * R * (2*R)^(d.length+e.length)
  have hSide : T ≤ 16/R :=
    (le_div_iff₀ hR).mpr (staged_jointStop_scaledTorus_lt w hSize).le
  calc
    _ ≤ ∫⁻ _ : ReferenceUVSquareTorus T, ENNReal.ofReal B := by
      apply lintegral_mono
      intro a
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal
        (stagedLowCovPair_jets_le w hSize β γ d e hd he x (y + referenceUV_squareCellLift T a))
    _ = ENNReal.ofReal (B * T^2) := by
      rw [lintegral_const, referenceUV_squareTorus_haarArea T hT,
        ← ENNReal.ofReal_mul (p := B) (by unfold B; positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        B * T^2 ≤ B * (16/R)^2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le hSide 2) (by unfold B; positivity)
        _ = _ := by
          change B*(16/R)^2 = 256*A/R*(2*R)^(d.length+e.length)
          unfold B
          field_simp <;> ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

