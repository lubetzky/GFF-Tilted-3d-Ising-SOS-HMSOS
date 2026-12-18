-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumLine
public import TiltedIsing.Impl.Reference.C3WardShellMass
import Mathlib.Tactic

/-! # Haar mass of the scalar shell with outgoing kinetic cutoff -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

private theorem wardVacuum_irShell_eq_zero_of_small
    (P : GMT20Parameters) (c L : ℝ) (hc : 0 < c) (hL : 0 < L) (j : ℕ)
    (hsmall : L / 2^j ≤ Real.pi / c) (n : ℤ × ℤ) :
    P.irShell c j (adaptedMode L n) = 0 := by
  have hq := le_two_pow_mul_planeNorm_adaptedMode c hc hL j hsmall n
  have hq0 : 0 ≤ planeNorm (adaptedMode L n) := planeNorm_nonneg _
  have hmono : (2 : ℝ)^j ≤ (2 : ℝ)^(j+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hq' := hq.trans (mul_le_mul_of_nonneg_right hmono hq0)
  unfold irShell irCutoff irProfile
  rw [P.chi.eq_zero _ ((le_div_iff₀ hc).mpr (by linarith)),
    P.chi.eq_zero _ ((le_div_iff₀ hc).mpr (by linarith)), sub_self]

/-- Below the volume scale, every coefficient of the scalar shell
covariance vanishes by antiperiodicity. -/
theorem packet7C3WardShellVacuumCovariance_eq_zero_of_small
    (P : GMT20Parameters) (c L : ℝ) (hc : 0 < c) (hL : 0 < L) (j : ℕ)
    (hsmall : L / 2^j ≤ Real.pi / c) (z : ℂ) :
    packet7C3WardShellVacuumCovariance P c L j z = 0 := by
  funext i
  simp only [packet7C3WardShellVacuumCovariance, Pi.zero_apply]
  rw [wardVacuum_irShell_eq_zero_of_small P c L hc hL j hsmall,
    Complex.ofReal_zero, zero_div, zero_div]

/-- The antiperiodic scalar line satisfies the central-cell estimate
uniformly in depth, period and the guarded kinetic ratio. -/
theorem packet7C3WardVacuumPosition_decay :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (G : AdaptedInfraredCutoffData)
      (c : ℝ), 0 < c → ∀ (L : ℝ), 0 < L → ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 →
      ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖x‖ ≤ L/2 →
      let P := packet7C3Parameters G
      let s := c / (2 * (2 : ℝ)^j)
      ‖packet7C3WardVacuumPosition P c L j z w x‖ ≤
        (C * s / P.sqrtDisc) * Real.exp (-a * Real.sqrt (s * ‖x‖)) := by
  obtain ⟨C,a,hC,ha,H⟩ := packet7C3WardVacuumMultiplier_inverse_fourier_decay
  obtain ⟨K,hK,hImages⟩ := packet7C3_imageSeries_norm_le a ha
  refine ⟨C*K,a/2,by positivity,by positivity,?_⟩
  intro G c hc L hL j z hz w x hx P s
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < P.sqrtDisc := P.sqrtDisc_pos
  by_cases hsmall : L / 2^j ≤ Real.pi / c
  · unfold packet7C3WardVacuumPosition
    rw [Finset.sum_eq_zero (fun n _ => ?_), mul_zero, norm_zero]
    · positivity
    · rw [packet7C3WardVacuumMultiplier,
        wardVacuum_irShell_eq_zero_of_small P c L hc hL j hsmall,
        Complex.ofReal_zero, zero_div, zero_div, zero_mul]
  have hstop : Real.pi / 2 ≤ L*s := by
    have h := (div_lt_div_iff₀ hc (by positivity : (0 : ℝ) < 2^j)).mp (lt_of_not_ge hsmall)
    dsimp [s]
    rw [mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  rw [packet7C3WardVacuumPosition_eq_image G c hc L hL j z hz w x]
  exact (hImages s L hs hL hstop x hx (C*s/P.sqrtDisc) (by positivity)
    _ (H G c hc j z hz w)).trans_eq (by ring)

/-- The Haar budget for the outgoing-cutoff line, in original length
units and on the same torus as the incoming coefficients. -/
theorem packet7C3WardVacuumPosition_haarMass_le :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (G : AdaptedInfraredCutoffData) (c : ℝ),
      0 < c → ∀ (L : ℝ) [Fact (0 < L)], 0 < L →
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1/2 → ∀ (w : ℤˣ),
      let P := packet7C3Parameters G
      let s := c / (2 * (2 : ℝ)^j)
      (∫⁻ p : ReferenceUVSquareTorus L,
        ENNReal.ofReal (‖packet7C3WardVacuumPosition P c L j z w (referenceUV_squareCellLift L p)‖ *
          ((1+s*‖p‖)^2 * Real.exp (2*κ*Real.sqrt (s*‖p‖))))) ≤
        ENNReal.ofReal (C / (s*P.sqrtDisc)) := by
  obtain ⟨C,a,hC,ha,H⟩ := packet7C3WardVacuumPosition_decay
  obtain ⟨κ,B,hκ,hB,hMass⟩ := packet7C3_haarMass_le_of_central_decay C a hC ha
  refine ⟨κ,B,hκ,hB,?_⟩
  intro G c hc L _ hL j z hz w P s
  have hs : 0 < s := by dsimp [s]; positivity
  have hcont : Continuous (packet7C3WardVacuumPosition P c L j z w) := by
    unfold packet7C3WardVacuumPosition momentumPairing
    fun_prop
  exact hMass L hL s P.sqrtDisc hs P.sqrtDisc_pos _ hcont (H G c hc L hL j z hz w)

/-- The scalar line has the same norm on every representative of a torus
displacement. -/
theorem packet7C3WardVacuumPosition_norm_cellLift
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    ‖packet7C3WardVacuumPosition P c L j z w
      (referenceUV_squareCellLift L (referenceUV_toSquareTorus L x))‖ =
      ‖packet7C3WardVacuumPosition P c L j z w x‖ :=
  packet7C3_sampledLine_norm_cellLift c L hL (packet7C3WardVacuumMultiplier P c j z w) x

end TiltedIsing.Impl.Reference
