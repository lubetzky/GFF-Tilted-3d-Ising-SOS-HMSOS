-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftKineticMass
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Common polynomial word price of the prepared positive UV seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

private theorem finiteWindowSeedDegreePrice_summable (s : ℝ) :
    Summable (fun k : ℕ => (2 + 2 * ((2*(k+1) : ℕ) : ℝ)^2 *
      (s^2 * (4 * ((2*(k+1) : ℕ) : ℝ)^2)^2)) * (1/2 : ℝ)^k) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 6
    (r := (1/2 : ℝ)) (by norm_num)
  have hg := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have h' : Summable (fun k : ℕ => ((k+1 : ℕ) : ℝ)^6 * (1/2 : ℝ)^(k+1)) :=
    ((hasSum_nat_add_iff' 1).mpr h.hasSum).summable
  have hs := (hg.mul_left 2).add (h'.mul_left (4096*s^2))
  apply hs.congr
  intro k
  push_cast
  rw [pow_succ (1/2 : ℝ)]
  ring

/-- The positive bare part of the actual auxiliary seed has one
summable word price at any requested degree reserve. It covers every
auxiliary period and any guarded incoming field division. -/
theorem finiteWindow_auxiliaryPositiveSeedWordEnvelope_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ K →
      ∀ g : ℝ, ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < δ →
      ∃ E : ℕ → ℕ → ℝ≥0∞, (∑' k : ℕ, (16 : ℝ≥0∞)^(k+1) * ∑' r, E k r) < ⊤ ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          ∀ (k r : ℕ) (β : Fin (2*(k+1)) → Bool × Bool) (o : Slots (2*(k+1)) 0)
            (T : ℝ) [Fact (0 < T)] (z : ℂ), ‖(1+z)⁻¹‖ ≤ 2 →
            let s := packet7InitialRadius D / 2
            let b := (packet7C3Parameters D).sqrtDisc
            let U := (lift ⟨D,L,hL,N⟩ (r+1) Fin.elim0 β o).plane.map (fun x => s • x)
            ENNReal.ofReal (ρ^(2*(k+1)) * (s/b)^(k+1) * s⁻¹^2 *
              ‖(1+z)⁻¹‖^(k+1) * ‖(g : ℂ)‖^(r+1)) *
                (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂U.variation) ≤ E k r := by
  let a := 8*ρ
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨γ,hγ,C,hC,H⟩ := finiteWindow_ordinaryLiftKineticMass_nativePrice_on_compact K hK hpos a ha
  refine ⟨γ,hγ,?_⟩
  intro D hWidth g hg
  let s := packet7InitialRadius D / 2
  let b := (packet7C3Parameters D).sqrtDisc
  have hs : 0 < s := hpos hWidth
  have hb : 0 < b := (packet7C3Parameters D).sqrtDisc_pos
  let x := ‖(g : ℂ)‖ / (γ*b^2)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x < 1 := by
    have hDisp : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ =
        ‖(g : ℂ)‖ / b^2 := by
      simp only [norm_div, Complex.norm_real,
        show b^2 = (packet7C3Parameters D).discriminant from (packet7C3Parameters D).sqrtDisc_sq]
      exact congrArg (‖g‖ / ·) (Real.norm_of_nonneg (packet7C3Parameters D).discriminant_pos.le)
    rw [hDisp, div_lt_iff₀ (pow_pos hb _)] at hg
    exact (div_lt_one (by positivity)).mpr hg
  let P (k : ℕ) : ℝ := 2 + 2 * ((2*(k+1) : ℕ) : ℝ)^2 *
    (s^2 * (4 * ((2*(k+1) : ℕ) : ℝ)^2)^2)
  let B := C * (max 1 s⁻¹)^2
  let q : ℝ := 1/32
  let E (k r : ℕ) := ENNReal.ofReal (B * P k * q^(k+1) * x^(r+1))
  refine ⟨E,?_,?_⟩
  · have hP k : 0 ≤ P k := by unfold P; positivity
    have hB : 0 ≤ B := by unfold B; positivity
    have hxsum : (∑' r : ℕ, ENNReal.ofReal (x^(r+1))) < ⊤ := by
      have hxS : Summable (fun r : ℕ => x^(r+1)) :=
        ((hasSum_nat_add_iff' 1).mpr (summable_geometric_of_lt_one hx hx').hasSum).summable
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pow_nonneg hx _) hxS]
      exact ENNReal.ofReal_lt_top
    have hE (k r : ℕ) : (16 : ℝ≥0∞)^(k+1) * E k r =
        ENNReal.ofReal (B * P k * (1/2 : ℝ)^(k+1)) * ENNReal.ofReal (x^(r+1)) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 16)]
      unfold E
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (1/2 : ℝ) = 16*q from by norm_num [q], mul_pow]
      ring
    have hOuter (k : ℕ) : (16 : ℝ≥0∞)^(k+1) * (∑' r, E k r) =
        ENNReal.ofReal (B * P k * (1/2 : ℝ)^(k+1)) * ∑' r : ℕ, ENNReal.ofReal (x^(r+1)) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      exact tsum_congr (hE k)
    simp only [hOuter, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ hxsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (show Summable (fun k : ℕ => B * P k * (1/2 : ℝ)^(k+1)) from ?_)]
    · exact ENNReal.ofReal_lt_top
    · simpa only [P, pow_succ (1/2 : ℝ), mul_assoc, mul_left_comm, mul_comm] using
        (finiteWindowSeedDegreePrice_summable s).mul_left (B * (1/2 : ℝ))
  · filter_upwards [H D hWidth] with L hL
    intro hLp
    filter_upwards [hL hLp] with N hN k r β o T hT z hz
    intro s' b' U
    let p := a^(2*(k+1)) * (s/b)^(k+1) * (γ*b^2)^(r+1)
    let t := s⁻¹^2 * q^(k+1) * x^(r+1)
    have hScale : ρ^(2*(k+1)) * (s/b)^(k+1) * s⁻¹^2 *
        ‖(1+z)⁻¹‖^(k+1) * ‖(g : ℂ)‖^(r+1) ≤ t*p := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) hz (k+1)
      have hPrice : q * a^2 = 2 * ρ^2 := by norm_num [q,a]; ring
      have hg' : x * (γ*b^2) = ‖(g : ℂ)‖ := div_mul_cancel₀ _ (by positivity)
      calc
        _ ≤ ρ^(2*(k+1)) * (s/b)^(k+1) * s⁻¹^2 * 2^(k+1) * ‖(g : ℂ)‖^(r+1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
        _ = t*p := by
          unfold t p
          rw [pow_mul a, pow_mul ρ, ← hg', mul_pow x]
          have hPow := congrArg (fun y : ℝ => y^(k+1)) hPrice
          simp only [mul_pow] at hPow
          rw [show (ρ^2)^(k+1) * (s/b)^(k+1) * s⁻¹^2 * 2^(k+1) *
            (x^(r+1) * (γ*b^2)^(r+1)) =
            ((s/b)^(k+1) * s⁻¹^2 * (x^(r+1) * (γ*b^2)^(r+1))) *
              (2^(k+1) * (ρ^2)^(k+1)) from by ring, ← hPow]
          ring
    have hBound := hN (r+1) (k+1) (Nat.succ_pos _) (Nat.succ_pos _) β o T
    have hPoly : ENNReal.ofReal (P k) = 2 + 2 * ((2*(k+1) : ℕ) : ℝ≥0∞)^2 *
        ENNReal.ofReal (s^2 * (4 * ((2*(k+1) : ℕ) : ℝ)^2)^2) := by
      unfold P
      rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    change ENNReal.ofReal p * (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂U.variation) ≤
      (2 + 2 * ((2*(k+1) : ℕ) : ℝ≥0∞)^2 *
        ENNReal.ofReal (s^2 * (4 * ((2*(k+1) : ℕ) : ℝ)^2)^2)) *
        ENNReal.ofReal (B*s^2) at hBound
    rw [← hPoly] at hBound
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hScale) le_rfl).trans ?_
    rw [ENNReal.ofReal_mul (by unfold t; positivity), mul_assoc]
    refine (mul_le_mul' le_rfl hBound).trans_eq ?_
    have ht : 0 ≤ t := by unfold t; positivity
    have hp : 0 ≤ P k := by unfold P; positivity
    rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul ht]
    unfold E t
    congr 1
    field_simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
