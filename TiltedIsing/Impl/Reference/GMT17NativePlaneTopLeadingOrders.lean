-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopReadoutLimits
import Mathlib.Tactic

/-! # The low-order sectors of the rooted plane expansion

At the linear kinetic order only one plaquette occurs. At quadratic
quartic order there are one sextic contour and two plaquettes. The
formulas retain the signs and factorials of the original Wick data.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem leadingCoeff_summable {ι : Type*} {m : ℕ}
    (leg : ι → Fin (2 * (m + 1)) → Leg) (wt : ι → ℂ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (h : Summable (fun i : PlaneTopReadoutDatum ι m =>
      ρ ^ (planeWickBarePower i.2.2 - k) * ‖planeTopReadoutDatumCoeff leg wt i‖)) :
    Summable (fun i : PlaneTopReadoutDatum ι m => if planeWickBarePower i.2.2 = k then
      planeTopReadoutDatumCoeff leg wt i else 0) := by
  apply Summable.of_norm
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  by_cases hi : planeWickBarePower i.2.2 = k
  · simp [hi]
  · simp only [hi, if_false, norm_zero]
    positivity

/-- In the signed kinetic coefficient the insertion count is one and
the bare vertex is a single plaquette. -/
theorem planeTopLinearRatioCoeff_eq_onePlaquette :
    planeTopLinearRatioCoeff = ∑' x : Position, ∑' D : PlaneWickDatum 1 0,
      if D.degree 0 = 1 then planeTopKineticWeight x *
        planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopKineticProbe x) D
      else 0 := by
  obtain ⟨ρ, hρ, hmajor, _⟩ := planeTopReadouts_has_summable_majorants
  have hs := leadingCoeff_summable (ι := Position) (m := 0)
    planeTopKineticProbe planeTopKineticWeight 1 hρ hmajor
  rw [planeTopLinearRatioCoeff, hs.tsum_prod]
  apply tsum_congr
  intro x
  rw [(hs.prod_factor x).tsum_sigma, tsum_eq_single (0 : ℕ)]
  · apply tsum_congr
    intro D
    have hd : planeWickBarePower D = D.degree 0 := by rw [planeWickBarePower, Fin.sum_univ_one]
    simp only [hd, planeTopReadoutDatumCoeff,
      Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, mul_one]
  · intro s hs
    trans ∑' _D : PlaneWickDatum (s + 1) 0, (0 : ℂ)
    · apply tsum_congr
      intro D
      split_ifs with hpower
      · unfold planeTopReadoutDatumCoeff
        have hz : planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopKineticProbe x) D = 0 :=
          not_not.mp (fun hn => hs (planeWickBarePower_one_of_nonzero hn hpower).1)
        rw [hz, mul_zero]
      · rfl
    · simp

/-- In the signed fast quartic coefficient the one-contour sector has
degree six, and the two-vertex sector consists of two plaquettes. -/
theorem planeTopQuadraticEllCoeff_eq_sextic_add_pair :
    planeTopQuadraticEllCoeff = ∑' x : PlaneTopQuarticProbe,
      ((∑' D : PlaneWickDatum 1 1, if D.degree 0 = 2 then planeTopQuarticWeight x *
        planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D else 0) +
      (∑' D : PlaneWickDatum 2 1, if D.degree 0 = 1 ∧ D.degree 1 = 1 then
        planeTopQuarticWeight x * (2 : ℂ)⁻¹ *
        planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D else 0)) := by
  obtain ⟨ρ, hρ, _, hmajor⟩ := planeTopReadouts_has_summable_majorants
  have hs := leadingCoeff_summable (ι := PlaneTopQuarticProbe) (m := 1)
    planeTopQuarticProbe planeTopQuarticWeight 2 hρ hmajor
  rw [planeTopQuadraticEllCoeff, hs.tsum_prod]
  apply tsum_congr
  intro x
  rw [(hs.prod_factor x).tsum_sigma, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    congr 1
    · apply tsum_congr
      intro D
      have hd : planeWickBarePower D = D.degree 0 := by rw [planeWickBarePower, Fin.sum_univ_one]
      simp only [hd, planeTopReadoutDatumCoeff,
        Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, mul_one]
    · apply tsum_congr
      intro D
      have he : D.degree 0 = 1 ∧ D.degree 1 = 1 → planeWickBarePower D = 2 := by
        intro h
        simp [planeWickBarePower, Fin.sum_univ_two, h.1, h.2]
      by_cases hW : planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D = 0
      · simp [planeTopReadoutDatumCoeff, hW]
      · have hr : planeWickBarePower D = 2 ↔ D.degree 0 = 1 ∧ D.degree 1 = 1 := by
          refine ⟨fun hp => ?_, he⟩
          rcases planeWickBarePower_two_of_nonzero hW hp with h | h
          · omega
          · exact ⟨h.2 0, h.2 1⟩
        norm_num [hr, planeTopReadoutDatumCoeff, Nat.factorial]
  · intro s hs
    have hcount : 2 ≤ s := by simpa only [Finset.mem_range, not_lt] using hs
    trans ∑' _D : PlaneWickDatum (s + 1) 1, (0 : ℂ)
    · apply tsum_congr
      intro D
      split_ifs with hpower
      · unfold planeTopReadoutDatumCoeff
        have hz : planeWickTerm (planeCovariance 0 0) planeBareUnit (planeTopQuarticProbe x) D = 0 := by
          by_contra hn
          have hp : planeWickBarePower D = 2 := hpower
          have hb := planeWickBarePower_ge_of_nonzero hn
          rw [hp] at hb
          omega
        rw [hz, mul_zero]
      · rfl
    · simp

end TiltedIsing.Impl.Reference.GMT17Native
