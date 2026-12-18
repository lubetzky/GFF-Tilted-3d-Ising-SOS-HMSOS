-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedReadouts
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedHigher
public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
public import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondWickReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareOrdering
import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeOrder
import Mathlib.Tactic

/-! # Both outgoing bounds on the native prepared point representative

The full kinetic sum uses the linear support budget. The quartic
bound splits into the branching mass and the sextic-and-higher
input at the unary root.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped ENNReal

private theorem planeSecondWickMass_unary_quartic_eq_highPart (K : PlaneKernel) (z : ℂ)
    (w : RootedTopWord 1) (D : PlaneWickDatum 1 1) :
    planeSecondWickMass K z 0 1 (w, D) = planeSecondWickMass (planeHighPart K) z 0 1 (w, D) := by
  have hcard : Fintype.card (PlaneSlot D.degree) = 2 * (D.degree 0 + 1) := by
    rw [Fintype.card_sigma, Fin.sum_univ_one, Fintype.card_fin]
  by_cases hd : 2 ≤ D.degree 0
  · have he : planeWickTerm (planeCovariance 1 z) K w.val D =
        planeWickTerm (planeCovariance 1 z) (planeHighPart K) w.val D := by
      unfold planeWickTerm
      split_ifs
      · rfl
      · congr 1
        apply Finset.prod_congr rfl
        intro i _
        have hi : 2 ≤ D.degree i := Subsingleton.elim (0 : Fin 1) i ▸ hd
        rw [show planeHighPart K (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩) =
          K (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩) from ite_eq_left hi]
    simp only [planeSecondWickMass, he]
  · have hcount := Fintype.card_le_of_injective D.external D.external.injective
    rw [Fintype.card_fin, hcard] at hcount
    have hD : D.degree 0 = 1 := by omega
    have hsurj : Function.Surjective D.external :=
      ((Fintype.bijective_iff_injective_and_card D.external).2
        ⟨D.external.injective, by rw [Fintype.card_fin, hcard, hD]⟩).2
    have hfast : planeInternalSlots D = [] := by
      unfold planeInternalSlots
      apply List.filter_eq_nil_iff.mpr
      intro x _
      simp [hsurj x]
    simp [planeSecondWickMass, planeWickTerm, hfast]

private theorem ennreal_small_of_real {G δ : ℝ} (hG : 0 ≤ G) (h : 4 * G * δ ≤ 1 / 2) :
    (4 : ℝ≥0∞) * (ENNReal.ofReal G * ENNReal.ofReal δ) ≤ 1 / 2 := by
  have hh : ENNReal.ofReal (1 / 2 : ℝ) = (1 : ℝ≥0∞) / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
    ← mul_assoc, ← hh]
  exact ENNReal.ofReal_le_ofReal h

/-- The complete native point-word contraction at the generated
prepared prefix has linear kinetic mass and quadratic raw fast
quartic mass. Both estimates include all contraction orders. -/
theorem secondPreparedPoint_full_readouts_le :
    ∃ r C C₆ G : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ C₆ ∧ 0 ≤ G ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      let U := planeBare a + planeFastContribution 0 (planeBare a)
      let K := planePrepared U
      let z := planeRatio U
      ‖planeRatio (secondPointFast K z 0)‖ ≤ 8 * C * |bareCoordinate a| ∧
      ‖planeEll (secondPointFast K z 0)‖ ≤ (4 * C₆ + 32 * G * C ^ 2) * |bareCoordinate a| ^ 2 := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le
  let b := R * Real.exp 1
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one)
  obtain ⟨r, C, hr, hC, hP⟩ := secondPreparedKernel_pinned_support_mass_le b hb 1
  obtain ⟨r₆, C₆, hr₆, hC₆, hP₆⟩ := secondPreparedHighPart_pinned_support_mass_le b hb 1
  let G := 8 * ∑' x, M x
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (tsum_nonneg hM₀)
  let L := 1 + 8 * G * C
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨min r (min r₆ L⁻¹), C, C₆, G, lt_min hr (lt_min hr₆ (inv_pos.mpr hL)),
    hC, hC₆, hG, ?_⟩
  intro a ha U K z
  let η := |bareCoordinate a|
  let δ := ENNReal.ofReal (C * η)
  let δ₆ := ENNReal.ofReal (C₆ * η ^ 2)
  obtain ⟨hz, hpin⟩ := hP a (ha.trans (min_le_left _ _))
  have hpin₆ := hP₆ a ((ha.trans (min_le_right _ _)).trans (min_le_left _ _)) hz
  have hK : PlaneAlternating K := by
    apply planePrepared_alternating_of_alternating
    intro d w σ
    have h₁ := planeBare_top_alternating a d w σ
    have h₂ := planeFastContribution_top_alternating a d w σ
    dsimp only [U, Pi.add_apply]
    rw [h₁, h₂]
    exact (mul_add _ _ _).symm
  have hsmall : 4 * (ENNReal.ofReal G * δ) ≤ 1 / 2 := by
    apply ennreal_small_of_real hG
    have hv : |bareCoordinate a| ≤ 1 / L := by
      rw [one_div]
      exact (ha.trans (min_le_right _ _)).trans (min_le_right _ _)
    have hh := (le_div_iff₀ hL).mp hv
    dsimp only [L] at hh
    dsimp only [η]
    nlinarith only [hh, abs_nonneg (bareCoordinate a)]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hquad₀ : (∑' i, planeSecondWickMass K z 0 1 i) ≤ 4 * δ₆ := by
    have he : (fun i : RootedTopWord 1 × PlaneWickDatum 1 1 => planeSecondWickMass K z 0 1 i) =
        fun i => planeSecondWickMass (planeHighPart K) z 0 1 i := by
      funext ⟨w, D⟩
      exact planeSecondWickMass_unary_quartic_eq_highPart K z w D
    rw [he]
    refine (H (planeHighPart K) (planeHighPart_alternating_of_alternating hK) z hz 0 1 le_rfl).trans ?_
    simpa only [pow_zero, mul_one] using
      planeMarkedOrder_le_of_pinned (planeHighPart K) R hR₀ 1 0 M hM hM₀ δ₆ hpin₆
  have hquad₁ : (∑' s : ℕ, ∑' i, planeSecondWickMass K z (s + 1) 1 i) ≤
      32 * ENNReal.ofReal G * δ ^ 2 :=
    (ENNReal.tsum_le_tsum fun s => H K hK z hz (s + 1) 1 le_rfl).trans
      (planeMarkedBranching_le_of_pinned K R hR₀ 1 M hM hM₀ δ hpin hsmall)
  constructor
  · have hh := secondPointFast_ratio_enorm_le K z 0
    simp only [Nat.add_zero] at hh
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, show 8 * C * η = 8 * (C * η) by ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact hh.trans ((ENNReal.tsum_le_tsum fun s => H K hK z hz s 0 (by omega)).trans
      (planeMarkedSeries_le_of_pinned K R hR₀ 1 M hM hM₀ δ hpin hsmall))
  · have hh := secondPointFast_ell_enorm_le K z 0
    simp only [Nat.add_zero] at hh
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm]
    refine hh.trans ?_
    rw [tsum_eq_zero_add' ENNReal.summable]
    refine (add_le_add hquad₀ hquad₁).trans_eq ?_
    dsimp only [δ, δ₆]
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_pow (by positivity : 0 ≤ C * η),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * G),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
