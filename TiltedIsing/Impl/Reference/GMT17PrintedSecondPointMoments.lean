-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointBounds
public import TiltedIsing.Impl.Reference.GMT17PrintedCarryJets
public import TiltedIsing.Impl.Reference.GMT17PrintedLatticeReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointBounds
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondWickReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopRootedMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareOrdering
import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeOrder
import Mathlib.Tactic

/-! # Absolute first moments before the second-shell jet identification -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- A bound on the rooted moments of the signed output coefficients
before taking their Fourier values and derivatives. The outer sum
over Wick orders is charged in full. -/
theorem secondPointFast_rootedMoment_le (K : PlaneKernel) (z : ℂ) (d : ℕ) :
    (∑' w : RootedTopWord d, ‖rootedTopWeight w * secondPointFast K z 0 d w.val‖ₑ) ≤
      ∑' s : ℕ, ∑' i, planeSecondWickMass K z s d i := by
  calc
    _ ≤ ∑' w : RootedTopWord d, ∑' s : ℕ, ∑' D : PlaneWickDatum (s + 1) d,
          planeSecondWickMass K z s d (w, D) :=
      ENNReal.tsum_le_tsum fun w => by
        simpa only [Nat.add_zero] using enorm_weighted_pointFast_le K z 0 d w
          (rootedTopWeight w) (fun _ D => rootedTopWeight_le_support w D)
    _ = _ := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun _ => ENNReal.tsum_prod'.symm

/-- The first spatial moments converge absolutely on the actual
prepared native point representative, simultaneously in degrees
two and four. In degree four the bound is quadratic even with the
first moment retained. This supplies the hypotheses for extracting
the tested point readouts once the signed reassembly is made. -/
theorem secondPreparedPoint_rootedMoments_le :
    ∃ r C C₆ G : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 ≤ C₆ ∧ 0 ≤ G ∧
      ∀ a : ℝ, |bareCoordinate a| ≤ r →
      let U := planeBare a + planeFastContribution 0 (planeBare a)
      let V := secondPointFast (planePrepared U) (planeRatio U) 0
      (∑' w : RootedTopWord 0, ‖rootedTopWeight w * V 0 w.val‖ₑ) ≤
        ENNReal.ofReal (8 * C * |bareCoordinate a|) ∧
      (∑' w : RootedTopWord 1, ‖rootedTopWeight w * V 1 w.val‖ₑ) ≤
        ENNReal.ofReal ((4 * C₆ + 32 * G * C ^ 2) * |bareCoordinate a| ^ 2) ∧
      PlaneReadoutsSummable V := by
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
  intro a ha U V
  let K := planePrepared U
  let z := planeRatio U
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
  have h₂ : (∑' w : RootedTopWord 0, ‖rootedTopWeight w * V 0 w.val‖ₑ) ≤
      ENNReal.ofReal (8 * C * η) := by
    refine (secondPointFast_rootedMoment_le K z 0).trans
      ((ENNReal.tsum_le_tsum fun s => H K hK z hz s 0 (by omega)).trans ?_)
    rw [show 8 * C * η = 8 * (C * η) by ring, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact planeMarkedSeries_le_of_pinned K R hR₀ 1 M hM hM₀ δ hpin hsmall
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
  have h₄ : (∑' w : RootedTopWord 1, ‖rootedTopWeight w * V 1 w.val‖ₑ) ≤
      ENNReal.ofReal ((4 * C₆ + 32 * G * C ^ 2) * η ^ 2) := by
    refine (secondPointFast_rootedMoment_le K z 1).trans ?_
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
  have hs₂ : Summable (fun w : RootedTopWord 0 => rootedTopWeight w * V 0 w.val) :=
    Summable.of_norm (by simpa only [toReal_enorm] using
      ENNReal.summable_toReal (h₂.trans_lt ENNReal.ofReal_lt_top).ne)
  have hs₄ : Summable (fun w : RootedTopWord 1 => rootedTopWeight w * V 1 w.val) :=
    Summable.of_norm (by simpa only [toReal_enorm] using
      ENNReal.summable_toReal (h₄.trans_lt ENNReal.ofReal_lt_top).ne)
  exact ⟨h₂, h₄, quartic_summable_of_rooted_top hs₄, diagonal_summable_of_rooted_top hs₂⟩

/-- Once the two second-shell conserving germs have been reassembled,
the outgoing printed jets use the convergent native point readouts.
The subtraction of the separately carried local quartic is exact. -/
theorem printedSecond_jets_of_pointGerms :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ (A : Action 2) (w ell z : ℝ),
      Jets 2 A ell z →
      let U := planeBare a + planeFastContribution 0 (planeBare a)
      let V := secondPointFast (planePrepared U) (planeRatio U) 0
      let F : Action 2 := fun d q => A d q - localQuartic 2 w d q
      HasConservingGerm (F 1) id (latticeOrderedQuartic V) →
      HasConservingGerm (F 0) (fun _ => 0) (latticeOrderedDiagonal V) →
      (z : ℂ) = planeRatio V ∧ (ell : ℂ) = (w : ℂ) + planeEll V := by
  obtain ⟨r, C, C₆, G, hr, _, _, _, H⟩ := secondPreparedPoint_rootedMoments_le
  refine ⟨r, hr, ?_⟩
  intro a ha A w ell z hJets U V F he hz
  obtain ⟨hℓ, hR⟩ := jets_eq_plane_of_conservingGerms (hJets.sub_localQuartic w)
    (H a ha).2.2 he hz
  exact ⟨hR, by push_cast at hℓ; linear_combination hℓ⟩

end TiltedIsing.Impl.Reference.GMT17Printed
