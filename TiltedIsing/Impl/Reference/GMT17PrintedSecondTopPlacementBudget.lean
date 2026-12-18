-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopPoint
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopHigherMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopKernelMass
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopHigherMass
import Mathlib.Tactic

/-! # Uniform degree and spatial reserves before assembling the inherited child -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- The positive child-placement weight at its retained anchor.
The absolute value encloses the signs internal to the placed datum. -/
noncomputable def topPlacementMomentMass (a b : ℝ) (p d : ℕ)
    (u : TopCanonicalPlacement d) : ℝ≥0∞ :=
  let w := (topContourPlacementDatum u.1.2 u.2).1
  ENNReal.ofReal (b ^ (2 * (d + 1)) * planeTopSupportMoment (Finset.univ.image w.val) ^ p) *
    ‖topPlacedCoefficient a u‖ₑ

/-- The output degree and spatial moment can be charged to the rooted
Wick envelope before summing placements. Incoming relabelings account
for precisely the vertex multiplicities. -/
theorem topPlacementMomentMass_le_wick (a b : ℝ) (hb : 1 ≤ b) (p d : ℕ) :
    (∑' u, topPlacementMomentMass a b p d u) ≤
      ∑' s : ℕ, ∑' i, topReservedMass a b p s d i := by
  let J := Σ u : TopCanonicalPlacement d, TopContourRelabeling u.1.2
  let e : J → Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d := topPlacementOrderedDatum
  let f (i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d) :=
    topReservedMass a b p i.1 d i.2
  let W (w : RootedTopWord d) := ENNReal.ofReal
    (b ^ (2 * (d + 1)) * planeTopSupportMoment (Finset.univ.image w.val) ^ p)
  let g (i : J) := W (e i).2.1 * ‖topCanonicalContourCoefficient a i.1.1.2 i.1.2‖ₑ
  have hsum : (∑' u, topPlacementMomentMass a b p d u) = ∑' i, g i := by
    rw [ENNReal.tsum_sigma' g]
    apply tsum_congr
    intro u
    have hr (ρ : TopContourRelabeling u.1.2) : (e ⟨u, ρ⟩).2.1 =
        (topContourPlacementDatum u.1.2 u.2).1 := rfl
    change _ = ∑' ρ : TopContourRelabeling u.1.2, W (e ⟨u, ρ⟩).2.1 *
      ‖topCanonicalContourCoefficient a u.1.2 u.2‖ₑ
    simp only [hr, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold topPlacementMomentMass
    simp only [topPlacedCoefficient, ← ofReal_norm, norm_mul,
      Complex.norm_natCast,
      Fintype.card_pi, Fintype.card_perm, Fintype.card_fin,
      topVertexMultiplicity, W]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    ac_rfl
  have hg (i : J) : g i ≤ f (e i) := by
    dsimp only [g, f, topReservedMass]
    have hcoef := topPlacedOrderingDatum_coefficient a i
    change topCanonicalContourCoefficient a i.1.1.2 i.1.2 = _ at hcoef
    rw [hcoef]
    simp only [W, planeTopWeightedWickDatum, planeRatio_bare, planePrepared_bare,
      norm_mul, norm_prod, norm_fermiPhase_eq_one, Finset.prod_const_one, one_mul,
      ← ofReal_norm]
    have hW : W (e i).2.1 ≤ ENNReal.ofReal (b ^ (2 * (d + 1)) *
        planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport (e i).2.2
          (e i).2.1.val)) ^ p) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold planeTopSupportMoment; positivity)
        (outputSupportMoment_le (e i).2.1 (e i).2.2) _) (by positivity)
    dsimp only [W] at hW
    exact mul_le_mul' hW le_rfl
  rw [hsum]
  exact (ENNReal.tsum_le_tsum hg).trans
    ((ENNReal.tsum_comp_le_tsum_of_injective topPlacementOrderedDatum_injective f).trans_eq
      (ENNReal.tsum_sigma' f))

/-- Full inherited top placements, with any fixed degree reserve and
any fixed polynomial moment, have a linear bare-activity budget.
The absolute sum is taken before the inherited placements are
assembled into one child coefficient. -/
theorem topPlacementMomentMass_linear (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      (∑' d : ℕ, ∑' u, topPlacementMomentMass a b p d u) ≤
        ENNReal.ofReal (C * |bareCoordinate a|) := by
  obtain ⟨r, C, hr, hC, H⟩ := topReservedMass_le b hb p
  exact ⟨r, 2 * C, hr, by positivity, fun a ha =>
    (ENNReal.tsum_le_tsum fun d => topPlacementMomentMass_le_wick a b hb p d).trans (H a ha)⟩

/-- The inherited top fast placements with at least four retained
legs already pay two bare activities, also before assembly. In
particular the estimate supplies the sextic-and-higher reserve
needed by a unary second-shell quartic. -/
theorem topPlacementMomentMass_higher_quadratic (b : ℝ) (hb : 1 ≤ b) (p : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ a : ℝ, |bareCoordinate a| ≤ r →
      (∑' d : {d : ℕ // 1 ≤ d}, ∑' u, topPlacementMomentMass a b p d.val u) ≤
        ENNReal.ofReal (C * |bareCoordinate a| ^ 2) := by
  obtain ⟨r₁, B, hr₁, hB, H⟩ := topReservedMass_le b hb p
  let r := min r₁ 1
  have hr : 0 < r := lt_min hr₁ one_pos
  let a₀ := plaquetteParameter r
  have h₀ : bareCoordinate a₀ = r :=
    bareCoordinate_plaquetteParameter ((min_le_right r₁ (1 : ℝ)).trans_lt (by norm_num))
  have ha₀ : |bareCoordinate a₀| ≤ r₁ := by
    rw [h₀, abs_of_pos hr]
    exact min_le_left _ _
  refine ⟨r, 2 * B / r, hr, by positivity, fun a ha => ?_⟩
  let W (a : ℝ) (d : ℕ) := ∑' s : ℕ, ∑' i, topReservedMass a b p s d i
  have hcomp (d : {d : ℕ // 1 ≤ d}) :
      W a d.val ≤ ENNReal.ofReal ((|bareCoordinate a| / r) ^ 2) * W a₀ d.val := by
    unfold W
    simp only [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro s
    apply ENNReal.tsum_le_tsum
    rintro ⟨w, D⟩
    rw [← h₀]
    exact topHigherReservedMass_le a a₀ b p s d.val d.property (h₀.symm ▸ hr) (h₀.symm ▸ ha) w D
  calc
    _ ≤ ∑' d : {d : ℕ // 1 ≤ d}, W a d.val :=
      ENNReal.tsum_le_tsum fun d => topPlacementMomentMass_le_wick a b hb p d.val
    _ ≤ ENNReal.ofReal ((|bareCoordinate a| / r) ^ 2) *
        ∑' d : {d : ℕ // 1 ≤ d}, W a₀ d.val := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum hcomp
    _ ≤ ENNReal.ofReal ((|bareCoordinate a| / r) ^ 2) *
        ENNReal.ofReal (2 * B * |bareCoordinate a₀|) :=
      mul_le_mul' le_rfl ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        (W a₀)).trans (H a₀ ha₀))
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), h₀, abs_of_pos hr]
      congr 1
      field_simp [hr.ne']

end TiltedIsing.Impl.Reference.GMT17Printed
