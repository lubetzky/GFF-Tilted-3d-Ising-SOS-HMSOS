-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementReindex
import all TiltedIsing.Impl.Reference.GMT17PrintedTopCanonicalMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopRootedMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # Paying the incoming determinant factorials in the rooted series -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- All rooted contour placements in the top GN series. -/
abbrev TopCanonicalPlacement (d : ℕ) := Σ τ : GN 0 d, TopContourPlacement τ.2 d

/-- Exactly the number of vertex permutations above a canonical placement. -/
def topVertexMultiplicity {s : ℕ} (endpoints : Fin (s + 1) → BareEndpoint) : ℕ :=
  ∏ i, (2 * ((endpoints i).degree + 1)).factorial

/-- The placed coefficient after paying the incoming vertex factorials. -/
noncomputable def topPlacedCoefficient (a : ℝ) {d : ℕ} (u : TopCanonicalPlacement d) : ℂ :=
  (topVertexMultiplicity u.1.2 : ℂ) * topCanonicalContourCoefficient a u.1.2 u.2

private noncomputable def topPlacementOrderedDatum {d : ℕ}
    (i : Σ u : TopCanonicalPlacement d, TopContourRelabeling u.1.2) :
    Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d :=
  ⟨i.1.1.1, topPlacedOrderingDatum ⟨i.1.1.2, i.1.2, i.2⟩⟩

private theorem topPlacementOrderedDatum_injective {d : ℕ} :
    Function.Injective (topPlacementOrderedDatum (d := d)) := by
  rintro ⟨⟨⟨s, endpoints⟩, u⟩, ρ⟩ ⟨⟨⟨k, other⟩, v⟩, σ⟩ h
  have hsk : s = k := congrArg Sigma.fst h
  subst k
  have hdata : topPlacedOrderingDatum (d := d) ⟨endpoints, u, ρ⟩ =
      topPlacedOrderingDatum ⟨other, v, σ⟩ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hh := topPlacedOrderingDatum_injective hdata
  cases hh
  rfl

private theorem topPlacedOrderingDatum_coefficient (a : ℝ) {d : ℕ}
    (i : Σ u : TopCanonicalPlacement d, TopContourRelabeling u.1.2) :
    let r := topPlacementOrderedDatum i
    topCanonicalContourCoefficient a i.1.1.2 i.1.2 =
      (∏ j, fermiPhase (r.2.1.val j).2 (r.2.1.val j).1) *
        ((r.1 + 1).factorial : ℂ)⁻¹ *
        planeWickTerm (planeCovariance 0 0) (planeBare a) r.2.1.val r.2.2 := by
  intro r
  rw [topCanonicalContourCoefficient_eq_native]
  let v := topContourPlacementDatum i.1.1.2 i.1.2
  have he : r.2.2 = planeWickDatumPermute v.2 i.2 := rfl
  change (∏ j, fermiPhase (v.1.val j).2 (v.1.val j).1) *
      ((i.1.1.1 + 1).factorial : ℂ)⁻¹ * planeWickTerm _ _ v.1.val v.2 =
    (∏ j, fermiPhase (v.1.val j).2 (v.1.val j).1) *
      ((i.1.1.1 + 1).factorial : ℂ)⁻¹ * planeWickTerm _ _ v.1.val r.2.2
  rw [he]
  exact congrArg (_ * ·) (planeWickTerm_top_permute_vertices a v.2 i.2 v.1.val).symm

private theorem topPlacementOrderedDatum_root {d : ℕ}
    (i : Σ u : TopCanonicalPlacement d, TopContourRelabeling u.1.2) :
    (topPlacementOrderedDatum i).2.1 = (topContourPlacementDatum i.1.1.2 i.1.2).1 := rfl

/-- The full normalized contour series, summed over the relative
placements and all bare shapes, has the same first spatial moment
as the absolute rooted native Wick sum. -/
theorem topPlacedCoefficient_weighted_norm_summable {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖)) :
    Summable (fun u : TopCanonicalPlacement d =>
      ‖rootedTopWeight (topContourPlacementDatum u.1.2 u.2).1 * topPlacedCoefficient a u‖) := by
  have hs := h.comp_injective (topPlacementOrderedDatum_injective (d := d))
  have he :
      Summable (fun i : Σ u : TopCanonicalPlacement d, TopContourRelabeling u.1.2 =>
        ‖rootedTopWeight (topContourPlacementDatum i.1.1.2 i.1.2).1 *
          topCanonicalContourCoefficient a i.1.1.2 i.1.2‖) := by
    apply hs.congr
    intro i
    rw [topPlacedOrderingDatum_coefficient a i]
    simp only [Function.comp_apply, planeTopWeightedWickDatum, planeRatio_bare, planePrepared_bare,
      norm_mul, norm_prod, norm_fermiPhase_eq_one, Finset.prod_const_one, one_mul,
      topPlacementOrderedDatum_root, mul_assoc]
  apply he.sigma.congr
  intro u
  change (∑' _σ : TopContourRelabeling u.1.2,
    ‖rootedTopWeight (topContourPlacementDatum u.1.2 u.2).1 *
      topCanonicalContourCoefficient a u.1.2 u.2‖) = _
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_fin, topVertexMultiplicity, topPlacedCoefficient,
    norm_mul, Complex.norm_natCast]
  ring

/-- Reindex the entire signed top contour series as the rooted
native fast contraction before evaluating a conserving jet. The test
weight is on the ordered rooted output, so it is preserved by the
incoming permutations. -/
theorem topPlacedCoefficient_tsum_eq_native {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    (W : RootedTopWord d → ℂ) (hW : ∀ w, ‖W w‖ ≤ ‖rootedTopWeight w‖) :
    (∑' u : TopCanonicalPlacement d, W (topContourPlacementDatum u.1.2 u.2).1 *
      topPlacedCoefficient a u) =
    ∑' w : RootedTopWord d, W w * (∏ j, fermiPhase (w.val j).2 (w.val j).1) *
      planeFastContribution 0 (planeBare a) d w.val := by
  let g (w : RootedTopWord d) := W w * ∏ j, fermiPhase (w.val j).2 (w.val j).1
  let f (i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d) :=
    planeTopWeightedWickDatum a Subtype.val g i.1 i.2
  have hf : Summable f := by
    apply h.of_norm_bounded
    intro i
    simp only [f, g, planeTopWeightedWickDatum, norm_mul, norm_prod, norm_fermiPhase_eq_one,
      Finset.prod_const_one, mul_one]
    gcongr
    exact hW i.2.1
  let E := Equiv.ofInjective _ (topPlacementOrderedDatum_injective (d := d))
  have hsupport : Function.support f ⊆ Set.range (topPlacementOrderedDatum (d := d)) := by
    intro i hi
    rcases i with ⟨s, R⟩
    have hn : planeWickTerm (planeCovariance 0 0) (planeBare a) R.1.val R.2 ≠ 0 := by
      intro hz
      apply hi
      simp only [f, planeTopWeightedWickDatum, planeRatio_bare, planePrepared_bare, hz, mul_zero]
    obtain ⟨⟨ends, u, σ⟩, hR⟩ := mem_range_topPlacedOrderingDatum_of_ne_zero a R hn
    exact ⟨⟨⟨⟨s, ends⟩, u⟩, σ⟩, congrArg (Sigma.mk s) hR⟩
  have hc := hf.comp_injective (topPlacementOrderedDatum_injective (d := d))
  have hcanonical (u : TopCanonicalPlacement d) :
      (∑' σ : TopContourRelabeling u.1.2, f (topPlacementOrderedDatum ⟨u, σ⟩)) =
        W (topContourPlacementDatum u.1.2 u.2).1 * topPlacedCoefficient a u := by
    have hp (σ : TopContourRelabeling u.1.2) :
        f (topPlacementOrderedDatum ⟨u, σ⟩) =
          W (topContourPlacementDatum u.1.2 u.2).1 * topCanonicalContourCoefficient a u.1.2 u.2 := by
      rw [topPlacedOrderingDatum_coefficient a ⟨u, σ⟩]
      simp only [f, g, planeTopWeightedWickDatum, planeRatio_bare, planePrepared_bare,
        topPlacementOrderedDatum_root, mul_assoc]
    simp_rw [hp]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
    simp only [Fintype.card_perm, Fintype.card_fin, topVertexMultiplicity, topPlacedCoefficient]
    ring
  have hnative (w : RootedTopWord d) (hw : Summable (fun v : Σ s, PlaneWickDatum (s + 1) d =>
      f ⟨v.1, w, v.2⟩)) :
      (∑' v : Σ s, PlaneWickDatum (s + 1) d, f ⟨v.1, w, v.2⟩) =
        g w * planeFastContribution 0 (planeBare a) d w.val := by
    rw [hw.tsum_sigma]
    have he (s : ℕ) : (∑' D : PlaneWickDatum (s + 1) d, f ⟨s, w, D⟩) =
        g w * planeRawConnectedOrder 0 (planeBare a) s d w.val := by
      rw [planeRawConnectedOrder, ← mul_assoc, ← tsum_mul_left]
      rfl
    simp_rw [he]
    rw [planeFastContribution, tsum_mul_left]
  let P : RootedTopWord d × (Σ s, PlaneWickDatum (s + 1) d) ≃
      (Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d) := {
    toFun i := ⟨i.2.1, i.1, i.2.2⟩
    invFun i := (i.2.1, ⟨i.1, i.2.2⟩)
    left_inv _ := rfl
    right_inv _ := rfl }
  have hP : Summable (f ∘ P) := hf.comp_injective P.injective
  calc
    _ = ∑' i : Σ u : TopCanonicalPlacement d, TopContourRelabeling u.1.2,
        f (topPlacementOrderedDatum i) := by
      calc
        _ = ∑' u : TopCanonicalPlacement d, ∑' σ : TopContourRelabeling u.1.2,
            f (topPlacementOrderedDatum ⟨u, σ⟩) := tsum_congr fun u => (hcanonical u).symm
        _ = _ := hc.tsum_sigma.symm
    _ = ∑' i : Set.range (topPlacementOrderedDatum (d := d)), f i.val := E.tsum_eq (fun i => f i.val)
    _ = ∑' i, f i := tsum_subtype_eq_of_support_subset hsupport
    _ = ∑' i : RootedTopWord d × (Σ s, PlaneWickDatum (s + 1) d), f (P i) :=
      (P.tsum_eq f).symm
    _ = _ := by
      calc
        _ = ∑' w : RootedTopWord d, ∑' v : Σ s, PlaneWickDatum (s + 1) d,
            f ⟨v.1, w, v.2⟩ := hP.tsum_prod
        _ = _ := tsum_congr fun w => hnative w (hP.prod_factor w)

end TiltedIsing.Impl.Reference.GMT17Printed
