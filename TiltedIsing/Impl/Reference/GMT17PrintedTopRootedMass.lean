-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopRemainder
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopRemainder
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopDatumMass
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopProbeMass
import Mathlib.Tactic

/-! # Absolute first-shell mass on all rooted two- and four-leg words

This bound is used to compare the first printed shell with the native
top contraction. It keeps the connected Pfaffian intact. The sum
includes all external colors and the first displacement moment.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- A complete outgoing word in the root convention of (6.17), p. 49. -/
abbrev RootedTopWord (d : ℕ) := {w : Fin (2 * (d + 1)) → Leg // (w 0).1 = 0}

/-- The first displacement reserve for the horizontal derivative of
(6.17), (6.21), p. 49. The constant also controls the undifferentiated
Fourier coefficient in (6.33), p. 51. -/
noncomputable def rootedTopWeight {d : ℕ} (w : RootedTopWord d) : ℂ :=
  ((1 + ‖realPosition (w.val 1).1‖ : ℝ) : ℂ)

private theorem rootedTopWeight_le_support {s d : ℕ}
    (w : RootedTopWord d) (D : PlaneWickDatum s d) :
    ‖rootedTopWeight w‖ ≤
      planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D w.val)) := by
  let U := Finset.univ.biUnion (planeTopDatumSupport D w.val)
  let p : Leg → ℝ × ℝ := realPosition ∘ Prod.fst
  have hpos (i : Fin (2 * (d + 1))) : realPosition (w.val i).1 ∈ U.image p :=
    Finset.mem_image.mpr ⟨w.val i, planeTopDatum_external_mem_union D w.val i, rfl⟩
  have hdist := Metric.dist_le_diam_of_mem (Finset.finite_toSet _).isBounded
    (SetLike.mem_coe.mpr (hpos 1)) (SetLike.mem_coe.mpr (hpos 0))
  rw [planeTopDist_eq, w.property, sub_zero] at hdist
  rw [rootedTopWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact add_le_add_right hdist 1

/-- One bare radius controls the absolute sum of the complete signed
Wick weights at every rooted two- and four-leg word, with one spatial
moment. This uses the positive support-tree bound only for the internal
comparison of the top contraction from (6.52), p. 54. -/
theorem rootedTopWick_norm_summable :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ d ≤ 1,
      Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
        ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖) := by
  obtain ⟨R, hR, M, hM, hM₀, hdatum⟩ := planeTopWeightedWickDatum_tree_bound_of_moment
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have h16R : 1 ≤ 16 * R := by linarith
  obtain ⟨r, B, hr, hB, horder⟩ := planeTopRootedSupportOrder_geometric (16 * R) h16R 1 M hM hM₀
  refine ⟨r, hr, fun a ha d hd => ?_⟩
  refine summable_geometric_sigma
    (fun s (i : RootedTopWord d × PlaneWickDatum (s + 1) d) =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight s i‖)
    (fun _ _ => norm_nonneg _) (q := 1 / 2) (by norm_num) (by norm_num)
    (B := (4 * B) * |bareCoordinate a|) ?_
  intro s U
  apply bareProbe_sum_le a R hR₀ M B hB hd Subtype.val rootedTopWeight
    Subtype.val_injective (fun γ => horder a ha (0, γ) s) _ U
  intro x D
  exact wick_norm_le_bareTuple a R hR₀ M Subtype.val rootedTopWeight x D x.property
    (hdatum a Subtype.val rootedTopWeight x D (rootedTopWeight_le_support x D))

private theorem rootedTopWick_tsum_order (a : ℝ) {d : ℕ} (w : RootedTopWord d) (s : ℕ) :
    (∑' D : PlaneWickDatum (s + 1) d,
      planeTopWeightedWickDatum a Subtype.val rootedTopWeight s (w, D)) =
      rootedTopWeight w * planeRawConnectedOrder 0 (planeBare a) s d w.val := by
  rw [planeRawConnectedOrder, ← mul_assoc, ← tsum_mul_left]
  rfl

private theorem rootedTopWick_tsum_orders (a : ℝ) {d : ℕ} (w : RootedTopWord d)
    (h : Summable (fun v : (Σ s, PlaneWickDatum (s + 1) d) =>
      planeTopWeightedWickDatum a Subtype.val rootedTopWeight v.1 (w, v.2))) :
    (∑' v : (Σ s, PlaneWickDatum (s + 1) d),
      planeTopWeightedWickDatum a Subtype.val rootedTopWeight v.1 (w, v.2)) =
      rootedTopWeight w * planeFastContribution 0 (planeBare a) d w.val := by
  rw [h.tsum_sigma]
  simp_rw [rootedTopWick_tsum_order]
  rw [planeFastContribution, tsum_mul_left]

private theorem summable_rooted_fibers {A : Type*} {D : ℕ → Type*}
    {f : (Σ s, A × D s) → ℂ} (h : Summable f) :
    (∀ w : A, Summable (fun v : (Σ s, D s) => f ⟨v.1, w, v.2⟩)) ∧
      Summable (fun w : A => ∑' v : (Σ s, D s), f ⟨v.1, w, v.2⟩) := by
  let E : A × (Σ s, D s) ≃ (Σ s, A × D s) := {
    toFun := fun i => ⟨i.2.1, i.1, i.2.2⟩
    invFun := fun i => (i.2.1, ⟨i.1, i.2.2⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hf : Summable (f ∘ E) := h.comp_injective E.injective
  exact ⟨hf.prod_factor, hf.prod⟩

private theorem rootedTopFastKernel_weighted_summable_of_datum {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖)) :
    Summable (fun w : RootedTopWord d =>
      rootedTopWeight w * planeFastContribution 0 (planeBare a) d w.val) := by
  let f (i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d) :=
    planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2
  have hf : Summable f := Summable.of_norm h
  obtain ⟨hw, htotal⟩ := summable_rooted_fibers hf
  exact htotal.congr (fun w => rootedTopWick_tsum_orders a w (hw w))

/-- Taking the native coefficient at every rooted word preserves
the weighted summability of the full first-shell series from
(6.52), p. 54. -/
theorem rootedTopFastKernel_weighted_summable :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ d ≤ 1,
      Summable (fun w : RootedTopWord d =>
        rootedTopWeight w * planeFastContribution 0 (planeBare a) d w.val) := by
  obtain ⟨r, hr, hmass⟩ := rootedTopWick_norm_summable
  exact ⟨r, hr, fun a ha d hd => rootedTopFastKernel_weighted_summable_of_datum (hmass a ha d hd)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
