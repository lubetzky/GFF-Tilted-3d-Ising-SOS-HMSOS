-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalEnvelopes
public import TiltedIsing.Impl.RG.FirstTreesCanonicalInputGeometry
import Mathlib.Tactic

/-! # Rooted comparison for both actual canonical input labels

The thin/fat labels in the proof of Proposition 5.12 [`prop:conditional-first-step`] are summed before the rooted
criterion is applied. They are not independent replacement patterns.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Monotonicity of the complete labelled support series, including all
orders and all attachment sums. -/
theorem firstTreeLabelledSupportSeries_mono {X : Type*}
    {b b' : Finset X → ℝ≥0∞} (hb : ∀ S, b S ≤ b' S)
    (k : X → X → ℝ≥0∞) (x : X) :
    firstTreeLabelledSupportSeries b k x ≤ firstTreeLabelledSupportSeries b' k x := by
  apply ENNReal.tsum_le_tsum
  intro r
  apply ENNReal.div_le_div_right
  apply ENNReal.tsum_le_tsum
  intro T
  apply ENNReal.tsum_le_tsum
  intro p
  unfold firstTreeParentSupportTerm
  split_ifs
  · exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod (fun i _ => hb (p i))) bot_le
  · exact le_rfl

/-- Aggregation of an extra finite input label is exact on every support
fiber, including fibers containing multiple original patterns. -/
theorem firstTreeSupportActivity_bool {P X : Type*}
    (support : P → Finset X) (activity : P × Bool → ℝ≥0∞) :
    firstTreeSupportActivity (fun p : P × Bool => support p.1) activity =
      firstTreeSupportActivity support (fun p => activity (p,false) + activity (p,true)) := by
  funext S
  let e : ((fun p : P × Bool => support p.1) ⁻¹' {S}) ≃
      (support ⁻¹' {S}) × Bool :=
    { toFun := fun p => (⟨p.val.1,p.property⟩,p.val.2)
      invFun := fun p => ⟨(p.1.val,p.2),p.1.property⟩
      left_inv := fun p => rfl
      right_inv := fun p => rfl }
  unfold firstTreeSupportActivity
  calc
    _ = ∑' p : (support ⁻¹' {S}) × Bool, activity (p.1.val,p.2) :=
      e.tsum_eq (fun p => activity (p.1.val,p.2))
    _ = _ := by
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro p
      simp [tsum_fintype,add_comm]

/-- Uniform labelled-tree summation transfers to the actual two-label
carrier whenever its two literal node activities obey their envelopes.
This is an internal comparison, with no assumption on support fibers. -/
theorem firstTreeCanonicalPatternSeries_le
    (activity : FirstTreeCanonicalInput → ℝ≥0∞)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β K : ℝ) (ξ : Ξ) (pressure : ℝ)
    (hthin : ∀ P, activity (P,false) ≤ firstTreeThinPatternActivity F β K P)
    (hfat : ∀ P, activity (P,true) ≤ firstTreeFatPatternActivity F β ξ pressure P)
    (k : HexVertex → HexVertex → ℝ≥0∞) (x : HexVertex) :
    firstTreePatternSeries
      (fun p : FirstTreeCanonicalInput =>
        (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
      activity k x ≤
    firstTreePatternSeries
      (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
      (firstTreeInputPatternActivity F β K ξ pressure) k x := by
  rw [firstTreePatternSeries_eq_supportSeries,firstTreePatternSeries_eq_supportSeries]
  rw [firstTreeSupportActivity_bool
    (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv) activity]
  apply firstTreeLabelledSupportSeries_mono _ k x
  intro S
  apply ENNReal.tsum_le_tsum
  intro P
  exact add_le_add (hthin P.val) (hfat P.val)

/-- Increasing the spatial exponent only increases the common endpoint
majorant. This permits choosing the internal spatial reserve last. -/
theorem firstTreeFastEndpointEdges_mono (D : FirstIntegrationCutoff)
    {a b : ℝ} (hab : a ≤ b) (x y : HexVertex) :
    firstTreeFastEndpointEdges D a x y ≤ firstTreeFastEndpointEdges D b x y := by
  have h (x y : HexVertex) :
      firstTreeFastWeightedEdges D a x y ≤ firstTreeFastWeightedEdges D b x y := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (firstIntegrationFastMajorant_nonneg D _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add (h x y) (h y x)) bot_le

end TiltedIsing.Impl.RG
