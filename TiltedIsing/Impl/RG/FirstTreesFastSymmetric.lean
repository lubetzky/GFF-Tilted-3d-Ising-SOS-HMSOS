-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesActualLabelledSeries
import Mathlib.Tactic

/-! # A common symmetric kernel paying both endpoint orientations

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Reflection of the lattice displacement shows that
the reversed fast-majorant row has the same finite norm. The symmetric
kernel also pays both black/white orientations of each tree edge.
-/

public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Symmetric edge majorant, including the factor for the two possible
black/white orientations of one contraction edge. -/
@[expose] noncomputable def firstTreeFastEndpointEdges (D : FirstIntegrationCutoff)
    (a : ℝ) (x y : HexVertex) : ℝ≥0∞ :=
  2*(firstTreeFastWeightedEdges D a x y + firstTreeFastWeightedEdges D a y x)

theorem firstTreeFastEndpointEdges_symm (D : FirstIntegrationCutoff)
    (a : ℝ) (x y : HexVertex) :
    firstTreeFastEndpointEdges D a x y = firstTreeFastEndpointEdges D a y x := by
  unfold firstTreeFastEndpointEdges
  rw [add_comm]

/-- Reversing a displacement has the same row sum on the whole
two-colour honeycomb carrier. No parity property of the covariance
or of its norm is assumed. -/
theorem firstTreeFastWeightedEdges_reverse_row (D : FirstIntegrationCutoff)
    (a : ℝ) (x : HexVertex) :
    (∑' y, firstTreeFastWeightedEdges D a y x) = ∑' y, firstTreeFastWeightedEdges D a x y := by
  let e : HexVertex ≃ HexVertex :=
    (Equiv.subLeft (x.1+x.1)).prodCongr (Equiv.refl Bool)
  have he (y : HexVertex) : (e y).1-x.1 = x.1-y.1 := by
    change (x.1+x.1-y.1)-x.1 = x.1-y.1
    abel
  have hw (y : HexVertex) : firstTreeFastWeightedEdges D a y x =
      firstTreeFastWeightedEdges D a x (e y) := by
    unfold firstTreeFastWeightedEdges
    rw [he]
  simp_rw [hw]
  exact e.tsum_eq (fun y => firstTreeFastWeightedEdges D a x y)

/-- Symmetrizing and paying both contraction orientations costs only
a factor four in the fixed row norm. -/
theorem firstTreeFastEndpointEdges_row_le (D : FirstIntegrationCutoff)
    (a G : ℝ) (hG : 0 ≤ G)
    (hrow : ∀ x, (∑' y, firstTreeFastWeightedEdges D a x y) ≤ ENNReal.ofReal G)
    (x : HexVertex) :
    (∑' y, firstTreeFastEndpointEdges D a x y) ≤ ENNReal.ofReal (4*G) := by
  simp only [firstTreeFastEndpointEdges, ENNReal.tsum_mul_left, ENNReal.tsum_add]
  rw [firstTreeFastWeightedEdges_reverse_row]
  calc
    _ ≤ 2*(ENNReal.ofReal G+ENNReal.ofReal G) :=
      mul_le_mul_of_nonneg_left (add_le_add (hrow x) (hrow x)) (by positivity)
    _ = _ := by rw [← two_mul, ← mul_assoc]; norm_num [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]

/-- The all-order labelled support series is small with a symmetric
kernel that includes both endpoint orientations. This kernel has a
fixed finite row norm before the large-beta limit is taken. -/
theorem firstTreeFastEndpointSupportSeries_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (D : FirstIntegrationCutoff) (hd : D.d.val < firstIntegrationBoundaryScale D.weights) :
    ∃ a G : ℝ, 0 < a ∧ 0 < G ∧
      (∀ x, (∑' y, firstTreeFastEndpointEdges D a x y) ≤ ENNReal.ofReal G) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
        ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
        firstTreeLabelledSupportSeries (firstTreeInputSupportActivity F β K ξ pressure)
          (firstTreeFastEndpointEdges D a) root ≤ ENNReal.ofReal ε := by
  obtain ⟨a,G,ha,hG,hrow⟩ := firstTreeFastWeightedEdges_finite D hd
  have hr := firstTreeFastEndpointEdges_row_le D a G hG.le hrow
  refine ⟨a,4*G,ha,by positivity,hr,?_⟩
  intro ε hε
  exact firstTreeActualLabelledSupportSeries_small F K pressure hP
    (firstTreeFastEndpointEdges D a) (4*G) (by positivity) hr ε hε

end TiltedIsing.Impl.RG
