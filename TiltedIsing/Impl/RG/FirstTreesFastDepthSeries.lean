-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesActualDepthSeries
public import TiltedIsing.Impl.RG.FirstIntegrationFastDecayNode
import Mathlib.Tactic

/-! # Explicit rooted series with the actual fast-kernel majorant

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The edge row norm is constructed from the compiled fast
Fourier decay theorem, with the two honeycomb colors counted explicitly.
It is fixed before beta is increased and need not be small.
-/

public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Positive weighted edges on honeycomb triangles. The displacement
uses the same lattice coordinates as the actual fast Fourier kernel. -/
@[expose] noncomputable def firstTreeFastWeightedEdges (D : FirstIntegrationCutoff)
    (a : ℝ) (x y : HexVertex) : ℝ≥0∞ :=
  ENNReal.ofReal (firstIntegrationTreeSpatialWeight a (y.1-x.1) *
    firstIntegrationFastMajorant D (y.1-x.1))

private theorem weighted_hex_row_sum (g : (ℤ × ℤ) → ℝ)
    (hg : ∀ z, 0 ≤ g z) (hs : Summable g) (x : HexVertex) :
    (∑' y : HexVertex, ENNReal.ofReal (g (y.1-x.1))) =
      ENNReal.ofReal (2*∑' z, g z) := by
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype,Finset.sum_const,Fintype.card_bool,nsmul_eq_mul, Nat.cast_ofNat]
  rw [ENNReal.tsum_mul_left]
  have he : (∑' z : ℤ × ℤ, ENNReal.ofReal (g (z-x.1))) =
      ∑' z, ENNReal.ofReal (g z) := by
    exact (Equiv.subRight x.1).tsum_eq (fun z => ENNReal.ofReal (g z))
  rw [he,← ENNReal.ofReal_tsum_of_nonneg hg hs,ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Actual transformed fast contractions have a finite weighted edge
row norm on the complete honeycomb carrier, uniformly in the root. -/
theorem firstTreeFastWeightedEdges_finite (D : FirstIntegrationCutoff)
    (hd : D.d.val < firstIntegrationBoundaryScale D.weights) :
    ∃ a G : ℝ, 0 < a ∧ 0 < G ∧
      (∀ x, (∑' y, firstTreeFastWeightedEdges D a x y) ≤ ENNReal.ofReal G) := by
  obtain ⟨a,ha,hfast⟩ := firstIntegrationFastKernel_weightedSummable D hd
  have hs₀ := firstIntegrationFastMajorant_summable_of_fastKernel D a ha.le hfast
  have hs : Summable (fun z => firstIntegrationTreeSpatialWeight a z *
      firstIntegrationFastMajorant D z) := by
    apply (hs₀.mul_left (Real.exp a)).of_nonneg_of_le
      (fun z => mul_nonneg (Real.exp_pos _).le (firstIntegrationFastMajorant_nonneg D z))
    intro z
    exact (mul_le_mul_of_nonneg_right (firstIntegrationTreeSpatialWeight_le a ha.le z)
      (firstIntegrationFastMajorant_nonneg D z)).trans_eq (mul_assoc _ _ _)
  let G := 2*(∑' z, firstIntegrationTreeSpatialWeight a z*firstIntegrationFastMajorant D z)+1
  have hg (z : ℤ × ℤ) :
      0 ≤ firstIntegrationTreeSpatialWeight a z*firstIntegrationFastMajorant D z :=
    mul_nonneg (Real.exp_pos _).le (firstIntegrationFastMajorant_nonneg D z)
  have hsum : 0 ≤ ∑' z, firstIntegrationTreeSpatialWeight a z*firstIntegrationFastMajorant D z := tsum_nonneg hg
  refine ⟨a,G,ha,by dsimp [G]; linarith,?_⟩
  intro x
  simp only [firstTreeFastWeightedEdges]
  rw [weighted_hex_row_sum _ hg hs]
  apply ENNReal.ofReal_le_ofReal
  dsimp [G]
  linarith

/-- The actual fast covariance's weighted majorant and actual admissible
input activities give an arbitrarily small explicit rooted-tree series.
The kernel and spatial exponent precede beta and its large-beta limit. -/
theorem firstTreeFastActualDepthSeries_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (D : FirstIntegrationCutoff) (hd : D.d.val < firstIntegrationBoundaryScale D.weights) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
        ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : HexVertex,
        (∑' S : {S : Finset HexVertex // root ∈ S},
          ⨆ h, ∑' t : FirstTreeDepthCarrier HexVertex h S.val,
            firstTreeDepthTerm (firstTreeInputSupportActivity F β K ξ pressure)
              (firstTreeFastWeightedEdges D a) h S.val t) ≤ ENNReal.ofReal ε := by
  obtain ⟨a,G,ha,hG,hrow⟩ := firstTreeFastWeightedEdges_finite D hd
  exact ⟨a,ha,fun ε hε => firstTreeActualDepthSeries_small F K pressure hP
    (firstTreeFastWeightedEdges D a) G hG.le hrow ε hε⟩

end TiltedIsing.Impl.RG
