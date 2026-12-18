-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartPhysicalEndpoint
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpointMass
import all TiltedIsing.Impl.Reference.GMT17NativeChartPhysicalEndpoint
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! # A linear spanning-tree cost for bare checkerboard words

The path through the consecutive offsets in each proper contour has
uniformly bounded cell edges. Using this path in the exact endpoint
norm keeps its exponential spatial weight geometric in the valence.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG

private theorem chartPositionNorm_le (x : Position) (b : ℝ) (hb : 0 ≤ b)
    (h : ‖rgIntegerDisplacement x‖ ≤ b) :
    momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤ 2 * b := by
  have hx : |(x.1 : ℝ)| ≤ b := by
    exact (le_max_left _ |(x.2 : ℝ)|).trans (by simpa [rgIntegerDisplacement, Prod.norm_def] using h)
  have hy : |(x.2 : ℝ)| ≤ b := by
    exact (le_max_right |(x.1 : ℝ)| _).trans (by simpa [rgIntegerDisplacement, Prod.norm_def] using h)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only
  have hxx := pow_le_pow_left₀ (abs_nonneg (x.1 : ℝ)) hx 2
  have hyy := pow_le_pow_left₀ (abs_nonneg (x.2 : ℝ)) hy 2
  rw [sq_abs] at hxx hyy
  nlinarith [sq_nonneg b]

private theorem chartContour_adjacent_norm_le (dir : Bool) {k : ℕ} (i j : Fin (2 * k))
    (h : (SimpleGraph.pathGraph (2 * k)).Adj i j) :
    ‖realPosition (contourOffset dir k i - contourOffset dir k j)‖ ≤ 1 := by
  rw [SimpleGraph.pathGraph_adj] at h
  have hq : |((i.val / 2 : ℕ) : ℝ) - ((j.val / 2 : ℕ) : ℝ)| ≤ 1 := by
    have hq' : |((i.val / 2 : ℕ) : ℤ) - ((j.val / 2 : ℕ) : ℤ)| ≤ 1 := by
      apply abs_le.mpr
      rcases h with h | h <;> omega
    exact_mod_cast hq'
  have hr : |((i.val % 2 : ℕ) : ℝ) - ((j.val % 2 : ℕ) : ℝ)| ≤ 1 := by
    have hr' : |((i.val % 2 : ℕ) : ℤ) - ((j.val % 2 : ℕ) : ℤ)| ≤ 1 := by
      apply abs_le.mpr
      omega
    exact_mod_cast hr'
  cases dir <;>
    simp [contourOffset, transverseDirection, bondDirection, realPosition, e₁, e₂,
      Prod.norm_def, max_le_iff] <;> push_cast
  · exact ⟨hq, hr⟩
  · exact ⟨hr, hq⟩

private theorem chartPlaquette_adjacent_norm_le (i j : Fin 4) :
    ‖realPosition (plaquetteOffset i - plaquetteOffset j)‖ ≤ 1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [realPosition, plaquetteOffset, e₁, e₂, Prod.norm_def]

private theorem chartContour_path_cost_le {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s)
    (γ : Fin n → Fin 4) (x offset : Fin n → Position) (t : Position)
    (σ : Equiv.Perm (Fin n)) (hx : ∀ i, chartCellSite (γ i) (x i) = t + offset (σ i))
    (hstep : ∀ i j, (SimpleGraph.pathGraph n).Adj i j →
      ‖realPosition (offset i - offset j)‖ ≤ 1) :
    conditionalRGPositionTreeLength s x ≤ (n : ℝ) * Real.sqrt (4 * s) := by
  classical
  let G := (SimpleGraph.pathGraph n).map σ.symm.toEmbedding
  letI instChartAdj : DecidableRel G.Adj := Classical.decRel _
  have hG : G.IsTree := (SimpleGraph.Iso.map σ.symm _).isTree_iff.mp
    (SimpleGraph.isTree_pathGraph.mpr hn.ne')
  have hcard : G.edgeFinset.card ≤ n := by
    have he := hG.card_edgeFinset
    rw [Fintype.card_fin] at he
    omega
  have hcost (i j : Fin n) (hij : G.Adj i j) :
      conditionalRGScaledEdgeLength s (x i) (x j) ≤ Real.sqrt (4 * s) := by
    have hpath : (SimpleGraph.pathGraph n).Adj (σ i) (σ j) := by
      have hm := (SimpleGraph.Iso.map σ.symm (SimpleGraph.pathGraph n)).map_rel_iff
        (a := σ i) (b := σ j)
      apply hm.mp
      simpa [G] using hij
    have hd : ‖realPosition (chartCellSite (γ i) (x i) - chartCellSite (γ j) (x j))‖ ≤ 1 := by
      rw [hx i, hx j, add_sub_add_left_eq_sub]
      exact hstep _ _ hpath
    have hcell := (chartCellDistance_le (γ i) (γ j) (x i) (x j)).trans
      (add_le_add_left hd 1)
    have hm := chartPositionNorm_le (x i - x j) 2 (by norm_num)
      (by norm_num at hcell; exact hcell)
    unfold conditionalRGScaledEdgeLength
    simp only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at hm
    apply Real.sqrt_le_sqrt
    convert mul_le_mul_of_nonneg_left hm hs using 1
    ring
  calc
    _ ≤ conditionalRGPositionTreeCost s x G :=
      initialEndpoint_positionTreeLength_le s x G hG
    _ = ∑ e ∈ G.edgeFinset, initialEndpoint_scaledSym2Cost s x e :=
      initialEndpoint_positionTreeCost_eq s x G
    _ ≤ ∑ _e ∈ G.edgeFinset, Real.sqrt (4 * s) := by
      apply Finset.sum_le_sum
      intro e he
      induction e using Sym2.inductionOn with
      | hf i j =>
        exact hcost i j (SimpleGraph.mem_edgeFinset.mp he)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.sqrt_nonneg _)

/-- The source minimum-tree length grows at most linearly with the
valence of every nonzero bare word in the folded cell. -/
theorem chartPhysicalBare_treeLength_le (a : ℝ) (k : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (γ : Fin (2 * (k + 1)) → Fin 4) (x : Fin (2 * (k + 1)) → Position)
    (h : (chartPhysicalBare a).kernel _ γ x ≠ 0) :
    conditionalRGPositionTreeLength s x ≤
      ((2 * (k + 1) : ℕ) : ℝ) * Real.sqrt (4 * s) := by
  let y := fun i => chartCellSite (γ i) (x i)
  have hg : chartBareGeometry a k y ≠ 0 := by
    intro hz
    apply h
    rw [← RenormalizedQuasiparticleInteraction.toJetKernel_zeroJets _ _ (by omega),
      chartPhysicalBare_toJetKernel, chartCellBare_value]
    simp [y] at hz
    rw [hz, mul_zero, zero_mul]
  rcases k with _ | _ | k
  · exact (hg rfl).elim
  · obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hg)
    obtain ⟨σ, hσ⟩ := chartWordGeometry_match hi
    exact chartContour_path_cost_le (by omega) s hs γ x plaquetteOffset
      (y 0 - plaquetteOffset i) σ (fun j => (hσ j).symm)
      (fun i j _ => chartPlaquette_adjacent_norm_le i j)
  · obtain ⟨dir, _, hdir⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hdir)
    obtain ⟨σ, hσ⟩ := chartWordGeometry_match hi
    exact chartContour_path_cost_le (by omega) s hs γ x (contourOffset dir (k + 3))
      (y 0 - contourOffset dir (k + 3) i) σ (fun j => (hσ j).symm)
      (chartContour_adjacent_norm_le dir)

end TiltedIsing.Impl.Reference.GMT17Native
