-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison
public import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
public import TiltedIsing.Impl.RG.TorusFirstStepPatternSystole
import TiltedIsing.Impl.RG.TorusFatTransformationLocality
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic

/-! # Small planar inputs and their canonical torus coefficients -/

public section
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge

private theorem honeycomb_step_norm_le_one {x y : HexVertex} (h : honeycomb.Adj x y) :
    ‖jetShellSite x.1 - jetShellSite y.1‖ ≤ 1 := by
  have forward {a b : HexVertex} (hf : honeycombForward a b) :
      ‖jetShellSite a.1 - jetShellSite b.1‖ ≤ 1 := by
    obtain ⟨_, _, i, hi⟩ := hf
    rw [hi]
    fin_cases i <;>
      norm_num [jetShellSite, Complex.norm_def, Complex.normSq_apply, honeycombNeighborCoord]
  rcases h with h | h
  · exact forward h
  · rw [norm_sub_rev]
    exact forward h

private theorem honeycomb_walk_norm_le_length {S : Set HexVertex} {x y : S}
    (p : (honeycomb.induce S).Walk x y) :
    ‖jetShellSite x.val.1 - jetShellSite y.val.1‖ ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    simpa only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_comm] using
      (norm_sub_le_norm_sub_add_norm_sub (jetShellSite a.val.1) (jetShellSite b.val.1) (jetShellSite c.val.1)).trans
        (add_le_add (honeycomb_step_norm_le_one e) ih)

/-- The neighbor-buffered chart of an actual connected planar pattern
has diameter at most twice its number of dimers plus one. -/
theorem torusFirstStep_planarPattern_liftChart_diameter
    (P : RGPlanarPattern) (x y : HexCoord)
    (hx : x ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P))
    (hy : y ∈ torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P)) :
    ‖jetShellSite x - jetShellSite y‖ ≤ 2 * (rgPlanarPatternSize P : ℝ) + 1 := by
  classical
  let S := rgPlanarPatternSupportFinset P
  have near (z : HexCoord) (hz : z ∈ torusFirstTreesLiftChart S) :
      ∃ a ∈ S, ‖jetShellSite z - jetShellSite a.1‖ ≤ 1 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_union.mp hv with h | h
    · exact ⟨v, h, by simp⟩
    · obtain ⟨a, ha, hv⟩ := Finset.mem_biUnion.mp h
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have h : honeycomb.Adj a (lozengeNeighbor a i) := by
        rcases a with ⟨p, b⟩
        cases b
        · exact (honeycomb_adj_white_iff p _).mpr ⟨i, rfl⟩
        · exact (honeycomb_adj_black_iff p _).mpr ⟨i, rfl⟩
      exact ⟨a, ha, honeycomb_step_norm_le_one h.symm⟩
  obtain ⟨a, ha, hax⟩ := near x hx
  obtain ⟨b, hb, hby⟩ := near y hy
  have hG : (honeycomb.induce (S : Set HexVertex)).Connected := by
    change (honeycomb.induce (rgPlanarPatternSupportFinset P : Set HexVertex)).Connected
    rw [rgPlanarPatternSupportFinset_coe]
    exact P.2.2.2
  obtain ⟨p⟩ := hG.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have hp : p.bypass.length < S.card := by
    have hc : Fintype.card ↥(S : Set HexVertex) = S.card :=
      (Fintype.card_congr (Equiv.refl ↥S)).trans (Fintype.card_coe S)
    exact hc ▸ p.bypass_isPath.length_lt
  have hsize : S.card = 2 * rgPlanarPatternSize P := rgPlanarPatternSupportFinset_card P
  have hlen : (p.bypass.length : ℝ) + 1 ≤ 2 * (rgPlanarPatternSize P : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (hsize ▸ hp))
  have hab := honeycomb_walk_norm_le_length p.bypass
  calc
    _ ≤ ‖jetShellSite x - jetShellSite a.1‖ + ‖jetShellSite a.1 - jetShellSite y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖jetShellSite x - jetShellSite a.1‖ +
        (‖jetShellSite a.1 - jetShellSite b.1‖ + ‖jetShellSite b.1 - jetShellSite y‖) :=
      add_le_add (le_refl _) (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ _ := by
      rw [norm_sub_rev (jetShellSite b.1) (jetShellSite y)]
      linarith

/-- Every planar input below the size cutoff and with its diameter
below the shortest period has an embedded copy with its exact planar
coefficient. The size bound therefore identifies which inputs can
require the exceptional reserve (Definition 4.3 [`def:rg-admissible`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_planarPattern_commonCoefficient_of_shortestPeriod
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (P : RGPlanarPattern) (N : ℝ)
    (hperiod : ∀ p ∈ rgPeriodLattice T.basis, p ≠ 0 → N ≤ ‖jetShellSite p‖)
    (hdiam : 2 * (rgPlanarPatternSize P : ℝ) + 1 < N)
    (hsmall : (rgPlanarPatternSize P : ℝ) < F.cstar * (T.scale : ℝ)) :
    let S := rgPlanarPatternSupportFinset P
    let Γ := rgPeriodLattice T.basis
    Set.InjOn (QuotientAddGroup.mk' Γ) (torusFirstTreesLiftChart S : Set HexCoord) ∧
    ∃ hi : Set.InjOn (quotientHex Γ) (S : Set HexVertex),
      F.torusCoefficient β ξ T hT (torusFirstTrees_projectPlanarPattern T P hi) =
        F.planarCoefficient β ξ P := by
  classical
  intro S Γ
  have hchart : Set.InjOn (QuotientAddGroup.mk' Γ) (torusFirstTreesLiftChart S : Set HexCoord) := by
    intro x hx y hy hxy
    by_contra hne
    have hsub := hperiod (x - y) (QuotientAddGroup.eq_iff_sub_mem.mp hxy) (sub_ne_zero.mpr hne)
    have he : jetShellSite (x - y) = jetShellSite x - jetShellSite y := by
      apply Complex.ext <;> simp [jetShellSite, Int.cast_sub]
    rw [he] at hsub
    exact (not_le_of_gt hdiam)
      (hsub.trans (torusFirstStep_planarPattern_liftChart_diameter P x y hx hy))
  have hi : Set.InjOn (quotientHex Γ) (S : Set HexVertex) := by
    intro x hx y hy he
    have hmem {z : HexVertex} (hz : z ∈ S) : z.1 ∈ torusFirstTreesLiftChart S :=
      Finset.mem_image.mpr ⟨z, Finset.mem_union_left _ hz, rfl⟩
    obtain ⟨_, hc⟩ := (quotientHex_eq_iff Γ x y).mp he
    exact Prod.ext (hchart (hmem hx) (hmem hy) (congrArg Prod.fst he)) hc
  refine ⟨hchart, hi, torusFirstTrees_projectedCoefficient_of_liftChart F T hT β hβ ξ hξ P
    hi hchart ?_⟩
  apply lt_of_le_of_lt _ hsmall
  exact_mod_cast ((Finset.card_image_le (s := rgPlanarPatternEdges P)
    (f := rgPlanarEdgeOrbit T)).trans_eq (rgPlanarPatternEdges_card P))

/-- A single linear size threshold works for the bulk and torus
exceptions over the entire admissible family. Every planar pattern
below the threshold projects with the same coefficient, while every
torus pattern below it has the registered common-bulk lift. -/
theorem torusFirstStep_exceptionalInitial_commonSizeThreshold
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) :
    ∃ a : ℝ, 0 < a ∧ a ≤ F.cstar ∧
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori) (β : ℝ) (hβ : β ∈ F.betaRange)
        (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (P : RGPlanarPattern),
      (rgPlanarPatternSize P : ℝ) < a * (T.scale : ℝ) →
      ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset P : Set HexVertex),
        F.torusCoefficient β ξ T hT (torusFirstTrees_projectPlanarPattern T P hi) =
          F.planarCoefficient β ξ P := by
  let K := F.shapeConstant
  let a := min F.cstar (18 * K)⁻¹
  have hK : 0 < K := F.shapeConstant_pos
  have ha : 0 < a := lt_min F.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) hK))
  refine ⟨a, ha, min_le_left _ _, ?_⟩
  intro T hT β hβ ξ hξ P hsmall
  let N := (T.scale : ℝ) / (6 * K)
  have hperiod p (hp : p ∈ rgPeriodLattice T.basis) (hn : p ≠ 0) : N ≤ ‖jetShellSite p‖ := by
    have hlo := rgPeriodDistance_lower_of_shape T K hK (F.bounded_shape T hT) p hp hn
    have hup := (periodDistance_comparison true (realHex p) 0).2
    let z := realHex p
    have hnrm : ‖jetShellSite p‖ = momentumNorm z := by
      simp [z, realHex, jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
    have hx : |z.1| ≤ momentumNorm z :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg z.2])
    have hy : |z.2| ≤ momentumNorm z :=
      (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by rw [sq_abs]; nlinarith [sq_nonneg z.1])
    rw [hnrm]
    have hupper : periodDistance true (realHex p) 0 ≤ 2 * momentumNorm z := by
      apply hup.trans
      simpa only [coordinateLength, sub_zero, two_mul] using add_le_add hx hy
    have hdiv : (T.scale : ℝ) / (3 * K) = 2 * N := by dsimp [N]; ring
    rw [hdiv] at hlo
    linarith [hlo.trans hupper]
  have hpositive : 1 ≤ (rgPlanarPatternSize P : ℝ) := by
    rw [← rgPlanarPatternEdges_card P]
    obtain ⟨e, he⟩ := P.nonempty
    exact_mod_cast (Finset.card_pos.mpr ⟨e, P.2.1.mem_toFinset.mpr he⟩)
  have hbound : (rgPlanarPatternSize P : ℝ) < (T.scale : ℝ) / (18 * K) := by
    rw [div_eq_inv_mul]
    exact hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hdiv : (T.scale : ℝ) / (18 * K) = N / 3 := by dsimp [N]; ring
  rw [hdiv] at hbound
  exact (torusFirstStep_planarPattern_commonCoefficient_of_shortestPeriod F T hT β hβ ξ hξ
    P N hperiod (by linarith) (hsmall.trans_le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))).2

/-- The small torus inputs used in the lifted image comparison lie below
both the common-coefficient cutoff and the winding systole. The factor
`18` is the stronger chart-injectivity threshold used for the planar inputs. -/
theorem torusFirstStep_regularInitial_isContractible
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) <
      min F.cstar (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    (rgTorusPatternSize P : ℝ) < F.cstar * (T.scale : ℝ) ∧
      ¬ rgTorusPatternNoncontractible P := by
  refine rgTorusPattern_contractible_of_lt_commonThreshold F.shapeConstant F.cstar
    F.shapeConstant_pos (F.bounded_shape T hT) P (hsmall.trans_le ?_)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply min_le_min_left
  rw [one_div]
  exact inv_anti₀ (mul_pos (by norm_num) F.shapeConstant_pos) (by linarith [F.shapeConstant_pos])

end TiltedIsing.Impl.RG
