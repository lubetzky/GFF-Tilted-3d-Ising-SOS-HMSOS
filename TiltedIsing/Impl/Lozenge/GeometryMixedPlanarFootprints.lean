-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedBudgetPremise

/-! # Simultaneous planar footprint mass

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: the physical-plaquette overlap bound controls
the sum of the actual projected footprint sizes, including multiplicity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Reindex the physical overlap estimate without choosing extra pattern labels. -/
theorem planarFootprintPattern_overlap {ι : Type*} [Fintype ι]
    (φ : PlanarFootprintReference) (D : ι → Finset Square)
    (hsep : ∀ i j, i ≠ j → ¬ footprintIncompatible (D i) (D j))
    (e : HexVertex × HexVertex) :
    (Finset.univ.filter fun j => e ∈ footprintStackPattern φ.spin (D j)).card ≤ 25 := by
  classical
  let J := Finset.univ.filter fun j => e ∈ footprintStackPattern φ.spin (D j)
  by_cases hn : J.Nonempty
  · obtain ⟨j,hj⟩ := hn
    have he : e ∈ footprintTileSet φ.spin (nbhd2 (D j : Set Square)) := by
      rw [← footprintStackPattern_coe φ.spin
        (footprintStack_graph φ.spin φ.monotone (φ.ends 2))]
      exact (Finset.mem_filter.mp hj).2
    obtain ⟨q,hq,rfl⟩ := he
    let a := Fintype.equivFin ι
    let D' := fun i => D (a.symm i)
    have hs : PairwiseSeparatedSupports D' := by
      intro i k hik x hx y hy hxy
      exact hsep _ _ (fun he => hik (a.symm.injective he)) ⟨x,hx,y,hy,hxy⟩
    let f : J → footprintOverlapFamily φ.spin D' q := fun i =>
      ⟨a i.val, by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hi : surfacePlaquetteEdge φ.spin q ∈
            footprintTileSet φ.spin (nbhd2 (D i.val : Set Square)) := by
          rw [← footprintStackPattern_coe φ.spin
            (footprintStack_graph φ.spin φ.monotone (φ.ends 2))]
          exact (Finset.mem_filter.mp i.property).2
        obtain ⟨r,hr,he⟩ := hi
        have hrq : r = q := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1 he
        simpa only [D', Equiv.symm_apply_apply, hrq] using hr⟩
    have hf : Function.Injective f := by
      intro i k he
      exact Subtype.ext (a.injective (congrArg Subtype.val he))
    have hc := Fintype.card_le_of_injective f hf
    have hb := (footprintOverlap_blockCount φ.spin D' hs q).2
    have hc' : J.card ≤ (footprintOverlapFamily φ.spin D' q).card := by simpa using hc
    exact hc'.trans hb
  · have hj : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change J.card ≤ 25
    rw [hj]
    norm_num

/-- Sum the twenty-five-fold overlap bound over the containing pattern. -/
theorem planarFootprintPattern_sum_card_le {ι : Type*} [Fintype ι]
    (φ : PlanarFootprintReference) (D : ι → Finset Square)
    (hsep : ∀ i j, i ≠ j → ¬ footprintIncompatible (D i) (D j))
    (P : Finset (HexVertex × HexVertex))
    (hP : ∀ j, footprintStackPattern φ.spin (D j) ⊆ P) :
    (∑ j, ((footprintStackPattern φ.spin (D j)).card : ℝ)) ≤ 25 * P.card := by
  classical
  let T := fun j => footprintStackPattern φ.spin (D j)
  have heq : (∑ j, (T j).card) =
      ∑ e ∈ P, (Finset.univ.filter fun j => e ∈ T j).card := by
    calc
      _ = ∑ j, ∑ e ∈ P, if e ∈ T j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        have hf : P.filter (fun e => e ∈ T j) = T j := by
          ext e
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨hP j h,h⟩⟩
        rw [← Finset.sum_filter, hf]
        simp
      _ = ∑ e ∈ P, ∑ j, if e ∈ T j then 1 else 0 := Finset.sum_comm
      _ = _ := by simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have heq' : (∑ j, ((T j).card : ℝ)) =
      ∑ e ∈ P, ((Finset.univ.filter fun j => e ∈ T j).card : ℝ) := by exact_mod_cast heq
  rw [heq']
  calc
    _ ≤ ∑ _e ∈ P, (25 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      exact_mod_cast planarFootprintPattern_overlap φ D hsep e
    _ = _ := by simp [mul_comm]

end
end TiltedIsing.Impl.Lozenge
