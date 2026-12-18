-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition

/-!
# Simultaneous footprint budgets on the quotient

The proof of Proposition 3.12 [`prop:mixed-envelopes`] uses the overlap bound for all bad footprints at once.
Here the footprints are the actual dot-and-complete-wall patterns, and
the supports live on the physical transverse torus. The argument remains
valid when radius-two neighborhoods wrap or identify offsets.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Disjoint transverse supports have at most twenty-five radius-two
neighborhoods through any quotient square (the proof of Lemma 3.2 [`lem:footprint-overlap`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]).
Disjointness alone suffices; compatible defect supports are more separated. -/
theorem periodicFootprintNeighborhood_overlap {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} (D : ι → Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (v : TransverseTorus n Θ₁ Θ₂) :
    (Finset.univ.filter fun j => v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ (D j)).card ≤ 25 := by
  classical
  let J := Finset.univ.filter fun j => v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ (D j)
  have hit (j : ι) (hj : j ∈ J) :
      ∃ t ∈ footprintOffsets, ∃ x ∈ D j, v = x + QuotientAddGroup.mk t := by
    obtain ⟨x, hx, ht⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hj).2
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp ht
    exact ⟨t, ht, x, hx, he.symm⟩
  let f : J → footprintOffsets := fun j =>
    ⟨(hit j.val j.property).choose, (hit j.val j.property).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro i j he
    obtain ⟨x, hx, hvx⟩ := (hit i.val i.property).choose_spec.2
    obtain ⟨y, hy, hvy⟩ := (hit j.val j.property).choose_spec.2
    have ht : (hit i.val i.property).choose = (hit j.val j.property).choose :=
      congrArg Subtype.val he
    have hxy : x = y := by rw [ht] at hvx; exact add_right_cancel (hvx.symm.trans hvy)
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (hD hne) hx (hxy ▸ hy)
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, footprintOffsets_card, J] using hc

/-- A quotient tile determines its physical transverse column. Thus the
twenty-five-square bound controls actual tiles, not chosen lifts. -/
theorem periodicFootprintPattern_overlap {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : ι → Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : Pairwise (fun i j => Disjoint (D i) (D j))) (q : PeriodicTile n Θ₁ Θ₂) :
    (Finset.univ.filter fun j => q ∈ periodicFootprintPattern φ (D j)).card ≤ 25 := by
  classical
  by_cases hq : ∃ j, q ∈ periodicFootprintPattern φ (D j)
  · obtain ⟨j, hj⟩ := hq
    have hj' : q ∈ periodicFootprintTiles φ (D j) := by
      simpa only [← periodicFootprintPattern_coe, Finset.mem_coe] using hj
    obtain ⟨a, ha, hqa⟩ := hj'
    let v : TransverseTorus n Θ₁ Θ₂ := QuotientAddGroup.mk (transverseProjection a.val.1)
    apply le_trans (Finset.card_le_card (t :=
      Finset.univ.filter fun j => v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ (D j)) ?_)
      (periodicFootprintNeighborhood_overlap D hD v)
    intro i hi
    have hi' : q ∈ periodicFootprintTiles φ (D i) := by
      simpa only [← periodicFootprintPattern_coe, Finset.mem_coe] using (Finset.mem_filter.mp hi).2
    obtain ⟨b, hb, hqb⟩ := hi'
    have hv := φ.projectFace_transverse_eq a b (hqa.trans hqb.symm)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change QuotientAddGroup.mk (transverseProjection a.val.1) ∈ _
    rw [hv]
    exact hb.1
  · have hempty : (Finset.univ.filter fun j => q ∈ periodicFootprintPattern φ (D j)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hj => hq ⟨j, hj⟩
    rw [hempty]
    norm_num

/-- The simultaneous footprint mass is at most twenty-five times the
containing pattern size, exactly the estimate in the proof of Proposition 3.12 [`prop:mixed-envelopes`].
The containing pattern can be a union of enlarged footprints. -/
theorem periodicFootprintPattern_sum_card_le {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : ι → Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : Pairwise (fun i j => Disjoint (D i) (D j)))
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : ∀ j, periodicFootprintPattern φ (D j) ⊆ P) :
    (∑ j, ((periodicFootprintPattern φ (D j)).card : ℝ)) ≤ 25 * P.card := by
  classical
  let F := fun j => periodicFootprintPattern φ (D j)
  have hd : (∑ j, (F j).card) =
      ∑ q ∈ P, (Finset.univ.filter fun j => q ∈ F j).card := by
    calc
      _ = ∑ j, ∑ q ∈ P, if q ∈ F j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        have he : P.filter (fun q => q ∈ F j) = F j := by
          ext q
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨hP j h, h⟩⟩
        rw [← Finset.sum_filter, he]
        simp
      _ = ∑ q ∈ P, ∑ j, if q ∈ F j then 1 else 0 := Finset.sum_comm
      _ = _ := by simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hr : (∑ j, ((F j).card : ℝ)) =
      ∑ q ∈ P, ((Finset.univ.filter fun j => q ∈ F j).card : ℝ) := by exact_mod_cast hd
  calc
    _ = ∑ q ∈ P, ((Finset.univ.filter fun j => q ∈ F j).card : ℝ) := hr
    _ ≤ ∑ _q ∈ P, (25 : ℝ) := by
      apply Finset.sum_le_sum
      intro q _
      exact_mod_cast periodicFootprintPattern_overlap φ D hD q
    _ = _ := by simp [mul_comm]

end
end TiltedIsing.Impl.Lozenge
