-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowSupport
public import TiltedIsing.Impl.Reference.GMT17NativeTopClippedReadout
import all TiltedIsing.Impl.Reference.GMT17NativeTopClipping
import Mathlib.Tactic

/-! # Reindexing a clipped native top coefficient

Anchoring a nonempty output permits the complete tuple of input
supports to be summed on one fixed lattice window. The restriction
preserves the signed summand and the order of the insertion slots.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster GMT20Parameters
open scoped ENNReal

private theorem sum_supportTuples_image {α β A : Type*} [DecidableEq α] [DecidableEq β]
    [AddCommMonoid A] {r : ℕ} (W : Finset α) (f : α → β) (hf : Set.InjOn f (W : Set α))
    (F : (Fin r → Finset β) → A) :
    (∑ τ ∈ Fintype.piFinset (fun _ : Fin r => (W.image f).powerset), F τ) =
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin r => W.powerset), F (fun i => (τ i).image f) := by
  classical
  symm
  refine Finset.sum_nbij (fun (τ : Fin r → Finset α) i => (τ i).image f) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro τ hτ
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_powerset.mpr (Finset.image_subset_image
        (Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hτ i)))
  · intro τ hτ σ hσ h
    funext i
    exact (Finset.image_injOn_powerset_of_injOn hf) (Fintype.mem_piFinset.mp hτ i)
      (Fintype.mem_piFinset.mp hσ i) (congrFun h i)
  · intro τ hτ
    have h (i : Fin r) : ∃ S ∈ W.powerset, S.image f = τ i :=
      (Finset.image_surjOn_powerset (s := W) (f := f)) (Fintype.mem_piFinset.mp hτ i)
    choose σ hσ hσeq using h
    exact ⟨σ, Fintype.mem_piFinset.mpr hσ, funext hσeq⟩

/-- One signed summand of the top-shell coefficient with the input
supports reduced from a fixed lattice window. -/
noncomputable def topWindowTerm (n : ℕ) (v : ℝ) (k : ℕ)
    (S : Finset (Fin (2 * (2 * pairCount n)))) (τ : Fin (k + 1) → Finset (Leg × Bool)) : ℂ :=
  (monomialBasis (2 * pairCount n)).coord S
    (topTupleTerm n v k (fun i => (τ i).image (reduceChargedLeg n)))

/-- The clipped coefficient at any output support containing an origin
leg is exactly the sum over the fixed lattice supports. The cutoff
predicate depends on the plane diameter of the full input union. -/
theorem topClippedLogCoefficient_coord_eq_window (n D : ℕ)
    (hperiod : 2 * D ≤ n + 2) (hinj : D < n + 2) (v : ℝ) (k : ℕ) (d : ℝ) (hd : d ≤ D)
    (S : Finset (Fin (2 * (2 * pairCount n)))) (a : Fin 4)
    (hroot : chargedExternalLeg n (0, a) ∈ S) :
    (monomialBasis (2 * pairCount n)).coord S (topClippedLogCoefficient n v k d) =
      ((k + 1).factorial : ℂ)⁻¹ •
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin (k + 1) => (liftedChargedWindow D).powerset),
        if ENNReal.ofReal (1 + Metric.diam ((fun g : Leg × Bool => realPosition g.1.1) ''
            (↑(Finset.univ.biUnion τ) : Set (Leg × Bool)))) < ENNReal.ofReal (1 + d)
        then topWindowTerm n v k S τ else 0 := by
  classical
  let W := liftedChargedWindow D
  let f := reduceChargedLeg n
  let coord := (monomialBasis (2 * pairCount n)).coord S
  let F (τ : Fin (k + 1) → Finset (Fin (2 * (2 * pairCount n)))) : ℂ :=
    if nativeSupportMoment n (Finset.univ.biUnion τ) < ENNReal.ofReal (1 + d)
    then coord (topTupleTerm n v k τ) else 0
  have hrestrict : ∑ τ, F τ = ∑ τ ∈ Fintype.piFinset (fun _ : Fin (k + 1) =>
      (W.image f).powerset), F τ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro τ _ hout
    by_contra hne
    have hclip : nativeSupportMoment n (Finset.univ.biUnion τ) < ENNReal.ofReal (1 + d) := by
      by_contra hn
      exact hne (if_neg hn)
    have hnonzero : coord (topTupleTerm n v k τ) ≠ 0 := by
      simpa only [F, if_pos hclip] using hne
    have hsubset := topTupleTerm_support n v k τ S hnonzero
    have hwindow := subset_window_image_of_anchored_clip n D d hd a _ (hsubset hroot) hclip
    apply hout
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_powerset.mpr
    intro g hg
    exact hwindow (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hg⟩)
  have hsum : coord (topClippedLogCoefficient n v k d) =
      ((k + 1).factorial : ℂ)⁻¹ • ∑ τ, F τ := by
    simp only [topClippedLogCoefficient, map_smul, map_sum, F, apply_ite coord, map_zero]
  change coord (topClippedLogCoefficient n v k d) = _
  rw [hsum, hrestrict, sum_supportTuples_image W f (reduceChargedLeg_injOn_window n D hinj)]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hsub : Finset.univ.biUnion τ ⊆ W := by
    intro g hg
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hg
    exact Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hτ i) hi
  simp only [F, ← Finset.biUnion_image, nativeSupportMoment_image_eq_plane n D hperiod _ hsub,
    topWindowTerm, coord, f]

end TiltedIsing.Impl.Reference.GMT17Native
