-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryRegroupRows

/-! # The regrouped sum of the grouped leaf table

For a grouped leaf table `V` of the vertex inputs `B`, the jet-summed ordered leaf
`routeBOrderedSeedLeaf` of `V` at conserving momenta is, up to the area factor, the sum over the
jet-forgetful classes of shapes of the sums over matchings of the profile rows
`routeBFieldProfileJetRow`. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The grouped Wick terms of one retained jet word `δ0`, extended by zero to the pairs of a class
and a jet assignment. -/
theorem routeB_fibre_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (B V : SelectedPlaneWords)
    (hV : RouteBGroupedLeafTable D g j M B V) {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : n ≤ M)
    (α : Fin f → Bool × Bool) (col : Fin n → Fin 3) (p : Slots f n → Plane)
    (hp : ∑ a, p a = 0) (δ0 : Fin f → JetMultiIndex) :
    HasSum (fun e : Σ c : RouteBJetlessShape n α, RouteBShapeJets c =>
        if routeBShapeOutJets e.1 e.2 = δ0 then
          routeBGroupedWickTerm D g j B (routeBJetLegs α (routeBShapeOutJets e.1 e.2)) col p
            (routeBShapeOfJets e.1 e.2 _ rfl)
        else 0)
      (receiverLeaf D (V f n (routeBJetLegs α δ0) col)
        (selectedPlaneDirections ∘ routeBJetLegs α δ0) p) := by
  classical
  have hs := hV hf he hn (routeBJetLegs α δ0) col p hp
  have h2 := (routeBFibreEquiv α δ0).hasSum_iff.2 hs
  refine ((Subtype.val_injective (p := fun e : Σ c : RouteBJetlessShape n α, RouteBShapeJets c =>
    routeBShapeOutJets e.1 e.2 = δ0)).hasSum_iff (f := fun e : Σ c : RouteBJetlessShape n α,
    RouteBShapeJets c => if routeBShapeOutJets e.1 e.2 = δ0 then
      routeBGroupedWickTerm D g j B (routeBJetLegs α (routeBShapeOutJets e.1 e.2)) col p
        (routeBShapeOfJets e.1 e.2 _ rfl) else 0) ?_).1 ?_
  · intro e he
    have hne : routeBShapeOutJets e.1 e.2 ≠ δ0 := fun h => he ⟨⟨e, h⟩, rfl⟩
    simp [hne]
  · convert h2 using 1
    funext x
    obtain ⟨e, h⟩ := x
    subst h
    simp only [Function.comp_apply, ite_true]
    rfl

/-- The sum over classes of the jet-summed grouped Wick terms. -/
theorem routeB_orderedSeedLeaf_hasSum_classTerms
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (B V : SelectedPlaneWords)
    (hV : RouteBGroupedLeafTable D g j M B V) {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : n ≤ M)
    (α : Fin f → Bool × Bool) (col : Fin n → Fin 3) (p : Slots f n → Plane)
    (hp : ∑ a, p a = 0) :
    HasSum (fun c : RouteBJetlessShape n α => ∑ δ : RouteBShapeJets c,
        routeBGroupedWickTerm D g j B (routeBJetLegs α (routeBShapeOutJets c δ)) col p
          (routeBShapeOfJets c δ _ rfl))
      (routeBOrderedSeedLeaf D V col α p) := by
  classical
  have hTot : HasSum (fun e : Σ c : RouteBJetlessShape n α, RouteBShapeJets c =>
      routeBGroupedWickTerm D g j B (routeBJetLegs α (routeBShapeOutJets e.1 e.2)) col p
        (routeBShapeOfJets e.1 e.2 _ rfl))
      (routeBOrderedSeedLeaf D V col α p) := by
    have h := hasSum_sum (s := Finset.univ) (fun (δ0 : Fin f → JetMultiIndex) _ =>
      routeB_fibre_hasSum D g j M B V hV hf he hn α col p hp δ0)
    have hL : routeBOrderedSeedLeaf D V col α p = ∑ δ0 : Fin f → JetMultiIndex,
        receiverLeaf D (V f n (routeBJetLegs α δ0) col)
          (selectedPlaneDirections ∘ routeBJetLegs α δ0) p := rfl
    rw [hL]
    convert h using 1
    funext e
    rw [Finset.sum_ite_eq]
    simp
  exact hTot.sigma fun c => hasSum_fintype _

/-- The regrouping with retained exterior legs: the jet-summed ordered leaf of a grouped leaf table
is the sum over the jet-forgetful classes of shapes of the sums over matchings of the profile rows,
divided by the area. -/
theorem routeB_orderedSeedLeaf_hasSum_rows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j M : ℕ) (B V : SelectedPlaneWords)
    (hV : RouteBGroupedLeafTable D g j M B V) {f n : ℕ} (hf : 2 ≤ f) (he : Even f) (hn : n ≤ M)
    (α : Fin f → Bool × Bool) (col : Fin n → Fin 3) (p : Slots f n → Plane)
    (hp : ∑ a, p a = 0) :
    HasSum (fun c : RouteBJetlessShape n α =>
        ∑ σ : Equiv.Perm (Fin c.1.q), routeBFieldProfileJetRow D g j c.1 p B col σ)
      (routeBRowArea D * routeBOrderedSeedLeaf D V col α p) := by
  have h := (routeB_orderedSeedLeaf_hasSum_classTerms D g j M B V hV hf he hn α col p hp).mul_left
    (routeBRowArea D)
  convert h using 1
  funext c
  exact (routeB_area_mul_classTerms_eq_rows D g j B α col p c).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
