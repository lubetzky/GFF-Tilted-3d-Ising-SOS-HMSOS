-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryRegroupShapes
public import TiltedIsing.Impl.RG.RouteBSelectedScalarSeedAveragedLeaves

/-! # Regrouping the grouped Wick terms into jet-summed rows

The jet sum of the grouped Wick terms of one jet-forgetful class is the profile row
`routeBFieldProfileJetRow`, up to the common area factor; the grouped leaf table of a vertex-input
table, jet-summed in `routeBOrderedSeedLeaf`, is the sum over classes of the rows. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The common area factor of the profile rows. -/
@[expose] noncomputable def routeBRowArea (D : AdaptedInfraredCutoffData) : ℂ :=
  ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2

/-- The jet sum, over one class, of the grouped Wick terms is the sum over the matchings of the
profile rows, divided by the area. -/
theorem routeB_area_mul_classTerms_eq_rows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (B : SelectedPlaneWords)
    {f n : ℕ} (α : Fin f → Bool × Bool) (col : Fin n → Fin 3) (p : Slots f n → Plane)
    (c : RouteBJetlessShape n α) :
    routeBRowArea D * ∑ δ : RouteBShapeJets c,
        routeBGroupedWickTerm D g j B (routeBJetLegs α (routeBShapeOutJets c δ)) col p
          (routeBShapeOfJets c δ _ rfl) =
      ∑ σ : Equiv.Perm (Fin c.1.q), routeBFieldProfileJetRow D g j c.1 p B col σ := by
  classical
  simp only [routeBFieldProfileJetRow, routeBGroupedWickTerm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun δ _ => Finset.sum_congr rfl fun σ _ => ?_
  have hder : (∏ i : Fin f, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (p (.inl i)) (selectedPlaneDirections (routeBJetLegs α (routeBShapeOutJets c δ) i))) =
      ∏ l : Fin f, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (p (.inl l))
        (selectedPlaneDirections
          (((c.1.legs (c.1.pick (.inr (.inr l))).1 (c.1.pick (.inr (.inr l))).2).1,
            δ (c.1.pick (.inr (.inr l))).1 (c.1.pick (.inr (.inr l))).2))) := by
    refine Finset.prod_congr rfl fun l _ => ?_
    have h1 := congrArg Prod.fst (c.1.output l)
    simp only [routeBJetLegs] at h1 ⊢
    rw [h1]
    rfl
  rw [hder]
  unfold routeBRowArea
  exact (by intros; ring : ∀ (a d o w r : ℂ), a * (d * (o * (w * r))) = a * o * w * (d * r))
    _ _ _ _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
