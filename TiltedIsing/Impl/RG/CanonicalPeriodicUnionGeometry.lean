-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPeriodicSupportGraph
public import TiltedIsing.Impl.Sos.PeriodicFiberHmsosGas

/-! # The same connected supports in the periodic geometric and fiber gases

Proposition 3.8 [`prop:periodic-fiber`]; §4.1.1 [`sec:canonical-extension`]. A quotient path lifts inside the full
periodic support, with its endpoint allowed to lie in any period sheet.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG.CanonicalPeriodicGas
open TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos Set SimpleGraph
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+}
local instance unionGeometrySiteEq : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

local instance unionGeometryTileEq : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Each actual periodic enlarged footprint is connected inside its own
triangle support, whether it is good or bad. -/
theorem enlargement_connected (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (hβ : 0 < β) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (enlargement φ β hR D) : Set _)).Connected := by
  classical
  by_cases hb : periodicFootprintBad φ (historyBudget β) D
  · rw [enlargement,periodicEnlargedFootprint,if_pos hb]
    apply periodicStackEnlargement_connected_of_eq n Θ₁ Θ₂ _
      (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
      (periodicFootprintPattern φ D) _
      (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D))
      (L := historyLength β) (by
        unfold historyLength
        exact_mod_cast Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hβ (1/10 : ℝ))) hR
      (fun i J hi => (periodicFootprintPiece_rows φ _ i J hi).1) rfl
      (periodicFootprintPattern_connected φ D hD)
    exact Set.Finite.coe_toFinset _
  · rw [enlargement,periodicEnlargedFootprint,if_neg hb]
    exact periodicFootprintPattern_connected φ D hD

/-- A connected mixed summand has a connected union pattern. -/
theorem mixedSummand_pattern_connected (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (hβ : 0 < β) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) (hF : Summand φ β hR P F) :
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  let H := (honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
  let G := (overlapGraph φ β hR).induce (F : Set _)
  have hsub (D : ↥F) : periodicPatternSupport n Θ₁ Θ₂ (enlargement φ β hR D.val) ⊆ periodicPatternSupport n Θ₁ Θ₂ P := by
    apply periodicPatternSupport_mono n Θ₁ Θ₂
    intro e he
    rw [← hF.2.2.2.2]
    exact Finset.mem_biUnion.mpr ⟨D.val,D.property,he⟩
  have hc (D : ↥F) := enlargement_connected φ β hR hβ D.val (hF.2.1 D.val D.property)
  let r (D : ↥F) : ↥(periodicPatternSupport n Θ₁ Θ₂ (enlargement φ β hR D.val)) :=
    Classical.choice (hc D).nonempty
  let f (D : ↥F) : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (enlargement φ β hR D.val) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) →g H :=
    { toFun := fun v => ⟨v.val,hsub D v.property⟩
      map_rel' := by intro u v huv; exact huv }
  have localReach (D : ↥F) (u v : ↥(periodicPatternSupport n Θ₁ Θ₂ (enlargement φ β hR D.val))) :
      H.Reachable (f D u) (f D v) := ((hc D).preconnected u v).map (f D)
  have link {D E : ↥F} (hDE : G.Adj D E) : H.Reachable (f D (r D)) (f E (r E)) := by
    obtain ⟨e,heD,heE⟩ := Finset.not_disjoint_iff.mp hDE.2
    let u : ↥(periodicPatternSupport n Θ₁ Θ₂ (enlargement φ β hR D.val)) :=
      ⟨e.1,(mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mpr ⟨e,heD,Or.inl rfl⟩⟩
    let v : ↥(periodicPatternSupport n Θ₁ Θ₂ (enlargement φ β hR E.val)) :=
      ⟨e.1,(mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mpr ⟨e,heE,Or.inl rfl⟩⟩
    exact (localReach D (r D) u).trans (localReach E v (r E))
  have roots {D E : ↥F} (p : G.Walk D E) : H.Reachable (f D (r D)) (f E (r E)) := by
    induction p with
    | nil => exact .refl _
    | cons h p ih => exact (link h).trans ih
  obtain ⟨D,hD⟩ := hF.1
  let d : ↥F := ⟨D,hD⟩
  apply (connected_iff_exists_forall_reachable H).mpr
  refine ⟨f d (r d),?_⟩
  intro v
  obtain ⟨e,he,hve⟩ := (mem_periodicPatternSupport_iff n Θ₁ Θ₂ P v.val).mp v.property
  rw [← hF.2.2.2.2] at he
  obtain ⟨E,hE,heE⟩ := Finset.mem_biUnion.mp he
  let e' : ↥F := ⟨E,hE⟩
  let w : ↥(periodicPatternSupport n Θ₁ Θ₂ (enlargement φ β hR E)) :=
    ⟨v.val,(mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mpr ⟨e,heE,hve⟩⟩
  exact (roots ((hF.2.2.2.1.preconnected d e').some)).trans (localReach e' (r e') w)

end
end TiltedIsing.Impl.RG.CanonicalPeriodicGas
