-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintRegion

/-!
# The periodic honeycomb matching of the physical reference

The monotone periodic surface in the proof of Proposition 3.10 [`prop:periodic-witness`] supplies its matching;
periodicity of that matching is proved from physical periodicity, rather
than added as a premise of a footprint result.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris
noncomputable section

/-- Every honeycomb triangle belongs to a physical reference face. -/
theorem PeriodicFootprintReference.exists_incident_face {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexVertex) :
    ∃ q : SurfacePlaquette φ.spin,
      v = (surfacePlaquetteEdge φ.spin q).1 ∨ v = (surfacePlaquetteEdge φ.spin q).2 := by
  obtain ⟨e, ⟨⟨q, rfl⟩, hv⟩, _⟩ :=
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2.2 v
  exact ⟨q, hv⟩

/-- The physical face incident to a given honeycomb triangle. -/
def PeriodicFootprintReference.faceAt {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexVertex) : SurfacePlaquette φ.spin :=
  (φ.exists_incident_face v).choose

theorem PeriodicFootprintReference.faceAt_incident {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexVertex) :
    v = (surfacePlaquetteEdge φ.spin (φ.faceAt v)).1 ∨
      v = (surfacePlaquetteEdge φ.spin (φ.faceAt v)).2 :=
  (φ.exists_incident_face v).choose_spec

/-- The normal of the unique reference face incident to the triangle. -/
def PeriodicFootprintReference.orientation {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexVertex) : Fin 3 :=
  (φ.faceAt v).val.2

theorem PeriodicFootprintReference.orientation_of_face {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin) (v : HexVertex)
    (hv : v = (surfacePlaquetteEdge φ.spin q).1 ∨ v = (surfacePlaquetteEdge φ.spin q).2) :
    φ.orientation v = q.val.2 := by
  let hφ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  obtain ⟨e, he, hu⟩ := hφ.2 v
  have hq : surfacePlaquetteEdge φ.spin q = e := hu _ ⟨⟨q, rfl⟩, hv⟩
  have ha : surfacePlaquetteEdge φ.spin (φ.faceAt v) = e :=
    hu _ ⟨⟨φ.faceAt v, rfl⟩, φ.faceAt_incident v⟩
  have hh := congrArg (fun e : HexVertex × HexVertex => edgeOrientation e.1 e.2)
    (ha.trans hq.symm)
  simpa only [surfacePlaquetteEdge, plaquetteEdge_orientation, PeriodicFootprintReference.orientation] using hh

/-- The reference's orientation choices pair the two endpoints of every tile. -/
theorem PeriodicFootprintReference.orientation_pairing {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : HexVertex) :
    φ.orientation (lozengeNeighbor v (φ.orientation v)) = φ.orientation v := by
  let q := φ.faceAt v
  have ho : φ.orientation v = q.val.2 := rfl
  have he : edgeOrientation (surfacePlaquetteEdge φ.spin q).1
      (surfacePlaquetteEdge φ.spin q).2 = q.val.2 := plaquetteEdge_orientation _ _
  have ha : honeycomb.Adj (surfacePlaquetteEdge φ.spin q).1
      (surfacePlaquetteEdge φ.spin q).2 := plaquetteEdge_adj _ _
  have hv := φ.faceAt_incident v
  change v = (surfacePlaquetteEdge φ.spin q).1 ∨ v = (surfacePlaquetteEdge φ.spin q).2 at hv
  rw [ho]
  rcases hv with hv | hv
  · have hn : lozengeNeighbor v q.val.2 = (surfacePlaquetteEdge φ.spin q).2 := by
      rw [hv, ← he]
      exact lozengeNeighbor_edgeOrientation ha
    rw [hn]
    exact φ.orientation_of_face q _ (Or.inr rfl)
  · have hn : lozengeNeighbor v q.val.2 = (surfacePlaquetteEdge φ.spin q).1 := by
      rw [hv, ← he]
      convert lozengeNeighbor_edgeOrientation ha.symm using 1
      exact congrArg (lozengeNeighbor (surfacePlaquetteEdge φ.spin q).2)
        (edgeOrientation_symm ha)
    rw [hn]
    exact φ.orientation_of_face q _ (Or.inl rfl)

/-- The matching's orientation is constant on actual diagonal period classes. -/
theorem PeriodicFootprintReference.orientation_periodic {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v w : HexVertex)
    (hvw : quotientHex (diagonalLattice n Θ₁ Θ₂) v =
      quotientHex (diagonalLattice n Θ₁ Θ₂) w) : φ.orientation v = φ.orientation w := by
  obtain ⟨⟨p, hp⟩, hc⟩ := (quotientHex_eq_iff _ _ _).mp hvw
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  let q := φ.faceAt w
  let r := φ.translateFace γ hγ q
  have hv : v = translateHex (diagProj γ) w := by
    apply Prod.ext
    · change v.1 = w.1 + diagonalPeriods n Θ₁ Θ₂ p
      rw [hp]; abel
    · exact hc
  have hr : surfacePlaquetteEdge φ.spin r =
      (translateHex (diagProj γ) (surfacePlaquetteEdge φ.spin q).1,
       translateHex (diagProj γ) (surfacePlaquetteEdge φ.spin q).2) :=
    plaquetteEdge_translate _ _ _
  have hq := φ.faceAt_incident w
  change w = (surfacePlaquetteEdge φ.spin q).1 ∨ w = (surfacePlaquetteEdge φ.spin q).2 at hq
  have hrv : v = (surfacePlaquetteEdge φ.spin r).1 ∨ v = (surfacePlaquetteEdge φ.spin r).2 := by
    rw [hr, hv]
    exact hq.imp (congrArg (translateHex (diagProj γ))) (congrArg (translateHex (diagProj γ)))
  exact (φ.orientation_of_face r v hrv).trans (φ.orientation_of_face q w hq).symm

/-- The actual periodic honeycomb matching of the physical reference. -/
def PeriodicFootprintReference.matching {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂) :=
  ⟨φ.orientation, φ.orientation_periodic, φ.orientation_pairing⟩

/-- Orientation agreement needed by the periodic class-union geometry is a
theorem about the physical reference, not a hypothesis. -/
theorem PeriodicFootprintReference.matching_agreement {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    ∀ e ∈ surfacePlaquetteImage φ.spin,
      φ.matching.val e.1 = edgeOrientation e.1 e.2 := by
  rintro e ⟨q, rfl⟩
  exact (φ.orientation_of_face q _ (Or.inl rfl)).trans (plaquetteEdge_orientation _ _).symm

end
end TiltedIsing.Impl.Lozenge
