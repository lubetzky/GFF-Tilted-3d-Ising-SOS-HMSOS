-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneMemberMassFactorial

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51

/-- The bare cutoff-zero history rows are absolutely summable on the exact
S-8 receiving frame when the member was chosen under the bare-history cap. -/
theorem s8Stopped_barePositionMass_of_memberScaleCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W)
    (hScale : S.s.val ≤ (physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree
      F W hL hP S.support.property).choose) :
    ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge)
      (I : Finset (Fin (2 * p.G.modes))), I.Nonempty →
    let Q k := Σ owner : Fin (m+1) → Fin (k+1), VacuumPlanarTuple p.T marks owner
    let O := S.P.O p.i p.y
    let bare (k : ℕ) (v : Q k) (a : PhysicalFieldBarePlanarHistory v.2.val.1 p.G.modes) :=
      physicalFieldBarePlanarCutoffRow (F.D.slice β) β p.ξ.val (S.P.K p.i).weights
        p.G p.frame O marks v.1 v.2 a 0 I
    Summable (fun i : Σ v : (Σ k, Q k), PhysicalFieldBarePlanarHistory v.2.2.val.1 p.G.modes =>
      ‖bare i.1.1 i.1.2 i.2‖) := by
  let hMass := physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree F W hL hP
    S.support.property
  have hEvent := hMass.choose_spec.2 S.P hScale
  apply hEvent.mono
  intro β hBeta
  intro Nseed p m marks I hI Q O bare
  have hξ := coefficientRgSlopeMemSlice F.range p.ξ.property β
  have hBare := hBeta p.hβ p.ξ.val hξ p.cert p.i p.T p.hT p.G p.frame p.hf marks 0 I hI
  have hWeight : (S.P.cut p.i).cutoff.weights = (S.P.K p.i).weights := by
    rw [S.P.cut_eq p.i, S.P.weight_eq p.i]
    rfl
  simp only [p.member_eq, hWeight] at hBare
  change Summable (fun i : Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)),
      Σ v : VacuumPlanarTuple p.T marks owner, PhysicalFieldBarePlanarHistory v.val.1 p.G.modes =>
    ‖bare i.1 ⟨i.2.1, i.2.2.1⟩ i.2.2.2‖) at hBare
  let byOrder := Equiv.sigmaAssoc (fun k (v : Q k) =>
    PhysicalFieldBarePlanarHistory v.2.val.1 p.G.modes)
  let byOwner (k : ℕ) := Equiv.sigmaAssoc
    (fun (owner : Fin (m+1) → Fin (k+1)) (v : VacuumPlanarTuple p.T marks owner) =>
      PhysicalFieldBarePlanarHistory v.val.1 p.G.modes)
  let reindex := byOrder.trans (Equiv.sigmaCongrRight byOwner)
  exact hBare.comp_injective (i := reindex) reindex.injective

end TiltedIsing.Impl.RG.Packet3
