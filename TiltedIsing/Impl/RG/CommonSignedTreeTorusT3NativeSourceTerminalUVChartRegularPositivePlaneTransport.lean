-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularPlaneInverse

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51

/-- The all-order equivalence with the original lift inverse preserves
the emitted degree whenever each supplied history map does. -/
theorem physicalT3_uvSmoothChartRegularPlaneOrders_degree_of_historyDegree
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) :
    let I := {i : PhysicalT3UVChartFibre T word // VacuumRegularInputs D i.2.2.1.val}
    let a (i : I) := physicalT3_uvSmoothChartRegularHistory D word i.val i.property
    let U k (owner : Fin (m+1) → Fin (k+1)) :=
      {u : VacuumPlanarTuple T (Subtype.val ∘ word) owner // VacuumPlanarTupleRegular D u}
    let J := Σ k : ℕ, Σ (owner : Fin (m+1) → Fin (k+1)) (u : U k owner),
      UVPlaneFastTupleHistory u.val.val.1
    ∀ (history : ∀ k (owner : Fin (m+1) → Fin (k+1)) (u : U k owner),
        UVNativeTupleHistory (vacuumRegularPlanarTupleProject D T hT word owner u).val ≃
          UVPlaneFastTupleHistory u.val.val.1),
      (∀ k owner u g, ((history k owner u).symm g).degree = g.degree) →
      let F : (Σ i : I, (a i).Lifts hT) ≃ J :=
        (physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse D hT word history).choose
      ∀ j, j.1.val.2.2.2.degree = (F j).2.2.2.degree := by
  intro I a U J history hDegree F j
  let degree (x : Σ i : I, (a i).Lifts hT) := x.1.val.2.2.2.degree
  have hinv (g : J) : degree (F.symm g) = g.2.2.2.degree := by
    obtain ⟨k,owner,u,h⟩ := g
    have hF := (physicalT3_uvSmoothChartRegularPlaneOrders_equiv_with_inverse D hT word history).choose_spec
      k owner u h
    exact (congrArg degree hF).trans (hDegree k owner u h)
  exact (congrArg degree (F.symm_apply_apply j)).symm.trans (hinv (F j))

end TiltedIsing.Impl.RG.Packet3
