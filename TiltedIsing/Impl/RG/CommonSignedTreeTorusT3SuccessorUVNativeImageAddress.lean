-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVJointReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVModeAddress
import Mathlib.Tactic

/-! # Native addresses at a fixed ordered cutoff word -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Native histories of the prescribed degree in the original UV cutoff.
The dummy assignment is zero so each history occurs once. -/
abbrev UVNativeWordHistory {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) (k : ↥F.orders) (n : ℕ) :=
  {h : PhysicalTorusOuterHistory J[T,E] (k.val + 1) 1 //
    (∀ i, h.1 i ∈ F.inputs) ∧ h.2.2.2.2 = (fun _ => 0) ∧
      physicalT3OuterEmittedDegree h = n}

noncomputable instance uvNativeWordHistoryFintype {T : RGTorusShape}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E) (k : ↥F.orders) (n : ℕ) :
    Fintype (UVNativeWordHistory F k n) := by
  unfold UVNativeWordHistory PhysicalTorusOuterHistory
  infer_instance

/-- The ordered site word fixes each label and receiving position. -/
theorem uvSiteWord_eq_iff {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k G.modes) (hd : physicalT3OuterEmittedDegree h = n)
    (y : Fin (physicalT3OuterEmittedDegree h) → Q[T])
    (α : Fin n → Fin 4) (x : Fin n → Q[T]) :
    physicalT3OuterSiteWord G h y = ⟨n, fun i => ((α i, JetMultiIndex.zero), x i)⟩ ↔
      (∀ i, physicalT3AssignedSlotLabel G (h.2.2.2.2 i) = α (Fin.cast hd i)) ∧
        y = x ∘ Fin.cast hd := by
  subst n
  simp only [physicalT3OuterSiteWord, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.cast_refl, Function.comp_id]
  constructor
  · intro h
    exact ⟨fun i => congrArg (Prod.fst ∘ Prod.fst) (congrFun h i),
      funext fun i => congrArg Prod.snd (congrFun h i)⟩
  · rintro ⟨hlabel, rfl⟩
    exact funext fun i => by rw [hlabel i, id_eq]

/-- A pointwise leaf at a positive zero-jet word is uniquely an order,
a native BBF history, and an admissible Fourier assignment. The site
assignment is forced by the original ordered word. -/
@[expose] noncomputable def uvJointPointwiseAddressEquiv {T : RGTorusShape}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E) (G : CoefficientRgSampledPhysicalGrid T)
    {n : ℕ} (hn : n ≠ 0) (α : Fin n → Fin 4) (x : Fin n → Q[T]) :
    UVJointPointwiseAddress F G ⟨n, fun i => ((α i, JetMultiIndex.zero), x i)⟩ ≃
      Σ k : ↥F.orders, Σ h : UVNativeWordHistory F k n,
        {u : Fin (physicalT3OuterEmittedDegree h.val) → Fin (2 * G.modes) //
          ∀ i, physicalT3AssignedSlotLabel G (u i) = α (Fin.cast h.property.2.2 i)} := by
  refine Equiv.sigmaCongrRight fun k => {
    toFun := fun a =>
      let h := a.val.1.val
      let hd := congrArg Sigma.fst a.property.2
      ⟨⟨uvNativeOutgoingHistory h, a.val.1.property, rfl, hd⟩,
        ⟨h.2.2.2.2, ((uvSiteWord_eq_iff G h hd a.val.2 α x).mp a.property.2).1⟩⟩
    invFun := fun a =>
      let h := a.1.val.withModeAssignment a.2.val
      let hd := a.1.property.2.2
      ⟨⟨⟨h, a.1.property.1⟩, x ∘ Fin.cast hd⟩,
        hn, (uvSiteWord_eq_iff G h hd _ α x).mpr ⟨a.2.property, rfl⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨⟨⟨⟨p, c, b, a, u⟩, hp⟩, y⟩, _, hword⟩
    let h : PhysicalTorusOuterHistory J[T,E] (k.val + 1) G.modes := ⟨p, c, b, a, u⟩
    have hw : physicalT3OuterSiteWord G h y = _ := hword
    have hd : physicalT3OuterEmittedDegree h = n := congrArg Sigma.fst hw
    have hy := ((uvSiteWord_eq_iff G h hd y α x).mp hw).2
    apply Subtype.ext
    exact congrArg (fun z => (⟨⟨h, hp⟩, z⟩ : UVQuotientPointwiseAddress G F.inputs k.val)) hy.symm
  · rintro ⟨⟨⟨p, c, b, a, u⟩, hp, hu, hd⟩, t, ht⟩
    change u = (fun _ => 0) at hu
    subst u
    rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
