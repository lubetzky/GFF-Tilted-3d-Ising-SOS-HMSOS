-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeImageFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeImageFold
import Mathlib.Tactic

/-! # Native image rows at a fixed ordered cutoff word -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The empty-source UV coefficient at an ordered positive zero-jet
word is the signed sum of its native image rows. The diagonal insertion
keeps its own coefficient, and the original window can depend on the
retained history and on the absolute receiving word. -/
theorem UVQuotientCutoff.jointPointwise_empty_eq_nativeImageRows
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (W : UVJointImageWindow E images) (D₀ : Fin G.modes → ℂ)
    {n : ℕ} (hn : n ≠ 0) (α : Fin n → Fin 4) (x : Fin n → Q[T]) :
    let v : QuotientWord T := ⟨n, fun i => ((α i, JetMultiIndex.zero), x i)⟩
    let p (k : ↥F.orders) (h : UVNativeWordHistory F k n) := uvEmittingLabel h.val
    physicalT3QuotientTaylorChild (F.jointPointwise D β ξ hT cut G S O r out o C W D₀)
        0 (quotientSourceDirection E) [] v =
      (∑ k : ↥F.orders, ∑ h : UVNativeWordHistory F k n,
        ((n.factorial : ℂ) * physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
          (Fin.elim0 : Fin 0 → E) h.val Fin.elim0) *
        ∑ z ∈ (W k.val h.val v).filter (fun z =>
          ∀ i, (out (z i).1).2 = decide ((p k h i).2 = 0)),
          (∏ i, physicalT3UVReceivingCoefficient G S O 0 (p k h i).2 (out (z i).1).1
            (α (Fin.cast h.property.2.2 i)) (x (Fin.cast h.property.2.2 i))) *
          (∏ i, physicalT3OuterSiteLine cut G.twist r (p k h i).2
            (o (rgBerezinCoordinateIndex T (p k h i).1)) (o (out (z i).1).1) (z i).2.val)) +
        preparedDiagonalSiteCoefficient G D₀ [] v := by
  intro v p
  let e := uvJointPointwiseAddressEquiv F G hn α x
  let f (a : UVJointPointwiseAddress F G v) :=
    uvJointReceivingFactor F G a *
      uvJointEmission D β ξ hT cut G S O r out o C a.2.val.1.val
        (W a.1.val (uvNativeOutgoingHistory a.2.val.1.val) v) 0
  simp only [physicalT3QuotientTaylorChild, List.length_nil, Nat.factorial_zero, Nat.cast_one,
    inv_one, List.map_nil, sourceDirectionalDerivative, one_mul, UVQuotientCutoff.jointPointwise]
  refine congrArg (fun t : ℂ => t + preparedDiagonalSiteCoefficient G D₀ [] v) ?_
  change ∑ a, f a = _
  refine (e.symm.sum_comp f).symm.trans ?_
  refine (Fintype.sum_sigma (f ∘ e.symm)).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  refine (Fintype.sum_sigma (fun a => f (e.symm ⟨k, a⟩))).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  let α' := α ∘ Fin.cast h.property.2.2
  let x' := x ∘ Fin.cast h.property.2.2
  let V := W k.val h.val v
  let B := (n.factorial : ℂ) * physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
    (Fin.elim0 : Fin 0 → E) h.val Fin.elim0
  let modeRow (u : Fin (physicalT3OuterEmittedDegree h.val) → Fin (2 * G.modes)) :=
    (B * ∏ i, physicalT3AssignedSlotSiteCoefficient G (u i) (x' i)) *
      uvJointOutgoingTest G S O cut r out 0 o (p k h) u V
  have hrow (u : {u : Fin (physicalT3OuterEmittedDegree h.val) → Fin (2 * G.modes) //
      ∀ i, physicalT3AssignedSlotLabel G (u i) = α' i}) :
      f (e.symm ⟨k, h, u⟩) = modeRow u.val := by
    let t := h.val.withModeAssignment u.val
    let I := Finset (Fin (physicalT3OuterEmittedDegree h.val) → UVOutgoingImageAddress images)
    let windowAt (m : Fin (physicalT3OuterEmittedDegree h.val) → Fin (2*1)) : I :=
      W k.val (h.val.withModeAssignment m) v
    have hwindow : (W k.val (uvNativeOutgoingHistory t) v : I) = V :=
      congrArg windowAt h.property.2.1.symm
    let read (J : I) := uvJointEmission D β ξ hT cut G S O r out o C t J 0
    let c := (n.factorial : ℂ) * ∏ i, physicalT3AssignedSlotSiteCoefficient G (u.val i) (x' i)
    change c * read (W k.val (uvNativeOutgoingHistory t) v) = _
    refine (congrArg (fun J : I => c * read J) hwindow).trans ?_
    refine (congrArg (c * ·)
      (uvJointEmission_zero_eq_nativeFactor D β ξ hT G S O cut r out o C h.val u.val V)).trans ?_
    dsimp only [c]
    dsimp only [modeRow, B]
    ac_rfl
  refine (Finset.sum_congr rfl fun u _ => hrow u).trans ?_
  exact uvJointOutgoingModeFibre_eq_nativeRows G S O cut r out o (p k h) α' x' V B

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
