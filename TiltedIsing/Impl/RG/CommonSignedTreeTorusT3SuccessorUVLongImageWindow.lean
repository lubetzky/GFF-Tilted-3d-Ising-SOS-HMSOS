-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVJointImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitGeometry
import Mathlib.Tactic

/-! # Length windows on the native UV image addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T))
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The displacement in the UV external kernel includes the original
colour orientation and the selected image of that slot. -/
@[expose] noncomputable def uvJointOutgoingDisplacement
    {T : RGTorusShape} {d n : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord) (p : Fin n → Fin (Fintype.card Q[T]) × Fin 2)
    {images : Fin (2 * d) → Finset Γ[T]}
    (u : Fin n → UVOutgoingImageAddress images) (i : Fin n) : HexCoord :=
  let x := o (rgBerezinCoordinateIndex T (p i).1)
  let z := o (out (u i).1).1
  torusFirstStepModeCoordinates (if (p i).2 = 0 then z - x else x - z) + (u i).2.val.val

/-- Moving the retained period to the output lift keeps the original
Fourier receiving coordinate and its linear transport. In each colour
the kernel at image zero has the original signed phase. -/
theorem uvRetainedImageEntry_eq_shiftedOutput
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (p : Fin (Fintype.card Q[T]) × Fin 2) (k : Fin (2 * G.modes))
    (a : UVOutgoingImageAddress images) :
    let γ := a.2.val
    let q := out a.1
    let v := (torusFirstStep_periodModeEquiv T).symm γ
    let z := o q.1 + (if p.2 = 0 then v.val else -v.val)
    uvRetainedImageEntry G S O cut r out j o p k a =
      physicalTorusOuterOutgoingImage (T := T) cut G.twist r p.2
        (o (rgBerezinCoordinateIndex T p.1)) (z, q.2) 0 *
      uvRetainedImageTransport G S O cut r out j (Pi.single a.1 1) k := by
  intro γ q v z
  unfold uvRetainedImageEntry
  congr 1
  let x := o (rgBerezinCoordinateIndex T p.1)
  let b := o q.1
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter G.twist
  let f := firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) 0
  let pair (a b : HexCoord) (δ : Γ[T]) :=
    ((τ (R a))⁻¹ * τ (R b)) * (τ⁻¹ δ.val * f (R (a-b) + δ.val))
  have hv : R v.val = γ.val :=
    congrArg Subtype.val ((torusFirstStep_periodModeEquiv T).apply_symm_apply γ)
  have hwhite : pair b x γ = pair (b + v.val) x 0 := by
    change _ = ((τ (R (b+v.val)))⁻¹ * τ (R x)) * (τ⁻¹ 0 * f (R ((b+v.val)-x) + 0))
    rw [show b + v.val - x = (b-x) + v.val by abel, map_add, hv, add_zero]
    simp only [pair, map_add, hv, AddChar.inv_apply', AddChar.map_add_eq_mul,
      mul_inv_rev, AddChar.map_zero_eq_one, one_mul]
    ring
  have hblack : pair x b γ = pair x (b - v.val) 0 := by
    change _ = ((τ (R x))⁻¹ * τ (R (b - v.val))) * (τ⁻¹ 0 * f (R (x-(b-v.val)) + 0))
    rw [show x - (b-v.val) = (x-b) + v.val by abel, map_add, hv, add_zero]
    have hphase : τ (R (b - v.val)) = τ (R b) * (τ γ.val)⁻¹ := by
      rw [sub_eq_add_neg, map_add, map_neg, hv, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    simp only [pair, hphase, AddChar.inv_apply', AddChar.map_zero_eq_one, one_mul]
    ring
  by_cases hp : p.2 = 0
  · have hz : z = b + v.val := by simp [z, b, hp]
    simp only [physicalTorusOuterOutgoingImage, hp, ite_true, hz]
    change (if q.2 = true then _ * pair b x γ else 0) =
      (if q.2 = true then _ * pair (b+v.val) x 0 else 0)
    rw [hwhite]
  · have hz : z = b - v.val := by simp [z, b, hp, sub_eq_add_neg]
    simp only [physicalTorusOuterOutgoingImage, hp, ite_false, hz]
    change (if q.2 = false then _ * pair x b γ else 0) =
      (if q.2 = false then _ * pair x (b-v.val) 0 else 0)
    rw [hblack]

/-- The relocation used in the signed readout gives exactly the mode
displacement used by the image length cutoff. -/
theorem uvJointOutgoingDisplacement_eq_shiftedOutput
    {T : RGTorusShape} {d n : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord) (p : Fin n → Fin (Fintype.card Q[T]) × Fin 2)
    {images : Fin (2 * d) → Finset Γ[T]}
    (u : Fin n → UVOutgoingImageAddress images) (i : Fin n) :
    let γ := (u i).2.val
    let x := o (rgBerezinCoordinateIndex T (p i).1)
    let v := (torusFirstStep_periodModeEquiv T).symm γ
    let z := o (out (u i).1).1 + (if (p i).2 = 0 then v.val else -v.val)
    uvJointOutgoingDisplacement out o p u i =
      torusFirstStepModeCoordinates (if (p i).2 = 0 then z - x else x - z) := by
  intro γ x v z
  let b := o (out (u i).1).1
  let R := torusFirstStepModeCoordinates
  have hv : R v.val = γ.val :=
    congrArg Subtype.val ((torusFirstStep_periodModeEquiv T).apply_symm_apply γ)
  by_cases hc : (p i).2 = 0
  · have hz : z = b + v.val := by simp only [z, b, hc, ite_true]
    simp only [uvJointOutgoingDisplacement, hc, ite_true, hz]
    change R (b-x) + γ.val = R ((b+v.val)-x)
    rw [show b + v.val - x = (b-x) + v.val by abel, map_add, hv]
  · have hz : z = b + -v.val := by simp only [z, b, hc, ite_false]
    simp only [uvJointOutgoingDisplacement, hc, ite_false, hz]
    change R (x-b) + γ.val = R (x-(b+(-v.val)))
    rw [show x - (b + -v.val) = (x-b) + v.val by abel, map_add, hv]

/-- Using the shortest outgoing torus edges gives a lower bound on the
length with the retained image displacements on the same UV address.
Here the internal tree is fixed on the same lifted primitive. -/
theorem uvJointOutgoing_shortestLength_le_imageLength
    {T : RGTorusShape} {d n : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord) (p : Fin n → Fin (Fintype.card Q[T]) × Fin 2)
    (P : TorusFirstTreesPlanarInput) {images : Fin (2 * d) → Finset Γ[T]}
    (u : Fin n → UVOutgoingImageAddress images) :
    let x i := uvJointOutgoingDisplacement out o p u i
    let y i := x i + (vacuumTreeShortestShift Γ[T] (x i)).val
    vacuumInputConnectingLength P + ∑ i, firstIntegrationLatticeLength (y i) ≤
      vacuumInputConnectingLength P + ∑ i, firstIntegrationLatticeLength (x i) := by
  intro x y
  refine add_le_add (le_refl (vacuumInputConnectingLength P)) (Finset.sum_le_sum ?_)
  intro i _
  simpa only [y, firstIntegrationLatticeLength, rgIntegerDisplacement, AddSubgroup.coe_zero, add_zero]
    using vacuumTreeShortestShift_length_le Γ[T] (x i) 0

/-- Partition the finite native outgoing window at the quarter-systole
using the supplied lifted primitive's internal tree and the retained image lengths.
Every long address keeps its signed UV amplitude in the second sum. -/
theorem uvJointEmission_eq_short_add_long
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : Q[T] → HexCoord)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} (h : PhysicalTorusOuterHistory J[T,E] 1 G.modes)
    (P : TorusFirstTreesPlanarInput)
    {images : Fin (2 * d) → Finset Γ[T]}
    (W : Finset (Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images))
    (X : CoefficientRgFiniteSource E) :
    let L u := vacuumInputConnectingLength P +
      ∑ i, firstIntegrationLatticeLength (uvJointOutgoingDisplacement out o (uvEmittingLabel h) u i)
    uvJointEmission D β ξ hT cut G S O r out o C h W X =
      uvJointEmission D β ξ hT cut G S O r out o C h
        (W.filter (fun u => L u < vacuumTreeSystole T / 4)) X +
      uvJointEmission D β ξ hT cut G S O r out o C h
        (W.filter (fun u => vacuumTreeSystole T / 4 ≤ L u)) X := by
  intro L
  have hlong : W.filter (fun u => vacuumTreeSystole T / 4 ≤ L u) =
      W.filter (fun u => ¬ L u < vacuumTreeSystole T / 4) := by
    ext u
    simp only [Finset.mem_filter, not_lt]
  rw [hlong]
  simp only [uvJointEmission, ← mul_add]
  congr 1
  unfold uvJointOutgoingTest
  exact (Finset.sum_filter_add_sum_filter_not W (fun u => L u < vacuumTreeSystole T / 4) _).symm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
