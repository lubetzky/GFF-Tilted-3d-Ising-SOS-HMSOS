-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellContacts
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
import Mathlib.Tactic

/-! # Engineering transport of the signed marked contact -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

/-- A local marked bilinear contact has engineering degree zero. Its
signed amplitude is preserved by the change of position units. -/
theorem nativePositionPlaneMarkedContactAmplitude_half_engineering
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (β : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) (l : NativePositionLocalLabel 1) :
    let half := fun x : (Fin f ⊕ Fin 1) → ℝ × ℝ => (1/2 : ℝ) • x
    let a := (Real.sqrt (1/2))^f * (1/2 : ℝ)^(ordinaryJetOrder dirs + 1) / (1/2 : ℝ)^2
    nativePositionContactAmplitude trim nativePositionTrimGeometryP β ζ (a • U.map half) l =
      nativePositionContactAmplitude trim nativePositionTrimGeometryP β ζ U l := by
  intro half a
  cases trim with
  | keep =>
    unfold nativePositionContactAmplitude
    split <;> simp [NativePositionTrim.contactAmplitudes]
  | quadratic _ hm _ => contradiction
  | slope _ hm _ => contradiction
  | quartic _ hm _ => contradiction
  | marked hf _ hOrder =>
    have ha : a = 1 := by
      dsimp only [a]
      rw [hOrder, hf, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [ha, one_smul]
    have hTotal : (U.map half) Set.univ = U Set.univ := by
      rw [VectorMeasure.map_apply _ (by dsimp only [half]; fun_prop) MeasurableSet.univ,
        Set.preimage_univ]
    unfold nativePositionContactAmplitude
    simp only [NativePositionTrim.contactAmplitudes, nativePositionTrimFirstContact,
      nativePositionTrimGeometryP, AddMonoidHom.id_apply, hTotal]

/-- Transport of the untrimmed Wick coefficients preserves the full
signed marked shell contact. The carry contribution uses the same
incoming divisor and the scale-invariance of the local contact. -/
theorem nativePositionShellTaylorContacts_marked_half_of_coefficient_half
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G G' : NativePositionShellGeometry) (incoming outgoing : ℂ)
    (U : NativePositionWords labels) (l : NativePositionLocalLabel 1) :
    let V := nativePositionPlaneWords_half labels U
    let d (m : Fin 2) := if m = 0 then (1 : ℂ) else incoming⁻¹
    (∀ (r : ℕ) (p : NativePositionShellTuple I 1 r)
      (K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i)) // 0 < K.pairs}),
      let dirs := fun k => labels.directions _ (p k)
      let raw (geometry : NativePositionShellGeometry) (W : NativePositionWords labels) :=
        K.val.coefficient geometry 0 dirs nativePositionTupleSource
          (fun i => W _ (p i)) (fun i => d (nativePositionTupleSector 1 i)) 1
      ((Real.sqrt (1/2))^K.val.degree *
        (1/2 : ℝ)^(ordinaryJetOrder (K.val.directions dirs) + 1) / (1/2 : ℝ)^2) •
        (raw G' U).map (fun x => (1/2 : ℝ) • x) = raw G V) →
    nativePositionShellTaylorContacts labels G nativePositionTrimGeometryP incoming outgoing V 1 l =
      nativePositionShellTaylorContacts labels G' nativePositionTrimGeometryP incoming outgoing U 1 l := by
  intro V d hTransport
  let carry (W : NativePositionWords labels) (i : I 1) :=
    nativePositionContactAmplitude (nativePositionCarryTrim labels i)
      nativePositionTrimGeometryP (labels.colors 1 i) 1
      (d 1^(labels.degree 1 i/2) • W 1 i) l
  let wick (geometry : NativePositionShellGeometry) (W : NativePositionWords labels)
      (r : ℕ) (p : NativePositionShellTuple I 1 r)
      (K : {K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i)) // 0 < K.pairs}) :=
    let dirs := fun k => labels.directions _ (p k)
    nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
      nativePositionTrimGeometryP K.val.colors 1
      (K.val.coefficient geometry 0 dirs nativePositionTupleSource
        (fun i => W _ (p i)) (fun i => d (nativePositionTupleSector 1 i)) 1) l
  have hCarry : carry V = carry U := by
    funext i
    let f := labels.degree 1 i
    let half (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) := (1/2 : ℝ) • x
    let a := (Real.sqrt (1/2))^f * (1/2 : ℝ)^(ordinaryJetOrder (labels.directions 1 i) + 1) /
      (1/2 : ℝ)^2
    change nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        nativePositionTrimGeometryP (labels.colors 1 i) 1
        (d 1^(f/2) • (a • (U 1 i).map half)) l =
      nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        nativePositionTrimGeometryP (labels.colors 1 i) 1 (d 1^(f/2) • U 1 i) l
    rw [smul_comm (d 1^(f/2))]
    have hInput : (d 1^(f/2) • U 1 i).map half = d 1^(f/2) • (U 1 i).map half :=
      VectorMeasure.map_smul _
    rw [← hInput]
    exact nativePositionPlaneMarkedContactAmplitude_half_engineering
      (nativePositionCarryTrim labels i) (labels.colors 1 i) 1 (d 1^(f/2) • U 1 i) l
  have hWick : wick G V = wick G' U := by
    funext r p K
    let dirs := fun k => labels.directions _ (p k)
    let raw (geometry : NativePositionShellGeometry) (W : NativePositionWords labels) :=
      K.val.coefficient geometry 0 dirs nativePositionTupleSource
        (fun i => W _ (p i)) (fun i => d (nativePositionTupleSector 1 i)) 1
    let trim := K.val.trim dirs (nativePositionSourceDegree_le 1)
    change nativePositionContactAmplitude trim nativePositionTrimGeometryP K.val.colors 1 (raw G V) l =
      nativePositionContactAmplitude trim nativePositionTrimGeometryP K.val.colors 1 (raw G' U) l
    have h := hTransport r p K
    change ((Real.sqrt (1/2))^K.val.degree *
      (1/2 : ℝ)^(ordinaryJetOrder (K.val.directions dirs) + 1) / (1/2 : ℝ)^2) •
      (raw G' U).map (fun x => (1/2 : ℝ) • x) = raw G V at h
    rw [← h]
    exact nativePositionPlaneMarkedContactAmplitude_half_engineering trim K.val.colors 1 (raw G' U) l
  change (∑' i, carry V i) + (∑' r, ∑' p, ∑' K, wick G V r p K) =
    (∑' i, carry U i) + (∑' r, ∑' p, ∑' K, wick G' U r p K)
  rw [hCarry, hWick]

end TiltedIsing.Impl.Reference.Packet7R1
