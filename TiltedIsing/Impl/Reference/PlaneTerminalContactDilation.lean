-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactEngineering
public import TiltedIsing.Impl.Reference.PlaneMarkedTaylorContact
import Mathlib.Tactic

/-! # Dyadic transport of the complete signed birth contact -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The actual marked Taylor contact with supplied plane geometry and
incoming divisor. The unary term is kept separate from positive orders. -/
@[expose] noncomputable def nativePositionPlaneMarkedTaylorContactWith
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (incoming : ℂ)
    (U : NativePositionWords labels) (l : NativePositionLocalLabel 1) : ℂ :=
  let d (m : Fin 2) := if m = 0 then (1 : ℂ) else incoming⁻¹
  (∑' i : I 1, nativePositionContactAmplitude (nativePositionCarryTrim labels i)
    nativePositionTrimGeometryP (labels.colors 1 i) 1 (d 1^(labels.degree 1 i/2) • U 1 i) l) +
  (∑' i : I 1, ∑' K : NativePositionProperUnarySubset (labels.colors 1 i),
    let dirs : Fin 1 → Fin (labels.degree 1 i) → List (Fin 2) := fun _ => labels.directions 1 i
    nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
      nativePositionTrimGeometryP K.val.colors 1
      (K.val.coefficient G 0 dirs (fun k => ⟨0,k⟩) (fun _ => U 1 i) (fun _ => d 1) 1) l) +
  ∑' n : ℕ, ∑' p : NativePositionShellTuple I 1 (n+1),
    ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
        (fun k => labels.colors _ (p k)) // 0 < K.pairs},
      let dirs := fun k => labels.directions _ (p k)
      nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
        nativePositionTrimGeometryP K.val.colors 1
        (K.val.coefficient G 0 dirs nativePositionTupleSource
          (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1) l

/-- The native contact specializes the contact on supplied geometry. -/
theorem nativePositionPlaneMarkedTaylorContactWith_eq_native
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (l : NativePositionLocalLabel 1) :
    nativePositionPlaneMarkedTaylorContactWith labels (nativePositionShellGeometryP D g j)
      (nativeDivisor D g j) U l = nativePositionPlaneMarkedTaylorContact labels D g j U l := rfl

/-- If the signed untrimmed contracted coefficients transport to the
earlier shell, so does the actual terminal contact with its separate
unary term. All three terms use the common incoming divisor. -/
theorem nativePositionPlaneMarkedTaylorContactWith_half_of_coefficient_half
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G G' : NativePositionShellGeometry) (incoming : ℂ)
    (U : NativePositionWords labels) (l : NativePositionLocalLabel 1) :
    let V := nativePositionPlaneWords_half labels U
    let d (m : Fin 2) := if m = 0 then (1 : ℂ) else incoming⁻¹
    (∀ (i : I 1) (K : NativePositionProperUnarySubset (labels.colors 1 i)),
      let dirs : Fin 1 → Fin (labels.degree 1 i) → List (Fin 2) := fun _ => labels.directions 1 i
      let raw (geometry : NativePositionShellGeometry) (W : NativePositionWords labels) :=
        K.val.coefficient geometry 0 dirs (fun k => ⟨0,k⟩) (fun _ => W 1 i) (fun _ => d 1) 1
      ((Real.sqrt (1/2))^K.val.degree *
        (1/2 : ℝ)^(ordinaryJetOrder (K.val.directions dirs) + 1) / (1/2 : ℝ)^2) •
        (raw G' U).map (fun x => (1/2 : ℝ) • x) = raw G V) →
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
    nativePositionPlaneMarkedTaylorContactWith labels G incoming V l =
      nativePositionPlaneMarkedTaylorContactWith labels G' incoming U l := by
  intro V d hUnary h
  unfold nativePositionPlaneMarkedTaylorContactWith
  dsimp only
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply tsum_congr
      intro i
      let f := labels.degree 1 i
      let W := d 1^(f/2) • U 1 i
      let c := (Real.sqrt (1/2))^f * (1/2 : ℝ)^(ordinaryJetOrder (labels.directions 1 i)+1) /
        (1/2 : ℝ)^2
      let half (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) := (1/2 : ℝ) • x
      change nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        nativePositionTrimGeometryP (labels.colors 1 i) 1
        (d 1^(f/2) • (c • (U 1 i).map half)) l = _
      rw [smul_comm (d 1^(f/2))]
      have hw : W.map half = d 1^(f/2) • (U 1 i).map half := VectorMeasure.map_smul _
      rw [← hw]
      exact nativePositionPlaneMarkedContactAmplitude_half_engineering
        (nativePositionCarryTrim labels i) (labels.colors 1 i) 1 W l
    · apply tsum_congr
      intro i
      apply tsum_congr
      intro K
      have hk := hUnary i K
      dsimp only at hk ⊢
      rw [← hk]
      exact nativePositionPlaneMarkedContactAmplitude_half_engineering
        (K.val.trim (fun _ => labels.directions 1 i) (nativePositionSourceDegree_le 1))
        K.val.colors 1 _ l
  · exact tsum_congr fun n => tsum_congr fun p => tsum_congr fun K => by
      have hk := h (n+1) p K
      dsimp only at hk ⊢
      rw [← hk]
      exact nativePositionPlaneMarkedContactAmplitude_half_engineering
        (K.val.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le 1))
        K.val.colors 1 _ l

end TiltedIsing.Impl.Reference.Packet7R1
