-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSelectedGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Finite signed split on the original torus and plane addresses

The split uses the total length of a regular address. An unavailable
torus lift is classified separately from an omitted original plane tuple.
The short comparison takes an equivalence on the short subtypes.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Classes of the original finite comparison. The matched short class
contains the two sides of the same short address. -/
inductive PhysicalT3ComparisonClass where
  | matchedShort
  | longTorus
  | longPlane
  | firstExceptional
  | omitted
  deriving DecidableEq

/-- A regular torus occurrence supplies its total shortest length.
An exceptional occurrence keeps the same native address. -/
@[expose] noncomputable def physicalT3TorusClass (T : RGTorusShape) :
    Option ℝ → PhysicalT3ComparisonClass
  | none => .firstExceptional
  | some length =>
    if length < vacuumTreeSystole T / 4 then .matchedShort else .longTorus

/-- A regular plane occurrence supplies its own total length. Omitted
tuples keep their original plane addresses. -/
@[expose] noncomputable def physicalT3PlaneClass (T : RGTorusShape) :
    Option ℝ → PhysicalT3ComparisonClass
  | none => .omitted
  | some length =>
    if length < vacuumTreeSystole T / 4 then .matchedShort else .longPlane

/-- Equality at the threshold is long on both native carriers. -/
theorem physicalT3_boundaryClass (T : RGTorusShape) :
    physicalT3TorusClass T (some (vacuumTreeSystole T / 4)) = .longTorus ∧
      physicalT3PlaneClass T (some (vacuumTreeSystole T / 4)) = .longPlane := by
  simp [physicalT3TorusClass, physicalT3PlaneClass]

/-- The exceptional branches are disjoint and never enter the short pairing. -/
theorem physicalT3_missingLiftClass (T : RGTorusShape) :
    physicalT3TorusClass T none = .firstExceptional ∧
      physicalT3PlaneClass T none = .omitted ∧
      physicalT3TorusClass T none ≠ physicalT3PlaneClass T none :=
  ⟨rfl, rfl, by intro h; cases h⟩

private theorem sum_class_split {I : Type*} [Fintype I]
    (classify : I → PhysicalT3ComparisonClass)
    (c₁ c₂ c₃ : PhysicalT3ComparisonClass) (h₁₂ : c₁ ≠ c₂) (h₁₃ : c₁ ≠ c₃)
    (h₂₃ : c₂ ≠ c₃) (h : ∀ i, classify i = c₁ ∨ classify i = c₂ ∨ classify i = c₃)
    (value : I → ℂ) :
    (∑ i, value i) = (∑ i : {i // classify i = c₁}, value i.val) +
      (∑ i : {i // classify i = c₂}, value i.val) +
      (∑ i : {i // classify i = c₃}, value i.val) := by
  have hclass (c : PhysicalT3ComparisonClass) :
      (∑ i : {i // classify i = c}, value i.val) =
        ∑ i ∈ Finset.univ.filter (fun i => classify i = c), value i :=
    (Finset.sum_subtype _ (fun i => by simp) _).symm
  simp only [hclass, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with hi | hi | hi
  · simp [hi, h₁₂, h₁₃]
  · simp [hi, Ne.symm h₁₂, h₂₃]
  · simp [hi, Ne.symm h₁₃, Ne.symm h₂₃]

/-- Given the two short address maps, the finite signed sum keeps both
long sides and all exceptional or omitted terms with their original
multiplicities. Each matched short row contributes one paired difference. -/
theorem physicalT3_cutoffSub_eq_classSums_of_shortEquiv
    {N P : Type*} [Fintype N] [Fintype P] (T : RGTorusShape)
    (lengthN : N → Option ℝ) (lengthP : P → Option ℝ)
    (amplitudeN : N → ℂ) (amplitudeP : P → ℂ)
    (short : {n // physicalT3TorusClass T (lengthN n) = .matchedShort} ≃
      {p // physicalT3PlaneClass T (lengthP p) = .matchedShort}) :
    (∑ n, amplitudeN n) - (∑ p, amplitudeP p) =
      (∑ n, (amplitudeN n.val - amplitudeP (short n).val)) +
      (∑ n : {n // physicalT3TorusClass T (lengthN n) = .longTorus}, amplitudeN n.val) -
      (∑ p : {p // physicalT3PlaneClass T (lengthP p) = .longPlane}, amplitudeP p.val) +
      (∑ n : {n // physicalT3TorusClass T (lengthN n) = .firstExceptional}, amplitudeN n.val) -
      (∑ p : {p // physicalT3PlaneClass T (lengthP p) = .omitted}, amplitudeP p.val) := by
  have hN (n : N) : physicalT3TorusClass T (lengthN n) = .matchedShort ∨
      physicalT3TorusClass T (lengthN n) = .longTorus ∨
      physicalT3TorusClass T (lengthN n) = .firstExceptional := by
    cases lengthN n with
    | none => exact Or.inr (Or.inr rfl)
    | some l =>
      by_cases hs : l < vacuumTreeSystole T / 4
      · exact Or.inl (by simp [physicalT3TorusClass, hs])
      · exact Or.inr (Or.inl (by simp [physicalT3TorusClass, hs]))
  have hP (p : P) : physicalT3PlaneClass T (lengthP p) = .matchedShort ∨
      physicalT3PlaneClass T (lengthP p) = .longPlane ∨
      physicalT3PlaneClass T (lengthP p) = .omitted := by
    cases lengthP p with
    | none => exact Or.inr (Or.inr rfl)
    | some l =>
      by_cases hs : l < vacuumTreeSystole T / 4
      · exact Or.inl (by simp [physicalT3PlaneClass, hs])
      · exact Or.inr (Or.inl (by simp [physicalT3PlaneClass, hs]))
  rw [sum_class_split _ _ _ _ (by decide) (by decide) (by decide) hN amplitudeN,
    sum_class_split _ _ _ _ (by decide) (by decide) (by decide) hP amplitudeP,
    Finset.sum_sub_distrib,
    short.sum_comp (fun p => amplitudeP p.val)]
  abel

end TiltedIsing.Impl.RG.Packet3
