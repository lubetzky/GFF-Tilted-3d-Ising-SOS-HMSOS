-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedMarginal
public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
public import TiltedIsing.Impl.Reference.W4MarkedWickDep
import Mathlib.Tactic

/-! # The one-source Wick rows as plane label terms

`planeTerm_factorial_eq_markedWickLabelSymbol` is the one-source analogue of
`planeTerm_factorial_eq_wickLabelSymbol`: for a row `a` of `NativePositionMarkedWickIndex`, the
reciprocal factorial times the plane term of the blocks `Up` (the marked root block rescaled and
restricted to its field coordinates, the other blocks unchanged) is the seed factor times the plane
label term of the field restriction of the untrimmed marked Wick row. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

private theorem planeOutputTerm_cast' (D : AdaptedInfraredCutoffData) {n N : ℕ}
    (col : Fin n → Bool × Bool) (dirs : Fin n → List (Fin 2))
    (ν : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (α : Fin N → Fin 4) (u : Fin N → ℝ × ℝ) (h : n = N) :
    planeOutputTerm D col ν dirs (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k)) =
      ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
        planeColourLeaf (r := 0) (f := fun _ => n) (v := 0) D col ν dirs
          (fun k => α (π (Fin.cast h k))) (fun k => u (π (Fin.cast h k))) := by
  subst N
  rfl

/-- The fermion restriction to zero source slots is the identity. -/
theorem fermionRestrict_zero (f : ℕ) : fermionRestrict f 0 = id := by
  funext x i
  rcases i with k | k
  · rfl
  · exact k.elim0

theorem VectorMeasure.map_fermionRestrict_zero {f : ℕ}
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : μ.map (fermionRestrict f 0) = μ := by
  rw [fermionRestrict_zero, VectorMeasure.map_id]

/-- A scalar multiple of the retained-subset coefficient is the coefficient with the scalar absorbed
in the order factor. -/
theorem NativePositionRetainedSubset.smul_coefficient {r m : ℕ} {f src : Fin (r + 1) → ℕ}
    {col : ∀ v, Fin (f v) → Bool × Bool} (K : NativePositionRetainedSubset f col)
    (geometry : NativePositionShellGeometry) (root : Fin (r + 1))
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r + 1) → ℂ) (b orderFactor : ℂ) :
    b • K.coefficient geometry root dirs keepSource U inputScale orderFactor =
      K.coefficient geometry root dirs keepSource U inputScale (b * orderFactor) := by
  classical
  unfold NativePositionRetainedSubset.coefficient
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [nativePositionPlacedHistoryRow_factor geometry K.occurrences K.pick H root _ _ dirs
      keepSource _ U (orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)),
    nativePositionPlacedHistoryRow_factor geometry K.occurrences K.pick H root _ _ dirs
      keepSource _ U (b * orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)),
    smul_smul]
  congr 1
  ring

/-- **The row identity of the one-source Wick sum.**  For a row `a` of the one-source Wick index,
the reciprocal factorial of the number of non-root vertices times the plane term of the blocks `Up`
(the root block is the marked block rescaled by `b₀` and by the divisor power and restricted to its
field coordinates, the other blocks are unchanged) is the seed factor times the plane label term of
the field restriction of the untrimmed marked Wick row rescaled by `b₀`.  The hypothesis is the finite
mass of the placed history densities of the blocks with their source slot. -/
theorem planeTerm_factorial_eq_markedWickLabelSymbol
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    [∀ m l, IsFiniteMeasure (U m l).variation] (b₀ : ℂ)
    (Up : ∀ m (l : I m), VectorMeasure ((Fin (labels.degree m l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hUp0 : ∀ l, Up 0 l = U 0 l)
    (hUp1 : ∀ l, Up 1 l = markedPush (nativePositionMarkedUntrimmedDegree labels)
      (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels D g j U ℓ) (Sum.inl l))
    (a : NativePositionMarkedWickIndex labels)
    (hmass : PlaneHistoryMass D g j a.2.val 0 (fun v => labels.directions _ (a.1.2 v))
      (fun v => U _ (a.1.2 v)) 1)
    {n : ℕ} (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ) :
    ((Nat.factorial a.1.1 : ℂ)⁻¹) * planeTerm D g j (fun k => (packet7C3SeedPhysicalFactor D k : ℂ))
        (fun v => labels.colors _ (a.1.2 v)) (fun v => Up _ (a.1.2 v))
        (fun v => labels.directions _ (a.1.2 v)) α u 0 1 a.2.val =
      (packet7C3SeedPhysicalFactor D (n + 2) : ℂ) *
        planeLabelTerm D (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedColors labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (markedPush (nativePositionMarkedUntrimmedDegree labels)
            (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels D g j U ℓ)) (n + 2)
          (Sum.inr a) α u := by
  classical
  obtain ⟨⟨r, l⟩, K, hK⟩ := a
  let ζ := nativeDivisor D g j
  let c : Fin (r + 1) → ℂ :=
    Fin.cases (b₀ * ζ⁻¹ ^ (labels.degree 1 (l 0) / 2)) (fun _ => 1)
  have hUpc : (fun v => Up (nativePositionTupleSector 1 v) (l v)) =
      fun v => c v • (U (nativePositionTupleSector 1 v) (l v)).map
        (fermionRestrict (labels.degree (nativePositionTupleSector 1 v) (l v))
          (nativePositionTupleSector 1 v).val) := by
    have h1 : ∀ x : I 1, Up 1 x = (b₀ * ζ⁻¹ ^ (labels.degree 1 x / 2)) •
        (U 1 x).map (fermionRestrict (labels.degree 1 x) 1) := by
      intro x
      rw [hUp1]
      change (b₀ • ((ζ⁻¹ ^ (labels.degree 1 x / 2)) • U 1 x)).map
        (fermionRestrict (labels.degree 1 x) 1) = _
      rw [VectorMeasure.map_smul, VectorMeasure.map_smul, smul_smul]
    have h0 : ∀ x : I 0, Up 0 x = (1 : ℂ) •
        (U 0 x).map (fermionRestrict (labels.degree 0 x) 0) := by
      intro x
      rw [one_smul]
      exact (hUp0 _).trans (VectorMeasure.map_fermionRestrict_zero _).symm
    funext v
    refine Fin.cases ?_ (fun k => ?_) v
    · exact h1 (l 0)
    · exact h0 (l k.succ)
  have hc : ∏ v, c v = b₀ * ∏ v, (fun v : Fin (r + 1) =>
      if nativePositionTupleSector 1 v = 0 then (1 : ℂ) else ζ⁻¹) v ^
        (labels.degree (nativePositionTupleSector 1 v) (l v) / 2) := by
    simp [Fin.prod_univ_succ, c, nativePositionTupleSector]
  have h3 := planeTerm_factorial_eq_markedCoefficient_symbol D g j hz K 0
    (fun v => labels.directions _ (l v)) (nativePositionTupleSource (m := (1 : Fin 2)))
    (fun v => U _ (l v)) (fun v => if nativePositionTupleSector 1 v = 0 then (1 : ℂ) else ζ⁻¹)
    c b₀ hc hmass α u
  have hrow : markedPush (nativePositionMarkedUntrimmedDegree labels)
      (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels D g j U ℓ)
      (Sum.inr ⟨⟨r, l⟩, ⟨K, hK⟩⟩) =
      (K.coefficient (nativePositionShellGeometryP D g j) 0 (fun v => labels.directions _ (l v))
        (nativePositionTupleSource (m := (1 : Fin 2))) (fun v => U _ (l v))
        (fun v => if nativePositionTupleSector 1 v = 0 then (1 : ℂ) else ζ⁻¹) b₀).map
          (fermionRestrict K.degree 1) := by
    change (b₀ • K.coefficient (nativePositionShellGeometryP D g j) 0
        (fun v => labels.directions _ (l v)) (nativePositionTupleSource (m := (1 : Fin 2)))
        (fun v => U _ (l v)) (fun v => if nativePositionTupleSector 1 v = 0 then (1 : ℂ) else ζ⁻¹)
        1).map (fermionRestrict K.degree 1) = _
    rw [NativePositionRetainedSubset.smul_coefficient, mul_one]
  rw [hUpc, h3]
  by_cases h : K.degree = n + 2
  · have h' : nativePositionMarkedUntrimmedDegree labels (Sum.inr ⟨⟨r, l⟩, ⟨K, hK⟩⟩) = n + 2 := h
    rw [dite_eq_left h]
    unfold planeLabelTerm
    rw [dite_eq_left h', hrow]
    exact congrArg _ (planeOutputTerm_cast' D K.colors (K.directions fun v => labels.directions _ (l v))
      _ α u h)
  · have h' : ¬ nativePositionMarkedUntrimmedDegree labels (Sum.inr ⟨⟨r, l⟩, ⟨K, hK⟩⟩) = n + 2 := h
    rw [dite_eq_right h]
    unfold planeLabelTerm
    rw [dite_eq_right h', mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
