-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnBirth
public import TiltedIsing.Impl.Reference.PlaneMarkedTaylorContact
import all TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import Mathlib.Tactic

/-! # Carry subtraction for a bare marked plane birth -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The active Taylor contact of a bare ordered pair atom is its
amplitude, with positive sign. -/
theorem nativePositionPlaneMarkedContactAmplitude_pairAtom
    (trim : NativePositionTrim 2 1 (fun _ => []))
    (χ : Bool) (u : ℂ) :
    nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP
      (nativePositionLocalPairColors χ) 1 (VectorMeasure.dirac 0 u)
      (nativePositionLocalPairColors χ) = u := by
  cases trim with
  | keep h => norm_num [ordinaryJetOrder] at h
  | quadratic _ hm _ => omega
  | slope _ hm _ => omega
  | quartic hf _ _ => omega
  | marked hf hm ho =>
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors χ
    have hs : nativePositionQuadraticContactSign b b (fun _ => []) (fun _ => []) = 1 := by
      dsimp only [b]
      cases χ <;> simp [nativePositionQuadraticContactSign, nativePositionLocalPairColors,
        nativePositionLocalColorIndex]
    have hread : nativePositionContactAmplitude (m := 1) (.marked hf hm ho) nativePositionTrimGeometryP
        b 1 (VectorMeasure.dirac 0 u) b =
        nativePositionQuadraticContactSign b b (fun _ => []) (fun _ => []) *
          nativePositionTrimFirstContact nativePositionTrimGeometryP (.inr (0 : Fin 1))
            (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) u) := by
      unfold nativePositionContactAmplitude
      rw [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 b from rfl)]
      simp only [inv_one, one_pow, one_mul, NativePositionTrim.contactAmplitudes,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    change nativePositionContactAmplitude (.marked hf hm ho) _ b 1 _ b = u
    rw [hread, hs, one_mul]
    exact VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)

/-- On the birth label, the direct carried atom has exactly the
outgoing unit amplitude multiplied by the native carry. -/
theorem nativeSeedLabels_planeActiveCarryContact_eq
    {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hd : nativeDivisor D g j ≠ 0) (hd' : nativeDivisor D g (j+1) ≠ 0)
    (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let labels := nativeSeedLabels ord (decide (w = 1))
    let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
    let geom := nativePositionTrimGeometryP
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    (∑' l : nativeSeedIndex (I 0) 1, nativePositionContactAmplitude (nativePositionCarryTrim labels l)
      geom (labels.colors 1 l) 1
      ((nativeDivisor D g j)⁻¹ ^ (labels.degree 1 l/2) • U 1 l) b) =
      nativeCarry D j g * nativeSourceUnitAtomAmplitude D g (j+1) := by
  intro labels U geom b
  let term (l : nativeSeedIndex (I 0) 1) := nativePositionContactAmplitude (m := 1)
    (nativePositionCarryTrim labels (m := 1) l) geom (labels.colors 1 l) 1
    ((nativeDivisor D g j)⁻¹ ^ (labels.degree 1 l/2) • U 1 l) b
  have hsum := (hasSum_unique (fun l : PUnit => term l)).tsum_eq
  change (∑' l, term l) = _
  rw [show (∑' l, term l) = term PUnit.unit from hsum]
  dsimp only [term]
  have hpow : labels.degree 1 PUnit.unit / 2 = 1 := by
    change 2 / 2 = 1
    norm_num
  rw [hpow, pow_one]
  change nativePositionContactAmplitude (m := 1) (nativePositionCarryTrim labels (m := 1) PUnit.unit) geom b 1
    ((nativeDivisor D g j)⁻¹ • VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
      (nativeSourceUnitAtomAmplitude D g j)) b =
    nativeCarry D j g * nativeSourceUnitAtomAmplitude D g (j+1)
  rw [vectorMeasure_smul_dirac]
  let trim : NativePositionTrim 2 1 (fun _ => []) := nativePositionCarryTrim labels (m := 1) PUnit.unit
  refine (nativePositionPlaneMarkedContactAmplitude_pairAtom trim (decide (w = 1)) _).trans ?_
  simp only [nativeCarry, nativeSourceUnitAtomAmplitude, ← mul_assoc,
    inv_mul_cancel₀ hd, inv_mul_cancel₀ hd', one_mul]

/-- After its incoming field division the marked unit has the same
coincidence amplitude at every depth of the fixed chart. -/
theorem nativeSourceUnitAtomAmplitude_divisor_cancel
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hj : nativeDivisor D g j ≠ 0) :
    (nativeDivisor D g j)⁻¹ * nativeSourceUnitAtomAmplitude D g j =
      ((packet7InitialRadius D/2)^3 * (packet7C3Parameters D).sqrtDisc : ℝ)⁻¹ *
        (packet7InitialRadius D/2 : ℂ)^2 := by
  simp only [nativeSourceUnitAtomAmplitude, ← mul_assoc, inv_mul_cancel₀ hj, one_mul]

/-- Carry subtraction at zero lag leaves the signed positive-order plane
Wick rows. There is no proper unary row of the two-field birth atom. -/
theorem nativePositionPlaneBirthContact_sub_carry
    {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hd : nativeDivisor D g j ≠ 0) (hd' : nativeDivisor D g (j+1) ≠ 0)
    (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let labels := nativeSeedLabels ord (decide (w = 1))
    let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
    let lab := nativePositionLocalPairColors (decide (w = 1))
    let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    nativePositionPlaneMarkedTaylorContact labels D g j U lab -
      nativeCarry D j g * nativeSourceUnitAtomAmplitude D g (j+1) =
    ∑' n : ℕ, ∑' p : NativePositionShellTuple (nativeSeedIndex (I 0)) 1 (n+1),
      ∑' K : {K : NativePositionRetainedSubset (fun k => labels.degree _ (p k))
          (fun k => labels.colors _ (p k)) // 0 < K.pairs},
        let dirs := fun k => labels.directions _ (p k)
        nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 1))
          nativePositionTrimGeometryP K.val.colors 1
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs nativePositionTupleSource
            (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1) lab := by
  intro labels U lab d
  unfold nativePositionPlaneMarkedTaylorContact
  have hne : (1 : Fin 2) ≠ 0 := by decide
  simp only [if_neg hne]
  rw [nativeSeedLabels_planeActiveCarryContact_eq ord D g w j hd hd' U₀]
  letI hEmpty (l : nativeSeedIndex (I 0) 1) :
      IsEmpty (NativePositionProperUnarySubset (labels.colors 1 l)) :=
    ⟨fun K => by
      have h := K.val.pairs_eq_zero_of_sum_eq_two (by simp; rfl)
      exact absurd K.property (by rw [h]; exact lt_irrefl 0)⟩
  simp only [tsum_empty, tsum_zero, add_zero, add_sub_cancel_left, d]

/-- Halving the positions in the later incoming unit identifies it with the
earlier incoming unit after their respective field divisions. The
two-field, one-source engineering factor for this dilation is one. -/
theorem nativeSourceUnitAtom_align_half
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hj : nativeDivisor D g j ≠ 0) (hj' : nativeDivisor D g (j+1) ≠ 0) :
    let X := (Fin 2 ⊕ Fin 1) → ℝ × ℝ
    (((nativeDivisor D g (j+1))⁻¹ : ℂ) •
      VectorMeasure.dirac (0 : X) (nativeSourceUnitAtomAmplitude D g (j+1))).map
        (fun x : X => (1/2 : ℝ) • x) =
      (nativeDivisor D g j)⁻¹ • VectorMeasure.dirac (0 : X) (nativeSourceUnitAtomAmplitude D g j) := by
  intro X
  rw [vectorMeasure_smul_dirac, vectorMeasure_smul_dirac,
    map_dirac' _ (by fun_prop : Measurable (fun x : X => (1/2 : ℝ) • x)), smul_zero,
    nativeSourceUnitAtomAmplitude_divisor_cancel D g (j+1) hj',
    nativeSourceUnitAtomAmplitude_divisor_cancel D g j hj]

end TiltedIsing.Impl.Reference.Packet7R1
