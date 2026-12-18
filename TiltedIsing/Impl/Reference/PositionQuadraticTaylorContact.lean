-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticAtoms
public import TiltedIsing.Impl.Reference.PositionOrdinaryContactLimit
import Mathlib.Tactic

/-! # Normalization and orientation of the ordinary quadratic contact block -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

private theorem quadraticContactAmplitude_eq_zero_of_noncanonical
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (G : NativePositionTrimGeometry) (raw : Fin f → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2))
    (h : nativePositionLocalColorIndex (β 1) < nativePositionLocalColorIndex (β 0) ∨
      nativePositionQuadraticContactDirs slope 0 ≠ [] ∨ (β 0 = β 1 ∧ slope = none)) :
    nativePositionContactAmplitude (m := 0) tr G raw ζ μ (.inl (β, slope)) = 0 := by
  classical
  by_cases hf : f = 2
  · subst f
    have h' : nativePositionLocalColorIndex (β 1) < nativePositionLocalColorIndex (β 0) ∨
        nativePositionQuadraticContactDirs slope 0 ≠ [] ∨
        (β 0 = β 1 ∧ nativePositionQuadraticContactDirs slope 1 = []) :=
      h.imp_right (Or.imp_right (fun ⟨hβ, hs⟩ => ⟨hβ, by simp [hs, nativePositionQuadraticContactDirs]⟩))
    unfold nativePositionContactAmplitude
    rw [dite_eq_left (show (2 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inl (β, slope)) from rfl)]
    change ζ⁻¹ ^ (2 / 2 : ℕ) * (((tr.contactAmplitudes G μ).map fun (d, a) =>
      nativePositionQuadraticContactSign raw β d (nativePositionQuadraticContactDirs slope) * a).sum) = 0
    simp only [nativePositionQuadraticContactSign, h', if_true, zero_mul]
    induction tr.contactAmplitudes G μ with
    | nil => simp
    | cons hd tl ih => simpa only [List.map_cons, List.sum_cons, zero_add] using ih
  · have hn : f ≠ nativePositionLocalWordLabels.degree 0 (.inl (β, slope)) := hf
    simp [nativePositionContactAmplitude, hn]

/-- The signed ordinary shell sets the reversed colour order, first-field
derivatives, and repeated bare fields to zero on the quadratic labels. -/
theorem nativePositionShellQuadraticContact_eq_zero_of_noncanonical
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry)
    (η ζ : ℂ) (U : NativePositionWords labels)
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2))
    (h : nativePositionLocalColorIndex (β 1) < nativePositionLocalColorIndex (β 0) ∨
      nativePositionQuadraticContactDirs slope 0 ≠ [] ∨ (β 0 = β 1 ∧ slope = none)) :
    nativePositionShellTaylorContacts labels G T η ζ U 0 (.inl (β, slope)) = 0 := by
  unfold nativePositionShellTaylorContacts
  simp only [quadraticContactAmplitude_eq_zero_of_noncanonical _ _ _ _ _ β slope h,
    tsum_zero, add_zero]

private theorem quadraticContactAmplitude_eq_inv_mul_undivided
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (G : NativePositionTrimGeometry) (raw : Fin f → Bool × Bool) (ζ : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)) :
    nativePositionContactAmplitude (m := 0) tr G raw ζ μ (.inl (β, slope)) =
      ζ⁻¹ * nativePositionContactAmplitude (m := 0) tr G raw 1 μ (.inl (β, slope)) := by
  classical
  by_cases hf : f = 2
  · subst f
    simpa only [Nat.reduceDiv, pow_one] using
      (nativePositionContactAmplitude_eq_mul_undivided (m := 0) tr G raw ζ μ (.inl (β, slope)))
  · have hn : f ≠ nativePositionLocalWordLabels.degree 0 (.inl (β, slope)) := hf
    simp [nativePositionContactAmplitude, hn]

/-- The signed shell division on any ordinary quadratic label is
one inverse factor of the outgoing field normalization. -/
theorem nativePositionShellQuadraticContact_eq_inv_mul_undivided
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry)
    (η ζ : ℂ) (U : NativePositionWords labels)
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)) :
    nativePositionShellTaylorContacts labels G T η ζ U 0 (.inl (β, slope)) =
      ζ⁻¹ * nativePositionShellTaylorContacts labels G T η 1 U 0 (.inl (β, slope)) := by
  unfold nativePositionShellTaylorContacts
  simp only [ite_true]
  conv_lhs =>
    simp only [quadraticContactAmplitude_eq_inv_mul_undivided _ _ _ ζ,
      tsum_mul_left, ← mul_add]

/-- The positive-chirality second contact cancels the outgoing kinetic
subtraction when its undivided value is the native raw slope. -/
theorem nativePositionShellKineticContact_sub_eq_zero_of_raw_second
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (κ : ℂ)
    (hκ : nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) 1 U 0
        (nativePositionKineticLabel true 1) = κ)
    (hz : nativeStepRatio D g (j+1) = -(Complex.I * κ)) :
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) U 0
        (nativePositionKineticLabel true 1) -
      nativePositionKineticContacts D g (j+1) 0 (nativePositionKineticLabel true 1) = 0 := by
  have h := nativePositionShellQuadraticContact_eq_inv_mul_undivided labels
    (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP
    (nativeDivisor D g j) (nativeDivisor D g (j+1)) U (nativePositionLocalPairColors true) (some (1, 1))
  change nativePositionShellTaylorContacts _ _ _ _ _ _ _ (nativePositionKineticLabel true 1) =
    _ * nativePositionShellTaylorContacts _ _ _ _ _ _ _ (nativePositionKineticLabel true 1) at h
  rw [h, hκ, sub_eq_zero]
  simp [nativePositionKineticLabel, nativePositionKineticContacts, nativePositionLocalPairColors, hz]
  linear_combination (nativeDivisor D g (j+1))⁻¹ * κ * Complex.I_sq

end TiltedIsing.Impl.Reference.Packet7R1
