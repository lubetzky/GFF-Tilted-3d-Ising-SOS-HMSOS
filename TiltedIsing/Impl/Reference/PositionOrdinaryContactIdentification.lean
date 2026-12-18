-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticTaylorContact
public import TiltedIsing.Impl.Reference.PositionShellWithContacts
import Mathlib.Tactic

/-! # Ordinary contact identification on the canonical labels -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- Reversed colour order, first-field derivatives and repeated bare fields
make no contribution to the signed quadratic contact after kinetic subtraction. -/
theorem nativePositionOrdinaryContact_sub_eq_prescribed_of_noncanonical
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (η : ℂ)
    (U : NativePositionWords labels) (β : Fin 2 → Bool × Bool)
    (slope : Option (Fin 2 × Fin 2))
    (h : nativePositionLocalColorIndex (β 1) < nativePositionLocalColorIndex (β 0) ∨
      nativePositionQuadraticContactDirs slope 0 ≠ [] ∨ (β 0 = β 1 ∧ slope = none)) :
    nativePositionShellTaylorContacts labels G T η (nativeDivisor D g j) U 0 (.inl (β, slope)) -
      nativePositionKineticContacts D g j 0 (.inl (β, slope)) =
        nativePositionPrescribedContacts D g w j 0 (.inl (β, slope)) := by
  rw [nativePositionShellQuadraticContact_eq_zero_of_noncanonical _ _ _ _ _ _ _ _ h]
  change 0 - _ = nativePositionPrescribedOrdinaryContacts D g j (.inl (β, slope))
  rw [show nativePositionPrescribedOrdinaryContacts D g j (.inl (β, slope)) = 0 from rfl, sub_eq_zero]
  cases slope with
  | none => rfl
  | some p =>
    obtain ⟨field, axis⟩ := p
    change 0 = (if field = 1 ∧ β = nativePositionLocalPairColors (β 0).1 then _ else 0)
    rw [if_neg]
    rintro ⟨rfl, hβ⟩
    rw [hβ] at h
    simp [nativePositionLocalPairColors, nativePositionLocalColorIndex,
      nativePositionQuadraticContactDirs] at h
    exact (Nat.not_lt_of_ge (Nat.le_succ _)) h

/-- The signed quartic extraction and the prescribed contact both use the
same single ordered representative. -/
theorem nativePositionOrdinaryContact_sub_eq_prescribed_of_otherQuartic
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (G : NativePositionShellGeometry) (T : NativePositionTrimGeometry)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (η : ℂ)
    (U : NativePositionWords labels) (β : Fin 4 → Bool × Bool)
    (hβ : β ≠ nativePositionLocalQuarticColors) :
    nativePositionShellTaylorContacts labels G T η (nativeDivisor D g j) U 0 (.inr β) -
      nativePositionKineticContacts D g j 0 (.inr β) =
        nativePositionPrescribedContacts D g w j 0 (.inr β) := by
  classical
  change _ - 0 = nativePositionPrescribedOrdinaryContacts D g j (.inr β)
  simp only [sub_zero, nativePositionPrescribedOrdinaryContacts, ite_eq_right hβ]
  have hzero {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
      (raw : Fin f → Bool × Bool) (ζ : ℂ) (μ : MeasureTheory.VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      nativePositionContactAmplitude (m := 0) tr T raw ζ μ (.inr β) = 0 := by
    by_cases hf : f = 4
    · subst f
      unfold nativePositionContactAmplitude
      rw [dite_eq_left (show (4 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inr β) from rfl)]
      change ζ⁻¹ ^ (4 / 2 : ℕ) * (((tr.contactAmplitudes T μ).map fun (d, a) =>
        nativePositionQuarticContactSign raw β * a).sum) = 0
      simp only [nativePositionQuarticContactSign, ite_eq_right hβ, zero_mul]
      induction tr.contactAmplitudes T μ with
      | nil => simp
      | cons hd tl ih => simpa only [List.map_cons, List.sum_cons, zero_add] using ih
    · have hn : f ≠ nativePositionLocalWordLabels.degree 0 (.inr β) := hf
      simp only [nativePositionContactAmplitude, dite_eq_right hn]
  simp only [nativePositionShellTaylorContacts, hzero, tsum_zero, add_zero]

end TiltedIsing.Impl.Reference.Packet7R1
