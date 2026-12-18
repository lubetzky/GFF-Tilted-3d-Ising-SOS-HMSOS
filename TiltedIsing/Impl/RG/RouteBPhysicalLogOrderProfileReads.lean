-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedProfileRead

/-! # Tested Fourier regrouping on a single logarithmic order -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap
open TiltedIsing.Impl.Reference

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Restrict the ordered-profile read to one connected order. All source
labels and the common Haar area are inherited from the finite-window read. -/
theorem routeB_markedOccurrenceOrder_hasSum_of_modeReads
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L : ℝ) (hL : 0 < L)
    (r : ℕ) (A : Packet9MarkedOccurrence m → VM 0 m)
    (hA : ∀ o, IsFiniteMeasure (A o).variation)
    (S : (Fin m → Bool) → Fin m → Finset (ℤ × ℤ))
    (v : (Fin m → Bool) → (Fin m → ℤ × ℤ) → ℂ) :
    let T := packet7InitialRadius D / 2 * L
    let I (χ : Fin m → Bool) := (Fintype.piFinset (S χ)).filter (fun q => ∑ i, q i = 0)
    let C (χ : Fin m → Bool) (i : Fin m) :=
      packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i (χ i)))
    let phase (q : Fin m → ℤ × ℤ) (x : Pos 0 m) :=
      ∏ i, referenceUV_densityPhase T (-q i)
        (referenceUV_relativeTorusPositions T (.inr anchor) x (.inr i))
    let Fibre := {o : Packet9MarkedOccurrence m // o.2.2.1.r = r}
    (∀ χ i q, q ∉ S χ i → C χ i q = 0) →
    (∀ χ q, q ∈ I χ →
      HasSum (fun o : Fibre =>
        if o.val.1 = χ ∧ o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1 then
          (T : ℂ)^2 * ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; A o.val]
        else 0) (v χ q)) →
    HasSum (fun o : Fibre => ∫ᵛ x, packet9MarkedOccurrenceTest D anchor J L o.val x
      ∂[ContinuousLinearMap.mul ℝ ℂ; A o.val])
      (∑ χ, ∑ q ∈ I χ, (∏ i, C χ i (q i)) * v χ q) := by
  classical
  intro T I C phase Fibre hS hRead
  let keep (o : Packet9MarkedOccurrence m) := o.2.2.1.r = r
  let B (o : Packet9MarkedOccurrence m) := if keep o then A o else 0
  have hB (o : Packet9MarkedOccurrence m) : IsFiniteMeasure (B o).variation := by
    by_cases h : keep o
    · simpa only [B, ite_eq_left h] using hA o
    · simp only [B, ite_eq_right h, VectorMeasure.variation_zero]
      infer_instance
  have hMode (χ : Fin m → Bool) (q : Fin m → ℤ × ℤ) (hq : q ∈ I χ) :
      HasSum (fun o =>
        if o.1 = χ ∧ o.2.1 = packet9MarkedChiralityColour ∘ o.1 then
          (T : ℂ)^2 * ∫ᵛ x, phase q x ∂[ContinuousLinearMap.mul ℝ ℂ; B o]
        else 0) (v χ q) := by
    apply (hasSum_subtype_iff_of_support_subset (s := {o | keep o}) ?_).mp
    · exact (hRead χ q hq).congr_fun fun o => by
        have ho : keep o.val := o.property
        simp only [Function.comp_apply, B, ite_eq_left ho]
    · intro o h
      by_contra ho
      apply h
      simp [B, show ¬keep o from ho]
  have h := packet9MarkedOccurrenceTest_hasSum_of_modeReads D anchor J L hL B hB S v hS hMode
  have hSupport : Function.support (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest D anchor J L o x
      ∂[ContinuousLinearMap.mul ℝ ℂ; B o]) ⊆ {o | keep o} := by
    intro o h
    by_contra ho
    apply h
    simp [B, show ¬keep o from ho]
  exact ((hasSum_subtype_iff_of_support_subset hSupport).mpr h).congr_fun fun o => by
    have ho : keep o.val := o.property
    simp only [Function.comp_apply, B, ite_eq_left ho]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
