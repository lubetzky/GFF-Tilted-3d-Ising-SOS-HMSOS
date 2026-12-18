-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesPaidRooted
import Mathlib.Tactic

/-! # Exact aggregation of the combined source carrier

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The rooted criterion uses the sum of interaction
and paid pure-source activities because that sum is exactly the
support aggregation of the combined physical input family.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Support-fiber aggregation commutes with a disjoint union of input
types. Overlapping supports and multiple patterns on one support are
retained exactly, without injectivity assumptions. -/
theorem firstSourceSupportActivity_sum {P Q X : Type*}
    (s : P → Finset X) (t : Q → Finset X)
    (b : P → ℝ≥0∞) (c : Q → ℝ≥0∞) :
    firstTreeSupportActivity (Sum.elim s t) (Sum.elim b c) =
      fun S => firstTreeSupportActivity s b S + firstTreeSupportActivity t c S := by
  funext S
  let e : ((Sum.elim s t) ⁻¹' {S}) ≃ (s ⁻¹' {S}) ⊕ (t ⁻¹' {S}) :=
    { toFun := fun p => match p with
        | ⟨.inl p,hp⟩ => .inl ⟨p,hp⟩
        | ⟨.inr q,hq⟩ => .inr ⟨q,hq⟩
      invFun := fun p => match p with
        | .inl p => ⟨.inl p.val,p.property⟩
        | .inr q => ⟨.inr q.val,q.property⟩
      left_inv := by rintro ⟨p,hp⟩; cases p <;> rfl
      right_inv := by intro p; cases p <;> rfl }
  unfold firstTreeSupportActivity
  calc
    _ = ∑' p : (s ⁻¹' {S}) ⊕ (t ⁻¹' {S}),
        Sum.elim (fun p => b p.val) (fun q => c q.val) p := by
      rw [← e.tsum_eq (Sum.elim (fun p => b p.val) (fun q => c q.val))]
      apply tsum_congr
      rintro ⟨p,hp⟩
      cases p <;> rfl
    _ = _ := Summable.tsum_sum ENNReal.summable ENNReal.summable

/-- Original interaction vertices plus only the active finite source
edges. Both sides retain every input multiplicity. -/
abbrev FirstSourceFiniteInput (J : Finset FirstSourceEdge) :=
  FirstTreeCanonicalInput ⊕ {e // e ∈ J}

/-- Inclusion in the full physical mixed-input carrier. -/
def firstSourceFiniteInputMap (J : Finset FirstSourceEdge) :
    FirstSourceFiniteInput J → FirstSourceCombinedInput :=
  Sum.map id Subtype.val

/-- The paid source activity in the rooted stability theorem is
exactly the second component of the mixed support aggregation. -/
theorem firstSourceFiniteInput_supportActivity
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (d a c : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (interaction : FirstTreeCanonicalInput → ℝ≥0∞) :
    firstTreeSupportActivity
      (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
        (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2)
      (Sum.elim interaction (fun e => ENNReal.ofReal
        (firstTreePaddedPatchEnvelope (firstSourceFreePatch e.val) D ζ d a c
          (firstSourceFreeCoefficient D.weights twist A e.val) W B))) =
    fun S => firstTreeSupportActivity
      (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2) interaction S +
      firstSourcePaidSupportActivity D ζ d a c W B twist J A S := by
  have he : (fun p : FirstSourceFiniteInput J => firstTreePatchSupport
      (firstSourceCombinedData L T (firstSourceFiniteInputMap J p)).2.2) =
      Sum.elim (fun p => firstTreePatchSupport (firstTreeCanonicalInputData L T p).2.2)
        (fun e : {e // e ∈ J} => firstTreePatchSupport (firstSourceFreePatch e.val)) := by
    funext p
    cases p <;> rfl
  rw [he,firstSourceSupportActivity_sum]
  rfl

end TiltedIsing.Impl.RG
