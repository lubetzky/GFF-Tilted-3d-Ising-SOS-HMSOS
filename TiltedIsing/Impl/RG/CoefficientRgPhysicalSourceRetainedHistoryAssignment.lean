-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedBilinear
import Mathlib.Tactic

/-! # Wick arrays of a marked bilinear with one retained leg -/

public section

namespace TiltedIsing.Impl.RG

/-- For the one-retained sector, centering the two marked sites has the
same contracted arrays as moving the single contracted leg. In the
retained array it replaces just the designated site and preserves every
jet label (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_centeredAssignment
    {q n : ℕ} (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (contracted : Fin (q + q + n)) (slot : Fin n)
    (hc : contracted.val < q + q) (source : ℤ × ℤ) :
    let retained := sourceRetainedBlock q n slot
    let z₁ := Function.update z contracted ((z contracted).1, source)
    let z₂ := Function.update z₁ retained ((z₁ retained).1, source)
    (z₂ ∘ sourceBlackBlock q n = z₁ ∘ sourceBlackBlock q n) ∧
    (z₂ ∘ sourceWhiteBlock q n = z₁ ∘ sourceWhiteBlock q n) ∧
    (fun i => (z₂ (sourceRetainedBlock q n i)).1) =
      (fun i => (z (sourceRetainedBlock q n i)).1) ∧
    (fun i => (z₂ (sourceRetainedBlock q n i)).2) =
      Function.update (fun i => (z (sourceRetainedBlock q n i)).2) slot source := by
  intro retained z₁ z₂
  have hret (i : Fin n) : (sourceRetainedBlock q n i).val = q + q + i.val := rfl
  have hblack (i : Fin q) : (sourceBlackBlock q n i).val = i.val := rfl
  have hwhite (i : Fin q) : (sourceWhiteBlock q n i).val = q + i.val := rfl
  have hret' : retained.val = q + q + slot.val := hret slot
  have hnc (i : Fin n) : sourceRetainedBlock q n i ≠ contracted := by
    intro h
    have hv := congrArg Fin.val h
    rw [hret i] at hv
    omega
  have hz₁ (i : Fin n) : z₁ (sourceRetainedBlock q n i) = z (sourceRetainedBlock q n i) :=
    Function.update_of_ne (hnc i) _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i
    apply Function.update_of_ne
    intro h
    have hv := congrArg Fin.val h
    rw [hblack i, hret'] at hv
    have := i.isLt
    omega
  · funext i
    apply Function.update_of_ne
    intro h
    have hv := congrArg Fin.val h
    rw [hwhite i, hret'] at hv
    have := i.isLt
    omega
  · funext i
    by_cases hi : i = slot
    · subst i
      change (Function.update z₁ retained ((z₁ retained).1, source) retained).1 = (z retained).1
      rw [Function.update_self, hz₁ slot]
    · have hn : sourceRetainedBlock q n i ≠ retained :=
        fun h => hi ((sourceRetainedBlock q n).injective h)
      change (Function.update z₁ retained ((z₁ retained).1, source)
        (sourceRetainedBlock q n i)).1 = _
      rw [Function.update_of_ne hn, hz₁ i]
  · funext i
    by_cases hi : i = slot
    · subst i
      change (Function.update z₁ retained ((z₁ retained).1, source) retained).2 = _
      rw [Function.update_self, Function.update_self]
    · have hn : sourceRetainedBlock q n i ≠ retained :=
        fun h => hi ((sourceRetainedBlock q n).injective h)
      change (Function.update z₁ retained ((z₁ retained).1, source)
        (sourceRetainedBlock q n i)).2 = _
      rw [Function.update_of_ne hn, hz₁ i, Function.update_of_ne hi]

/-- In the zero-retained sector both marked moves leave the complete
retained word fixed. Thus the signed subtraction in that sector can be
represented at the original output sites without a sampling term
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGContractedHistory_centeredAssignment
    {q n : ℕ} (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (first second : Fin (q + q + n)) (hfirst : first.val < q + q)
    (hsecond : second.val < q + q) (source : ℤ × ℤ) :
    let z₁ := Function.update z first ((z first).1, source)
    let z₂ := Function.update z₁ second ((z₁ second).1, source)
    z₂ ∘ sourceRetainedBlock q n = z ∘ sourceRetainedBlock q n := by
  intro z₁ z₂
  funext i
  have hne (k : Fin (q + q + n)) (hk : k.val < q + q) :
      sourceRetainedBlock q n i ≠ k := by
    intro h
    have hv : q + q + i.val = k.val := congrArg Fin.val h
    omega
  change Function.update z₁ second ((z₁ second).1, source)
    (sourceRetainedBlock q n i) = z (sourceRetainedBlock q n i)
  rw [Function.update_of_ne (hne second hsecond)]
  exact Function.update_of_ne (hne first hfirst) _ _

end TiltedIsing.Impl.RG
