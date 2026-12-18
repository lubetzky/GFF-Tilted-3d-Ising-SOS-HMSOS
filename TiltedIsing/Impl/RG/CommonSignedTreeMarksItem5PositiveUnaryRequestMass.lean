-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCanonical
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryEnvelopeCount

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence
import Mathlib.Tactic

/-! # Compare a selected unary occurrence with its marked predecessor -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3
namespace Item5CenteredAddress

open Item5RemainderSlot (trimOccurrenceMass)

private theorem bindUniv_occurrenceMass {I : Type} [Fintype I]
    (B : I → Item5AddressFamily) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : Σ i, (B i).Ix) :
    trimOccurrenceMass (.bind (fun _ => Finset.univ) B) F w W v =
      trimOccurrenceMass (B v.1) F w W v.2 := by
  let A := Item5AddressFamily.bind (fun _ => Finset.univ) B
  have hs : v ∈ A.select F ↔ v.2 ∈ (B v.1).select F := by
    change v ∈ Finset.univ.sigma (fun i => (B i).select F) ↔ _
    exact Finset.mem_sigma.trans (and_iff_right (Finset.mem_univ _))
  by_cases hv : v.2 ∈ (B v.1).select F
  · exact (occurrenceMass_selected A F w W v (hs.mpr hv)).trans
      (occurrenceMass_selected (B v.1) F w W v.2 hv).symm
  · exact (occurrenceMass_excluded A F w W v (hs.not.mpr hv)).trans
      (occurrenceMass_excluded (B v.1) F w W v.2 hv).symm

private theorem scale_occurrenceMass (A : Item5AddressFamily) (z : ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : A.Ix) :
    trimOccurrenceMass (A.scale z) F w W v = ‖z‖ₑ * trimOccurrenceMass A F w W v := by
  by_cases hv : v ∈ A.select F
  · rw [occurrenceMass_selected (A.scale z) F w W v hv, occurrenceMass_selected A F w W v hv]
    simp only [Item5AddressFamily.scale, enorm_mul]
    ac_rfl
  · rw [occurrenceMass_excluded (A.scale z) F w W v hv, occurrenceMass_excluded A F w W v hv, mul_zero]

/-- The two zero requests contribute zero at each address. The
marked request uses precisely the original predecessor selection. -/
theorem unaryRequestList_occurrenceMass (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (s : Item5RemainderSlot) (α : ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let R : List Item5ChildRequest := [.localTerm 0, .oldRemainder s 0, .markedRemainder s α]
    let A := Item5ChildRequest.addressList old new marked none R
    ∀ v : A.Ix, trimOccurrenceMass A F w W v = 0 ∨
      ∃ i : (marked s).Ix,
        trimOccurrenceMass A F w W v =
          ‖α‖ₑ * trimOccurrenceMass (marked s) F w W i := by
  intro R A v
  change (Σ i : Fin 3, (Item5ChildRequest.addressFamily old new marked none (R.get i)).Ix) at v
  obtain ⟨i, v⟩ := v
  let B (i : Fin 3) := Item5ChildRequest.addressFamily old new marked none (R.get i)
  have he := bindUniv_occurrenceMass B F w W ⟨i, v⟩
  change trimOccurrenceMass A F w W ⟨i, v⟩ = trimOccurrenceMass (B i) F w W v at he
  rw [he]
  fin_cases i
  · left
    change trimOccurrenceMass (Item5AddressFamily.single 0) F w W v = 0
    have hv : v ∈ (Item5AddressFamily.single 0).select F := by
      change v ∈ (Finset.univ : Finset Unit)
      exact Finset.mem_univ (α := Unit) v
    exact (occurrenceMass_selected (.single 0) F w W v hv).trans
      (by simp [Item5AddressFamily.single])
  · left
    change trimOccurrenceMass ((old s).scale 0) F w W v = 0
    exact (scale_occurrenceMass (old s) 0 F w W v).trans (by simp only [enorm_zero, zero_mul])
  · right
    exact ⟨v, scale_occurrenceMass (marked s) α F w W v⟩

/-- On the genuine unary product, either the occurrence is zero or
its normalized mass is bounded by the corresponding marked
predecessor. There is no new endpoint tag or path weight. -/
theorem positiveUnary_occurrence_le {D : KernelChart} {j : ℕ}
    (d : JetKernelOneStepCanonicalSelfIndex) {e : SourceWord}
    (addr : Item5CenteredAddress d.datum.family e) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {g : JetKernelOneStepPairingData D.p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ (‖1 + KernelChart.z H‖ * cΓ)) (hκ : 0 ≤ κ) (hb : 0 < b)
    (hζ : 1 + KernelChart.z H ≠ 0)
    (l : Fin d.datum.external → JetLeg) (x : Fin d.datum.external → Pt)
    (hm : addr.2.2.2.2 = .inl 0) (hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let n := d.datum.external
    let slot := addr.childSlot l x 0
    let ζ := 1 + KernelChart.z H
    let A := addr.addressChildren (D := D) H H Γ Γ d.datum.mask g.value g.value l x old new marked
    let O := ENNReal.ofReal ((b ^ n * (s / 2) ^ (-engineeringDimension n e.length) / n.factorial) *
      ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e.get))))))
    let I := ENNReal.ofReal ((b ^ (d.1 + 2) * s ^ (-engineeringDimension (d.1 + 2) e.length) /
      (d.1 + 2).factorial) * (s ^ jetWordOrder slot.legs *
        Real.exp (κ * wickSpatialLength
          (wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get))))))
    ∀ v : A.Ix, trimOccurrenceMass A F w O v = 0 ∨
      ∃ i : (marked slot).Ix, d.datum.mask 0 slot.legs ∧
        trimOccurrenceMass A F w O v ≤
          item5PositiveUnaryColumnWeight d e.length ζ b cΓ *
            trimOccurrenceMass (marked slot) F w I i := by
  intro n slot ζ A O I v
  let α := if d.datum.mask 0 slot.legs then ζ⁻¹ ^ (slot.degree / 2) else 0
  obtain ⟨pull, hEq⟩ := addr.unary_occurrenceMass_eq (D := D) H Γ d.datum.mask g.value l x
    old new marked F w O hm hc
  let R : List Item5ChildRequest := [.localTerm 0, .oldRemainder slot 0, .markedRemainder slot α]
  let B := Item5ChildRequest.addressList old new marked none R
  let p := ‖addr.wickFactor (D := D) H H Γ Γ d.datum.mask g.value g.value l x‖ₑ
  have hEq' : trimOccurrenceMass A F w O v = p * trimOccurrenceMass B F w O (pull v) := hEq v
  rw [hEq']
  have he := unaryRequestList_occurrenceMass old new marked slot α F w O (pull v)
  change trimOccurrenceMass B F w O (pull v) = 0 ∨ ∃ i : (marked slot).Ix,
    trimOccurrenceMass B F w O (pull v) = ‖α‖ₑ * trimOccurrenceMass (marked slot) F w O i at he
  rcases he with h | ⟨i, hi⟩
  · exact Or.inl (by rw [h, mul_zero])
  rw [hi]
  by_cases hMask : d.datum.mask 0 slot.legs
  · refine Or.inr ⟨i, hMask, ?_⟩
    simp only [α, hMask, ite_true]
    let u := ‖ζ⁻¹ ^ (slot.degree / 2)‖ₑ
    have h := addr.weighted_wickFactor_positiveUnary_column_le d H Γ S hκ hb hζ l x hm hc
    change O * (p * u) ≤ item5PositiveUnaryColumnWeight d e.length ζ b cΓ * I at h
    by_cases hF : i ∈ (marked slot).select F
    · rw [occurrenceMass_selected _ F w O i hF, occurrenceMass_selected _ F w I i hF]
      let M := ‖(marked slot).coefficient i‖ₑ * w ((marked slot).ordinaryEndpoints i)
        ((marked slot).wickLinks i) ((marked slot).endpointLinks i)
      change p * (u * (O * M)) ≤ item5PositiveUnaryColumnWeight d e.length ζ b cΓ * (I * M)
      calc
        _ = (O * (p * u)) * M := by ac_rfl
        _ ≤ (item5PositiveUnaryColumnWeight d e.length ζ b cΓ * I) * M := mul_le_mul_left h _
        _ = _ := mul_assoc _ _ _
    · rw [occurrenceMass_excluded _ F w O i hF, occurrenceMass_excluded _ F w I i hF]
      simp only [mul_zero, le_refl]
  · exact Or.inl (by simp [α, hMask])

end Item5CenteredAddress
end TiltedIsing.Impl.RG.Packet3
