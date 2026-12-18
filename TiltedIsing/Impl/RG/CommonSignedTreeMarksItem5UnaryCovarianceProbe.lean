-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceCutoff

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceTransport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

/-! # The recursive request on the original unary cofactor probe -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5CenteredAddress Item5RemainderSlot

variable {D : KernelChart}

private theorem fieldMarksChildren_translate (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (a : Item5FieldRootAddress p.degree p.word) (u : Pt) :
    let d := a.1
    let H : Hist j := fun k => X.history k.val
    let K : Hist j := fun k => Y.history k.val
    let l := p.legs ∘ Fin.cast d.external_eq
    let x := p.positions ∘ Fin.cast d.external_eq
    fieldMarksChildren X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) (p.translateSources u)
        (Item5FieldRootAddress.translateEquiv p.word u a) =
      ((translateWord u) a.2).addressChildren (D := D) H K (X.source j) (Y.source j)
        d.datum.mask (X.paired j).value (Y.paired j).value l (fun i => x i + u)
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) := by
  obtain ⟨d, a⟩ := a
  rfl

open Classical in
/-- The original cofactor probe uses the transported new-side remainder,
with the complete-label cutoff gate and all recursive tags intact. -/
theorem exists_unaryCofactor_probe_le_of_positive
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (p : Item5RemainderSlot) (hp : p.word ≠ [])
    (k : Item5UnaryCofactorLabel p) :
    let d := k.color
    let a := k.address
    let l := p.legs ∘ Fin.cast k.degree_eq
    let x := p.positions ∘ Fin.cast k.degree_eq
    let R := a.2.childSlot l x 0
    let ζ := if d.datum.mask 0 R.legs then (1 + (Y.history j).2)⁻¹ ^ (R.degree / 2) else 0
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    let H : Hist j := fun u => X.history u.val
    let K : Hist j := fun u => Y.history u.val
    ∃ E : Unit ⊕ (new R).Ix ≃ fieldMarksChildIx X Y j old new marked p a,
      ∀ (u : Pt) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (W : ENNReal) (i : Unit ⊕ (new R).Ix),
        let v := translateFieldMarksFiber X Y j u p (X.translateRemainder u j)
          (Y.translateRemainder u j) (X.translateRemainderChange Y u j) ⟨a, E i⟩
        let factor := ((translateWord u) a.2).wickFactor (D := D) H K (X.source j) (Y.source j)
          d.datum.mask (X.paired j).value (Y.paired j).value l (fun t => x t + u)
        X.sourceWickProbeMass Y F j true (p.translateSources u) v w W ≤
          i.elim (fun _ => 0) (fun i => ‖factor‖ₑ *
            (‖ζ‖ₑ * trimOccurrenceMass (new (R.translateSources u)) F w W
              (Y.translateRemainder u j R i))) := by
  intro d a l x R ζ old new marked H K
  have hregular : a.2.2.2.2.1 0 (Finset.mem_univ 0) = .regular := rfl
  have hmark : a.2.2.2.2.2 = .inr (.inr k.cofactor) := rfl
  obtain ⟨E, hE⟩ := a.2.unaryCovariance_occurrence_reindex (D := D) hp d H K (X.source j)
    (Y.source j) (X.paired j).value (Y.paired j).value l x hregular (.inr k.cofactor)
    hmark old new marked
  refine ⟨E, ?_⟩
  intro u F w W i v factor
  have hgate := X.sourceWickProbeMass_translate_le_childMass Y F j true u p a (E i) w W
  have hchild := hE u (X.translateRemainder u j) (Y.translateRemainder u j)
    (X.translateRemainderChange Y u j) F w W i
  let v₁ := a.2.translateChildAddresses (D := D) (j := j) u
    (fun k => X.history k.val) (fun k => Y.history k.val)
    (X.source j) (Y.source j) a.1.datum.mask (X.paired j).value (Y.paired j).value
    (fun k => p.legs (Fin.cast a.1.external_eq k))
    (fun k => p.positions (Fin.cast a.1.external_eq k))
    (X.translateRemainder u j) (Y.translateRemainder u j) (X.translateRemainderChange Y u j) (E i)
  let v₂ := a.2.translateChildAddresses (D := D) (j := j) u H K (X.source j) (Y.source j)
    d.datum.mask (X.paired j).value (Y.paired j).value l x (X.translateRemainder u j)
    (Y.translateRemainder u j) (X.translateRemainderChange Y u j) (E i)
  have hindex : HEq v₁ v₂ := HEq.rfl
  have hfamily := fieldMarksChildren_translate X Y j p a u
  have hmass := trimOccurrenceMass_eq_of_heq hfamily F w W hindex
  have hfinish := hmass.trans hchild
  have hgate' : X.sourceWickProbeMass Y F j true (p.translateSources u) v w W ≤
      trimOccurrenceMass (fieldMarksChildren X Y j old new marked (p.translateSources u)
        (Item5FieldRootAddress.translateEquiv p.word u a)) F w W v₁ := hgate
  exact hgate'.trans_eq hfinish

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
