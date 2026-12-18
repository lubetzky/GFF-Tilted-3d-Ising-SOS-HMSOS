-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceProbe
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProbeSlot

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickChildMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

/-! # The new-side predecessor of an original unary cofactor occurrence -/

public section

open scoped ENNReal
open Classical

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5UnaryCofactorLabel

open Item5CenteredAddress

/-- The cofactor selector leaves the original child-slot geometry intact.
The forward column recovers the same ordered word, legs and positions. -/
theorem unaryInput_atAnchor_zero_eq_childSlot {m : ℕ}
    (r : Item5RelativeSourceSlot m) (π : Equiv.Perm (Fin (r.1 + 2)))
    {p : Item5RemainderSlot}
    (hp : p = ⟨(r.atAnchor 0).word, r.1 + 2, r.2.2 ∘ π, r.2.1.1 ∘ π⟩)
    (k : Item5UnaryCofactorLabel p) :
    (r.unaryInput k.color (k.degree_eq.trans (congrArg Item5RemainderSlot.degree hp)) π
      k.centers).atAnchor 0 =
    k.address.2.childSlot (p.legs ∘ Fin.cast k.degree_eq)
      (p.positions ∘ Fin.cast k.degree_eq) 0 := by
  subst p
  exact r.unaryInput_atAnchor_zero k.color k.degree_eq π k.channel k.centers

end Item5UnaryCofactorLabel

namespace Item5PrimitivePrefix

open Item5CenteredAddress Item5RemainderSlot

variable {D : KernelChart}

private theorem transportedMass_cast {m : ℕ} {A : Item5RemainderSlot → Item5AddressFamily}
    (r : Item5RelativeSourceSlot m) {R : Item5RemainderSlot} (h : r.atAnchor 0 = R) (u : Pt)
    (T : Item5SlotTransport A u) (i : (A (r.atAnchor 0)).Ix) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let I (p : Item5RemainderSlot) := (A p).Ix
    trimOccurrenceMass (A (R.translateSources u)) F w W (T R (Equiv.cast (congrArg I h) i)) =
      trimOccurrenceMass (A (r.atAnchor u)) F w W
        ((Equiv.cast (congrArg I (r.atAnchor_eq_translate_zero u).symm)) (T (r.atAnchor 0) i)) := by
  intro I
  subst R
  apply trimOccurrenceMass_eq_of_heq (congrArg A (r.atAnchor_eq_translate_zero u).symm) F w W
  exact (cast_heq (congrArg I (r.atAnchor_eq_translate_zero u).symm) (T (r.atAnchor 0) i)).symm

/-- Reindex the original cofactor cutoff column by the relative
new-side predecessor. A zero local request contributes zero at every
anchor. The recursive address is evaluated by the actual slot transport. -/
theorem exists_unaryCofactor_relative_le
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (r : Item5RelativeSourceSlot m) (π : Equiv.Perm (Fin (r.1 + 2)))
    (k : Item5UnaryCofactorLabel ((r.atAnchor 0).exteriorProbe D π).slot) :
    let p := ((r.atAnchor 0).exteriorProbe D π).slot
    let d := k.color
    let a := k.address
    let hp := r.exteriorProbe_atAnchor_zero_slot D π
    let hd := k.degree_eq.trans (congrArg Item5RemainderSlot.degree hp)
    let q := r.unaryInput d hd π k.centers
    let l := p.legs ∘ Fin.cast k.degree_eq
    let x := p.positions ∘ Fin.cast k.degree_eq
    let R := a.2.childSlot l x 0
    let ζ := if d.datum.mask 0 R.legs then (1 + (Y.history j).2)⁻¹ ^ (R.degree / 2) else 0
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    let H : Hist j := fun u => X.history u.val
    let K : Hist j := fun u => Y.history u.val
    let A := X.sourceWickAddresses Y j true
    let T := D.item5PositiveAddressTransport
    ∃ E : Unit ⊕ (new (q.atAnchor 0)).Ix ≃ fieldMarksChildIx X Y j old new marked p a,
      ∀ (u : Pt) (F : Item5Cutoff)
        (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
        (κ b s t : ℝ) (i : Unit ⊕ (new (q.atAnchor 0)).Ix),
        let factor := ((translateWord u) a.2).wickFactor (D := D) H K (X.source j) (Y.source j)
          d.datum.mask (X.paired j).value (Y.paired j).value l (fun v => x v + u)
        item5RelativeOccurrenceRow A (T.wick X Y j true m)
          F w κ b s t u ⟨r, ⟨π, ⟨a, E i⟩⟩⟩ ≤
          (d.datum.external.factorial : ENNReal)⁻¹ *
          i.elim (fun _ => 0) (fun i => ‖factor‖ₑ *
            (‖ζ‖ₑ * trimOccurrenceMass (new (q.atAnchor u)) F w (r.weight κ b s t u)
              (T.remainder Y j m u q i))) := by
  intro p d a hp hd q l x R ζ old new marked H K A T
  have hpword : p.word ≠ [] := by
    have he := congrArg Item5RemainderSlot.word hp
    change p.word = (r.atAnchor 0).word at he
    rw [he, r.atAnchor_zero]
    exact List.cons_ne_nil _ _
  have he : q.atAnchor 0 = R := k.unaryInput_atAnchor_zero_eq_childSlot r π hp
  obtain ⟨E₀, hE₀⟩ := X.exists_unaryCofactor_probe_le_of_positive Y j p hpword k
  let e := Equiv.cast (congrArg (fun r => (new r).Ix) he)
  let E := (Equiv.sumCongr (Equiv.refl Unit) e).trans E₀
  refine ⟨E, ?_⟩
  intro u F w κ b s t i factor
  let W := r.weight κ b s t u
  let row := item5RelativeOccurrenceRow A (T.wick X Y j true m) F w κ b s t u
  let v : fieldMarksIx X Y j old new marked p := ⟨a, E i⟩
  have hrow := X.relativeWickOccurrenceRow_eq_anchorZeroProbe Y j m true r u F w κ b s t π v
  have hbound := hE₀ u F w W ((Equiv.sumCongr (Equiv.refl Unit) e) i)
  have hfac : (((r.atAnchor 0).translateSources u).degree.factorial : ENNReal)⁻¹ =
      (d.datum.external.factorial : ENNReal)⁻¹ :=
    congrArg (fun n : ℕ => (n.factorial : ENNReal)⁻¹) hd.symm
  have combine {l f p q r : ENNReal} (h : l = f * p) (hle : p ≤ q) (hf : f = r) :
      l ≤ r * q := by
    rw [h, hf]
    exact mul_le_mul_right hle _
  refine (by with_reducible exact combine hrow hbound hfac : row ⟨r, ⟨π, v⟩⟩ ≤ _).trans ?_
  apply mul_le_mul_right
  cases i with
  | inl => exact le_rfl
  | inr i =>
    have hm := transportedMass_cast q he u (Y.translateRemainder u j) i F w W
    exact (congrArg (fun a => ‖factor‖ₑ * (‖ζ‖ₑ * a)) hm).le

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
