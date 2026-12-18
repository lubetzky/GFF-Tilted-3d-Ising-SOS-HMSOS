-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryTrimOccurrenceRecenter

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass

/-! # Ordinary Wick occurrences under the canonical exterior transport -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

/-- Moving an ordinary exterior occurrence keeps its permutation and
queries the same complete, already centered Wick row. -/
theorem ordinaryExterior_occurrenceMass_translate
    (D : KernelChart) (A : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal)
    {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    let p : Item5RemainderSlot := ⟨[], n, l, x⟩
    let C (q : Item5RemainderSlot) (π : Equiv.Perm (Fin q.degree)) :=
      let s := q.exteriorProbe D π
      (A s.slot).scale s.weight
    let G (_ : Item5Cutoff) := (Finset.univ : Finset (Equiv.Perm (Fin n)))
    let move := Equiv.sigmaCongrRight (α := Equiv.Perm (Fin n)) fun π =>
      Equiv.cast (congrArg (fun q => (A q).Ix) (p.exteriorProbe_slot_translate_empty D rfl t π).symm)
    ∀ i : (.bind G (C p) : Item5AddressFamily).Ix,
      trimOccurrenceMass (.bind G (C (p.translateSources t))) F w W (move i) =
        trimOccurrenceMass (.bind G (C p)) F w W i := by
  intro p C G move i
  rcases i with ⟨π, i⟩
  let Q := p.exteriorProbe D π
  let R := (p.translateSources t).exteriorProbe D π
  have he : R.slot = Q.slot := p.exteriorProbe_slot_translate_empty D rfl t π
  have hm : ‖R.weight‖ₑ = ‖Q.weight‖ₑ := (Item5RemainderSlot.exteriorProbe_ordinary_recenter D l x t π).2
  change (A Q.slot).Ix at i
  let a := Equiv.cast (congrArg (fun s => (A s).Ix) he.symm) i
  let C₀ : Equiv.Perm (Fin n) → Item5AddressFamily := C p
  let C₁ : Equiv.Perm (Fin n) → Item5AddressFamily := C (p.translateSources t)
  change trimOccurrenceMass (.bind G C₁) F w W ⟨π, a⟩ =
    trimOccurrenceMass (.bind G C₀) F w W ⟨π, i⟩
  have hl := Item5CenteredAddress.bindUniv_occurrenceMass C₁ F w W ⟨π, a⟩
  have hr := Item5CenteredAddress.bindUniv_occurrenceMass C₀ F w W ⟨π, i⟩
  refine hl.trans (Eq.trans ?_ hr.symm)
  change trimOccurrenceMass ((A R.slot).scale R.weight) F w W a =
    trimOccurrenceMass ((A Q.slot).scale Q.weight) F w W i
  have hread : trimOccurrenceMass (A R.slot) F w W a = trimOccurrenceMass (A Q.slot) F w W i :=
    (Item5CenteredAddress.occurrenceMass_cast (congrArg A he.symm) F w W i).symm
  exact (Item5CenteredAddress.scale_occurrenceMass (A R.slot) R.weight F w W a).trans
    ((congrArg₂ (· * ·) hm hread).trans (Item5CenteredAddress.scale_occurrenceMass
      (A Q.slot) Q.weight F w W i).symm)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
