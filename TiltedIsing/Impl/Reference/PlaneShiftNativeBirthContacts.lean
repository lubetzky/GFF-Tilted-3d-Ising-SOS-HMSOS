-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneShiftOrdinaryExtensions
public import TiltedIsing.Impl.Reference.PlaneTrackContactEmbedding

/-! # The two actual birth contacts on the common word grading -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Embedding the ordinary inputs leaves the actual marked birth contact
unchanged at its physical terminal shell. -/
theorem nativePositionPlaneBirthTrackOn_contact_eq_of_extensions
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t n : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (wide : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (V : ∀ j, NativePositionWords (wide j).2)
    (ext : ∀ j, NativePositionWordExtension
      (nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed j) (V j))
    (l : NativePositionLocalLabel 1) :
    let χ := decide (w = 1)
    let Y := nativePositionPlaneBirthTrackOn wide D χ t V (nativeStepRatio D g)
      (nativeSourceUnitAtomAmplitude D g t) n
    nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabelsOn wide χ t n).2
      D g (t+n) Y l =
    nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ t n).2
      D g (t+n) (nativePositionPlaneBirthTrack D g w t seed n) l := by
  intro χ Y
  let ord := nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels
  let U := nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 seed
  let a := nativeSourceUnitAtomAmplitude D g t
  let z := nativeStepRatio D g
  let Carrier := Σ L : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords L.2
  let observe (p : Carrier) := nativePositionPlaneMarkedTaylorContact p.1.2 D g (t+n) p.2 l
  have hTrack := nativePositionPlaneBirthTrackOn_eq_prescribed D χ t U z a n
  have hContact := congrArg observe hTrack
  have hNative := nativePositionPlanePrescribedBirthTrack_eq_native D g w t seed n
  have hExt := (NativePositionWordExtension.birthTrack ext D χ t z a n).markedTaylorContact_eq
    D g (t+n) l
  change _ = observe ⟨nativePositionPlaneBirthLabelsOn ord χ t n,
    nativePositionPlaneBirthTrackOn ord D χ t U z a n⟩ at hExt
  rw [hExt, hContact]
  exact congrArg
    (fun W => nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ t n).2
      D g (t+n) W l) hNative

/-- Both actual birth contacts can be read on the common physical word
grading, with the two terminal shell indices retained. -/
theorem nativePositionPlaneShiftBirthContacts_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (t n : ℕ)
    (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (l : NativePositionLocalLabel 1) :
    let base := nativePositionOrdinaryTrackSeedLabels
    let cut := nativePositionTrackLabels base 1
    let atCut := nativePositionPlaneTrack base D g 1 0 seed 1
    let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
      ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
    let L := nativePositionTrackLabels common
    let U := nativePositionPlaneTrack common D g 1 0
      (nativePositionSumWords seed (0 : NativePositionWords cut.2))
    let V₁ := nativePositionPlaneTrack common D g 1 1
      (nativePositionSumWords (0 : NativePositionWords base.2) atCut)
    let V (j : ℕ) : NativePositionWords (L (j-1)).2 :=
      match j with | 0 => U 0 | k+1 => V₁ k
    let χ := decide (w = 1)
    let z := nativeStepRatio D g
    let a := nativeSourceUnitAtomAmplitude D g
    let Y := nativePositionPlaneBirthTrackOn L D χ t U z (a t) n
    let Z := nativePositionPlaneBirthTrackOn (fun j => L (j-1)) D χ (t+1) V z (a (t+1)) n
    nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabelsOn L χ t n).2
        D g (t+n) Y l =
      nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ t n).2
        D g (t+n) (nativePositionPlaneBirthTrack D g w t seed n) l ∧
    nativePositionPlaneMarkedTaylorContact
        (nativePositionPlaneBirthLabelsOn (fun j => L (j-1)) χ (t+1) n).2
        D g (t+1+n) Z l =
      nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ (t+1) n).2
        D g (t+1+n) (nativePositionPlaneBirthTrack D g w (t+1) seed n) l := by
  intro base cut atCut common L U V₁ V χ z a Y Z
  have hU j : NativePositionWordExtension (nativePositionPlaneTrack base D g 1 0 seed j) (U j) :=
    (nativePositionPlaneShiftOrdinaryExtensions base D g 1 seed j).1
  have hV j : NativePositionWordExtension (nativePositionPlaneTrack base D g 1 0 seed j) (V j) := by
    cases j with
    | zero => exact hU 0
    | succ k =>
      have hCut := nativePositionPlaneTrack_restart_one base D g 1 seed k
      have hExt := (nativePositionPlaneShiftOrdinaryExtensions base D g 1 seed k).2
      let Carrier := Σ L : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords L.2
      let P (p : Carrier) := NativePositionWordExtension p.2 (V₁ k)
      let native (j : ℕ) : Carrier :=
        ⟨nativePositionTrackLabels base j, nativePositionPlaneTrack base D g 1 0 seed j⟩
      have hCalendar : native (1+k) = native (k+1) := congrArg native (Nat.add_comm 1 k)
      exact cast (congrArg P (hCut.trans hCalendar)) hExt
  exact ⟨nativePositionPlaneBirthTrackOn_contact_eq_of_extensions D g w t n seed L U hU l,
    nativePositionPlaneBirthTrackOn_contact_eq_of_extensions D g w (t+1) n seed
      (fun j => L (j-1)) V hV l⟩

end TiltedIsing.Impl.Reference.Packet7R1
