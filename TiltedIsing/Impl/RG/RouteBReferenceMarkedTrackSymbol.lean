-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeRestoredTrack
public import TiltedIsing.Impl.RG.RouteBReferenceMarkedReceivingRestore
import TiltedIsing.Impl.RG.RouteBReferenceNativeContactSuccessor
import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts
import TiltedIsing.Impl.Reference.PlaneTrimLabel

/-! # Tested symbols on the marked track's signed occurrence labels -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory TiltedIsing.Impl.RG

private theorem markedLabelTerm_sumWords_eq
    {I J : Fin 2 → Type*} {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (D : AdaptedInfraredCutoffData) (U : NativePositionWords A) (V : NativePositionWords B)
    (n : ℕ) (β : Fin n → Fin 4) (p : Fin n → ℝ × ℝ) (c : ℂ) :
    let L := nativePositionSumWordLabels A B
    (fun l => c * planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
      (markedPush (L.degree 1) (nativePositionSumWords U V 1)) n l β p) =
      Sum.elim
        (fun l => c * planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
          (markedPush (A.degree 1) (U 1)) n l β p)
        (fun l => c * planeLabelTerm D (B.degree 1) (B.colors 1) (B.directions 1)
          (markedPush (B.degree 1) (V 1)) n l β p) := by
  intro L
  funext l
  rcases l with l | l <;>
    simp only [L, planeLabelTerm, markedPush, nativePositionSumWordLabels,
      nativePositionSumWords, Sum.elim_inl, Sum.elim_inr] <;> rfl

/-- The tested marked symbol on a disjoint union is the sum of the
symbols of both signed families. -/
theorem routeB_planeMarkedLabelTerm_hasSum_sumWords
    {I J : Fin 2 → Type*} {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    (D : AdaptedInfraredCutoffData) (U : NativePositionWords A) (V : NativePositionWords B)
    (n : ℕ) (β : Fin n → Fin 4) (p : Fin n → ℝ × ℝ) (c x y : ℂ) :
    let F (l : I 1) := c *
      planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
        (markedPush (A.degree 1) (U 1)) n l β p
    let G (l : J 1) := c *
      planeLabelTerm D (B.degree 1) (B.colors 1) (B.directions 1)
        (markedPush (B.degree 1) (V 1)) n l β p
    let L := nativePositionSumWordLabels A B
    HasSum F x → HasSum G y →
    HasSum (fun l => c *
      planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
        (markedPush (L.degree 1) (nativePositionSumWords U V 1)) n l β p) (x+y) := by
  intro F G L hF hG
  rw [markedLabelTerm_sumWords_eq]
  exact HasSum.sum hF hG

/-- The single restored atom of an incoming chirality evaluates to
its prescribed contact sum in the calibrated plane units. -/
theorem routeB_nativeRestoredAtom_hasSum_prescribedContact
    {I : Fin 2 → Type*} (A : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j n : ℕ)
    (β : Fin n → Fin 4) (p : Fin n → ℝ × ℝ) (c : ℂ) :
    let χ := decide (w = 1)
    let a := packet7C3ComplexDensity D g j w * nativeSourceUnitAtomAmplitude D g j
    let pc (m : Fin 2) (l : NativePositionLocalLabel m) :=
      (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * nativePositionPrescribedContacts D g w j m l
    let L := nativeSeedLabels A χ
    let U := nativeSeedWords A χ 0 a
    let K := nativePositionLocalWordLabels
    let V := nativePositionContactAtoms K pc
    HasSum (fun l => c * planeLabelTerm D (L.degree 1) (L.colors 1) (L.directions 1)
      (markedPush (L.degree 1) (U 1)) n l β p)
      (∑ l : NativePositionLocalLabel 1, c *
        planeLabelTerm D (K.degree 1) (K.colors 1) (K.directions 1)
          (markedPush (K.degree 1) (V 1)) n l β p) := by
  classical
  intro χ a pc L U K V
  let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors χ
  have hb : pc 1 b = a := by
    change (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
      nativePositionPrescribedMarkedContacts D g w j b = a
    unfold nativePositionPrescribedMarkedContacts
    dsimp only [a]
    rw [if_pos rfl, routeB_nativeSourceUnitAtomAmplitude_eq, packet7C3ComplexDensity]
    ring
  have hOther (l : NativePositionLocalLabel 1) (hl : l ≠ b) : pc 1 l = 0 := by
    change (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
      nativePositionPrescribedMarkedContacts D g w j l = 0
    have hl' : l ≠ nativePositionLocalPairColors (decide (w = 1)) := hl
    simp only [nativePositionPrescribedMarkedContacts, if_neg hl', mul_zero]
  let f (l : NativePositionLocalLabel 1) := c *
    planeLabelTerm D (K.degree 1) (K.colors 1) (K.directions 1)
      (markedPush (K.degree 1) (V 1)) n l β p
  have hSingle : (∑ l, f l) = f b := by
    classical
    refine Finset.sum_eq_single b (fun l _ hl => ?_) (fun h => (h (Finset.mem_univ b)).elim)
    unfold f
    rw [planeLabelTerm_of_zero, mul_zero]
    simp only [V, nativePositionContactAtoms, hOther l hl, VectorMeasure.dirac_zero,
      markedPush, VectorMeasure.map_zero]
  rw [hSingle]
  let F (l : PUnit) := c * planeLabelTerm D (L.degree 1) (L.colors 1)
    (L.directions 1) (markedPush (L.degree 1) (U 1)) n l β p
  change HasSum F (f b)
  have hEq : F PUnit.unit = f b := by
    unfold F f planeLabelTerm markedPush
    change c * (if h : 2 = n then _ else 0) = c * (if h : 2 = n then _ else 0)
    split_ifs
    · simp only [L, U, K, V, b, nativeSeedWords_one, nativePositionContactAtoms, hb]
      rfl
    · rfl
  simpa only [Finset.univ_unique, Finset.sum_singleton, hEq] using hasSum_fintype F

/-- The actual successor marked symbol adds the prescribed calibrated
contact to the centered shell readout. -/
theorem routeB_nativeRestoredPlaneTrack_succ_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (V : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (j n : ℕ) (β : Fin n → Fin 4) (p : Fin n → ℝ × ℝ) (c x : ℂ) :
    let base := nativePositionOrdinaryTrackSeedLabels
    let O := (nativePositionTrackLabels base j).2
    let M := (routeB_nativeRestoredTrackLabels D w j).2
    let L := nativeColumnLabels O M
    let U := nativeColumnWords O M (nativePositionPlaneTrack base D g 1 0 V j 0)
      (routeB_nativeRestoredPlaneTrack D g w V j 1)
    let A := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let Y := nativePositionShellRowsP L nativePositionLocalWordLabels D g j U (fun _ _ => 0)
    let K := nativePositionLocalWordLabels
    let pc (m : Fin 2) (l : NativePositionLocalLabel m) :=
      (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * nativePositionPrescribedContacts D g w (j+1) m l
    let localWords := nativePositionContactAtoms K pc
    let next := (routeB_nativeRestoredTrackLabels D w (j+1)).2
    let Z := routeB_nativeRestoredPlaneTrack D g w V (j+1)
    HasSum (fun l => c * planeLabelTerm D (A.degree 1) (A.colors 1) (A.directions 1)
      (markedPush (A.degree 1) (Y 1)) n l β p) x →
    HasSum (fun l => c * planeLabelTerm D (next.degree 1) (next.colors 1) (next.directions 1)
      (markedPush (next.degree 1) (Z 1)) n l β p)
      (x + ∑ l : NativePositionLocalLabel 1, c *
        planeLabelTerm D (K.degree 1) (K.colors 1) (K.directions 1)
          (markedPush (K.degree 1) (localWords 1)) n l β p) := by
  intro base O M L U A Y K pc localWords next Z hY
  let a := packet7C3ComplexDensity D g (j+1) w * nativeSourceUnitAtomAmplitude D g (j+1)
  let atom := nativeSeedWords A (decide (w = 1)) 0 a
  exact routeB_planeMarkedLabelTerm_hasSum_sumWords D Y atom n β p c x _ hY
    (routeB_nativeRestoredAtom_hasSum_prescribedContact A D g w (j+1) n β p c)

end TiltedIsing.Impl.Reference.Packet7R1
