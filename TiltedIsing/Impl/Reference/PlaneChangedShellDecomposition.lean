-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.Reference.PositionPlaneShellRatio
import Mathlib.Tactic

/-! # A single chronological replacement on the common shell labels -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- At the changed shell the incoming ordinary family is the same in
both chronological histories. The comparison uses the two actual
entries at that shell and the common incoming family. -/
theorem nativePositionPlanePrescribedTrack_chronological_succ
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (j₀ h : ℕ) (seed : NativePositionWords base.2)
    (old new : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)) :
    let E cut k := if k < cut then new k else old k
    let Y cut := nativePositionPlanePrescribedTrack base D j₀ seed (E cut)
    let U := Y h h
    let A := (nativePositionTrackLabels base h).2
    let rows (e : ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ)) :=
      nativePositionShellCoefficients A nativePositionLocalWordLabels
        (nativePositionShellGeometryPAtRatio D (j₀+h) e.1) nativePositionTrimGeometryP
        (1+e.1) e.2.1 U (nativePositionContactAtoms nativePositionLocalWordLabels e.2.2)
    Y (h+1) (h+1) = rows (new h) ∧ Y h (h+1) = rows (old h) := by
  intro E Y U A rows
  have hPrefix : Y (h+1) h = U := by
    apply nativePositionPlanePrescribedTrack_congr_prefix
    intro k hk
    change E (h+1) k = E h k
    simp only [E, if_pos hk, if_pos (hk.trans (Nat.lt_succ_self h))]
  constructor
  · change nativePositionPlanePrescribedTrack base D j₀ seed (E (h+1)) (h+1) = _
    rw [nativePositionPlanePrescribedTrack]
    change nativePositionShellCoefficients A nativePositionLocalWordLabels _ _ _ _ (Y (h+1) h) _ = _
    rw [hPrefix]
    simp only [E, if_pos (Nat.lt_succ_self h)]
    rfl
  · change nativePositionPlanePrescribedTrack base D j₀ seed (E h) (h+1) = _
    simp only [nativePositionPlanePrescribedTrack, E, lt_irrefl, if_false]
    rfl

/-- Split a changed shell with fixed incoming words into the covariance,
incoming field, outgoing field and contact changes. Each difference is
taken on signed rows before applying the weighted family mass. -/
theorem nativePositionPlaneShell_changedEntry_mass_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (G H : NativePositionShellGeometry)
    (T : NativePositionTrimGeometry) (x y ζ ξ : ℂ)
    (U : NativePositionWords labels) (a b : NativePositionWords contacts)
    (κ ρ R : ℝ) (m : Fin 2) :
    let L := nativePositionShellWordLabels labels contacts
    let row K d f c := nativePositionShellCoefficients labels contacts K T d f U c m
    let mass := nativeJetPlaneFamilyMass (L.degree m) κ ρ R R (L.directions m)
    mass (row G x ζ a - row H y ξ b) ≤
      mass (row G x ζ a - row H x ζ a) +
      mass (row H x ζ a - row H y ζ a) +
      mass (row H y ζ a - row H y ξ a) +
      nativeJetPlaneFamilyMass (contacts.degree m) κ ρ R R (contacts.directions m) (a m - b m) := by
  intro L row mass
  have hTriangle (V W Z : _) : mass (V - Z) ≤ mass (V - W) + mass (W - Z) :=
    nativeJetPlaneFamilyMass_sub_le (L.degree m) κ ρ R R (L.directions m) V W Z
  have hContact : mass (row H y ξ a - row H y ξ b) =
      nativeJetPlaneFamilyMass (contacts.degree m) κ ρ R R (contacts.directions m) (a m - b m) := by
    unfold mass nativeJetPlaneFamilyMass
    rw [nativePositionShellLabel_tsum]
    have hCarry (i : I m) (p : (nativePositionCarryTrim labels i).Branch) :
        row H y ξ a (.carry i p) = row H y ξ b (.carry i p) := rfl
    have hWick (n : ℕ) (p : NativePositionShellTuple I m n) (q : NativePositionWickBranch labels m p) :
        row H y ξ a (.wick n p q.1.val q.1.property q.2) =
          row H y ξ b (.wick n p q.1.val q.1.property q.2) := rfl
    simp only [Pi.sub_apply, hCarry, hWick, sub_self, VectorMeasure.variation_zero,
      MeasureTheory.lintegral_zero_measure, mul_zero, tsum_zero, zero_add]
    rfl
  calc
    _ ≤ mass (row G x ζ a - row H x ζ a) + mass (row H x ζ a - row H y ξ b) :=
      hTriangle _ _ _
    _ ≤ mass (row G x ζ a - row H x ζ a) +
           (mass (row H x ζ a - row H y ζ a) + mass (row H y ζ a - row H y ξ b)) :=
      add_le_add le_rfl (hTriangle _ _ _)
    _ ≤ _ := by
      rw [← add_assoc, add_assoc _ (mass (row H y ζ a - row H y ξ a)),
        ← hContact]
      exact add_le_add le_rfl (hTriangle _ _ _)

end TiltedIsing.Impl.Reference.Packet7R1
