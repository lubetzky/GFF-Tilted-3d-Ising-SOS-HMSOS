-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLatticeDictionary
public import TiltedIsing.Impl.Reference.PlaneOrientation
public import TiltedIsing.Impl.Reference.C3AntiperiodizationCalibration
import Mathlib.Tactic

/-! # Plane colours of jet labels, and the slot momenta of the lattice routed integral

Step (b4-slot) of the plane readout.  The plane colour of a jet label is its chirality together
with the *opposite* Boolean colour (`packet7C3SeedJetLabel_oriented`).  We prove that the plane
momentum of an occurrence of the exchanged family is the plane momentum of the signed lattice
momentum of its slot, where the sign is the sign of its jet label. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The plane colour of a jet label: its oriented chirality and the opposite Boolean colour. -/
@[expose] noncomputable def planeColourOfLabel (D : AdaptedInfraredCutoffData) (a : Fin 4) :
    Bool × Bool :=
  (decide (packet7C3NativeModeChirality D a = 1), !packet7C3NativeModeColour a)

theorem planeColourOfLabel_black (D : AdaptedInfraredCutoffData) (ω : Fin 2) :
    planeColourOfLabel D (jetBlackLabel ω) =
      (decide (packet7C3Chirality (referenceLatticeOrientedFlavor D ω) = 1), false) := by
  have h1 : infraredLabelFlavor (jetBlackLabel ω) = ω := by
    apply Fin.ext; simp [infraredLabelFlavor, jetBlackLabel]
  simp only [planeColourOfLabel, packet7C3NativeModeChirality, packet7C3NativeModeColour,
    packet7C3Chirality, h1]
  simp [jetBlackLabel]

theorem planeColourOfLabel_white (D : AdaptedInfraredCutoffData) (ω : Fin 2) :
    planeColourOfLabel D (jetWhiteLabel ω) =
      (decide (packet7C3Chirality (referenceLatticeOrientedFlavor D ω) = 1), true) := by
  have h1 : infraredLabelFlavor (jetWhiteLabel ω) = ω := by
    apply Fin.ext; simp [infraredLabelFlavor, jetWhiteLabel]; omega
  have h2 : ¬ ((jetWhiteLabel ω).val % 2 = 0) := by simp [jetWhiteLabel]
  simp only [planeColourOfLabel, packet7C3NativeModeChirality, packet7C3NativeModeColour,
    packet7C3Chirality, h1]
  simp [h2]

theorem planeColourOfLabel_injective (D : AdaptedInfraredCutoffData) :
    Function.Injective (planeColourOfLabel D) := by
  intro a b h
  have hc : packet7C3NativeModeChirality D a = packet7C3NativeModeChirality D b := by
    have := congrArg Prod.fst h
    simp only [planeColourOfLabel, decide_eq_decide] at this
    rcases Int.units_eq_one_or (packet7C3NativeModeChirality D a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (packet7C3NativeModeChirality D b) with h2 | h2 <;>
        simp_all
  have hp : packet7C3NativeModeColour a = packet7C3NativeModeColour b := by
    have := congrArg Prod.snd h
    simpa [planeColourOfLabel] using this
  rw [← packet7C3SeedJetLabel_nativeMode D a, ← packet7C3SeedJetLabel_nativeMode D b, hc, hp]

theorem jetLabelSign_eq_planeColour (D : AdaptedInfraredCutoffData) (a : Fin 4) :
    jetLabelSign a = if (planeColourOfLabel D a).2 then -1 else 1 := by
  unfold jetLabelSign planeColourOfLabel packet7C3NativeModeColour
  by_cases h : a.val % 2 = 0 <;> simp [h]

@[simp] theorem jetLabelSign_black (ω : Fin 2) : jetLabelSign (jetBlackLabel ω) = 1 := by
  simp [jetLabelSign, jetBlackLabel]

@[simp] theorem jetLabelSign_white (ω : Fin 2) : jetLabelSign (jetWhiteLabel ω) = -1 := by
  simp [jetLabelSign, jetWhiteLabel]

theorem referenceWickCenterMomentum_angular (p : ReferenceSamplingPlane) :
    referenceWickCenterMomentum (referenceWickAngularMomentum p) = p := by
  rw [referenceWickCenterMomentum, referenceWickAngularMomentum, ContinuousLinearEquiv.symm_apply_apply,
    smul_smul]
  have h : (-(2 * Real.pi)⁻¹ * (2 * Real.pi) : ℝ) = -1 := by
    field_simp
  rw [h]
  simp

theorem referenceWickCenterMomentum_smul (c : ℝ) (x : ℝ × ℝ) :
    referenceWickCenterMomentum (c • x) = c • referenceWickCenterMomentum x := by
  unfold referenceWickCenterMomentum
  rw [map_smul, smul_comm]

theorem referenceWickCenterMomentum_neg (x : ℝ × ℝ) :
    referenceWickCenterMomentum (-x) = -referenceWickCenterMomentum x := by
  unfold referenceWickCenterMomentum
  rw [map_neg, smul_neg]

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The jet labels of the slots of the lattice routed integral: the black block carries the black
labels of the flavours of the lines, the white block the white labels, and the retained block the
labels `α`. -/
@[expose] def routedSlotLabels (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin t → Fin 4) :
    Fin (q + q + t) → Fin 4 :=
  Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e))) (fun e => jetWhiteLabel (w e))) α

/-- The lattice momenta of the slots of the lattice routed integral: the momentum of the line `e`
at both of its ends, and the retained momenta `u`. -/
@[expose] def routedSlotMomenta (σ : Equiv.Perm (Fin q)) (l : Fin q → ℝ × ℝ) (u : Fin t → ℝ × ℝ) :
    Fin (q + q + t) → ℝ × ℝ :=
  Fin.append (Fin.append (l ∘ σ.symm) l) u

/-- The plane momentum of every occurrence of an incoming block is the plane momentum of the signed
lattice momentum of its slot, the sign being that of the jet label of the slot. -/
theorem planeLegMomentum_inl_eq
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (keepSource : Fin m → Σ i, Fin (src i))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ)
    (mm : Fin q → ReferenceSamplingPlane) (l : Fin q → ℝ × ℝ)
    (hmm : ∀ e, mm e = referenceWickCenterMomentum (l e))
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (hκ : ∀ a, κ (.inl a) = referenceWickCenterMomentum (jetLabelSign (α a) • u a))
    (v : Fin (r + 1)) (x : Fin (f v)) :
    planeLegMomentum pick keepSource σ mm κ v (.inl x) =
      referenceWickCenterMomentum
        (jetLabelSign (routedSlotLabels σ w α (slotEnum q t (pick.symm ⟨v, x⟩))) •
          routedSlotMomenta σ l u (slotEnum q t (pick.symm ⟨v, x⟩))) := by
  have key : ∀ y : Fin q ⊕ (Fin q ⊕ Fin t),
      Sum.elim (fun i => mm (σ.symm i)) (Sum.elim (fun e => -mm e) (fun a => κ (.inl a))) y =
        referenceWickCenterMomentum
          (jetLabelSign (routedSlotLabels σ w α (slotEnum q t y)) •
            routedSlotMomenta σ l u (slotEnum q t y)) := by
    intro y
    rcases y with i | e | a
    · simp [routedSlotLabels, routedSlotMomenta, hmm]
    · simp only [Sum.elim_inr, Sum.elim_inl, slotEnum_inr_inl, routedSlotLabels, routedSlotMomenta,
        Fin.append_left, Fin.append_right, jetLabelSign_white, hmm]
      rw [← referenceWickCenterMomentum_neg, neg_one_smul]
    · simp [routedSlotLabels, routedSlotMomenta, hκ]
  exact key _

end

end TiltedIsing.Impl.Reference.Packet7R1
