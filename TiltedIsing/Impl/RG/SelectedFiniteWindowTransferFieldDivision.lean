-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
import TiltedIsing.Impl.RG.SelectedPlaneTaylorLocalizedRows

/-! # Outgoing field division in the transfer-tested coordinates -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Outgoing field division of the row uses its field degree, which can
be read directly from the coordinate after the signed source test. -/
theorem finiteWindowTransferWord_coord_fieldDivision
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (q : Fin m → ℤ × ℤ) (ζ : ℂ)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    (basis _).coord u (finiteWindowTransferWord w β dirs q (ζ⁻¹^(f/2) • U)) =
      ζ⁻¹^(u.card/2) * (basis _).coord u (finiteWindowTransferWord w β dirs q U) := by
  rw [finiteWindowTransferWord_coord_smul]
  by_cases h : u.card = f
  · rw [h]
  · simp only [finiteWindowTransferWord_coord_eq_zero_of_card_ne w β dirs q U u h, mul_zero]

/-- The two-mark Taylor update has one branch, whose transfer-tested
coordinate includes the actual outgoing divisor exactly once. -/
theorem finiteWindowTransferWord_twoMarkTrim_coord
    (w : Window) (g : ℝ) (j : ℕ) {f : ℕ} (hf : Even f) (hp : 0 < f)
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2)) (q : Fin 2 → ℤ × ℤ)
    (geom : NativePositionTrimGeometry)
    (U : VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let trim := nativePositionTrimOfPositiveAtMostTwo dirs hf hp (le_refl 2)
    let ζ := 1 + zAt w g (j+1)
    (∑ b : trim.Branch, (basis _).coord u
      (finiteWindowTransferWord w β (trim.directions b) q (ζ⁻¹^(f/2) • trim.measure geom U b))) =
        ζ⁻¹^(u.card/2) * (basis _).coord u (finiteWindowTransferWord w β dirs q U) := by
  intro trim ζ
  obtain ⟨h, hh⟩ := PlaneContract.selectedPlaneTwoMarkTrim_isKeep dirs hf hp
  change trim = .keep h at hh
  rw [hh]
  change (∑ _ : Unit, (basis _).coord u (finiteWindowTransferWord w β dirs q (ζ⁻¹^(f/2) • U))) = _
  rw [Fintype.sum_unique, finiteWindowTransferWord_coord_fieldDivision]

/-- The first-source sector restores the contact at the marked pin
when the Taylor case removes one. The signed sum uses the outgoing
field units and the same transfer throughout. -/
theorem finiteWindowTransferWord_oneMarkTrim_restore_coord
    (w : Window) (g : ℝ) (j : ℕ) {f : ℕ}
    (β : Fin f → Bool × Bool) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs)
    (q : Fin 1 → ℤ × ℤ) (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ)
    [Fact (0 < r*(packet7InitialRadius w.D / 2*w.L))]
    [Fact (0 < (r/2)*(packet7InitialRadius w.D / 2*w.L))]
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let geom := nativePositionTrimGeometryT T r hr
    let ζ := 1 + zAt w g (j+1)
    let localAmp := match trim with
      | .marked .. => nativePositionTrimFirstContact geom (.inr 0) U
      | _ => 0
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤ →
    (∀ b, IsFiniteMeasure (trim.measure geom U b).variation) →
    (∑ b : trim.Branch, (basis _).coord u
      (finiteWindowTransferWord w β (trim.directions b) q (ζ⁻¹^(f/2) • trim.measure geom U b))) +
      (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q
        (VectorMeasure.dirac 0 (ζ⁻¹^(f/2)*localAmp))) =
      ζ⁻¹^(u.card/2) * (basis _).coord u (finiteWindowTransferWord w β dirs q U) := by
  intro c T geom ζ localAmp hNeutral hU hRows
  cases trim with
  | keep hd =>
      have hzero : (basis _).coord u (finiteWindowTransferWord w β (fun _ => []) q
          (VectorMeasure.dirac 0 (ζ⁻¹^(f/2)*localAmp))) = 0 := by
        rw [finiteWindowTransferWord_coord_dirac_zero w β _ q _ u hNeutral]
        simp only [localAmp, mul_zero]
      rw [hzero, add_zero]
      change (∑ _ : Unit, (basis _).coord u (finiteWindowTransferWord w β dirs q (ζ⁻¹^(f/2) • U))) = _
      rw [Fintype.sum_unique, finiteWindowTransferWord_coord_fieldDivision]
  | marked hf hm hd =>
      have hNil : dirs = fun _ => [] := by
        funext l
        have h : (dirs l).length ≤ ordinaryJetOrder dirs :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (dirs i).length) (Finset.mem_univ l)
        exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hd ▸ h))
      subst dirs
      have h := finiteWindowTransferWord_markedFirstTrim_restore_coord
        w r κ hr hκ β q ζ U u hNeutral hU hRows
      exact h.trans (finiteWindowTransferWord_coord_fieldDivision w β _ q ζ U u)
  | quadratic hf hm hd => omega
  | slope hf hm hd => omega
  | quartic hf hm hd => omega

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
