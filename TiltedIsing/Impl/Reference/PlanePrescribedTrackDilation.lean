-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedShellDilation
public import TiltedIsing.Impl.Reference.PlaneShiftContactDilation
import TiltedIsing.Impl.Reference.PlaneBirthSeedDilation
import all TiltedIsing.Impl.Reference.PositionPlaneDiracTrim
import Mathlib.Tactic

/-! # Prescribed later ordinary histories in the earlier shell units -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Both stored sectors' prescribed local contacts are fixed by halving. -/
theorem nativePositionPlanePrescribedContacts_half
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) :
    let U := nativePositionContactAtoms nativePositionLocalWordLabels
      (nativePositionPrescribedContacts D g w j)
    nativePositionPlaneWords_half nativePositionLocalWordLabels U = U := by
  intro U
  funext m
  refine Fin.cases (nativePositionPlanePrescribedOrdinaryContacts_half D g w j) (fun k => ?_) m
  obtain rfl : k = 0 := Fin.eq_zero k
  funext l
  let X := (Fin 2 ⊕ Fin 1) → ℝ × ℝ
  let a := nativePositionPrescribedContacts D g w j 1 l
  change ((Real.sqrt (1/2))^2 *
    (1/2 : ℝ)^(ordinaryJetOrder (fun _ : Fin 2 => []) + 1) / (1/2 : ℝ)^2) •
    ((VectorMeasure.dirac (0 : X) a).map (fun x : X => (1/2 : ℝ) • x)) =
      VectorMeasure.dirac (0 : X) a
  rw [map_dirac' _ (by fun_prop : Measurable (fun x : X => (1/2 : ℝ) • x)), smul_zero,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hOrder : ordinaryJetOrder (fun _ : Fin 2 => []) = 0 := by simp [ordinaryJetOrder]
  rw [hOrder]
  norm_num

/-- A generated later track with finite incoming rows is the prescribed
earlier-track recursion on the halved boundary. Its entries keep the
later ratios, divisor and local-polynomial amplitudes. -/
theorem selectedPositionPlaneTrack_half_eq_prescribed_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
      (seed : NativePositionWords base.2) (n : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let L := nativePositionTrackLabels base
      let late := nativePositionPlaneTrack base D g w 1 seed
      let E (k : ℕ) := (nativeStepRatio D g (k+1), nativeDivisor D g (k+2),
        nativePositionPrescribedContacts D g w (k+2))
      (∀ k ≤ n, ‖nativeStepRatio D g k‖ ≤ 1/4) →
      (∀ m l q, (base.2.directions m l q).length ≤ 2) →
      (∀ k < n, ∀ m l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^(k+1))⁻¹ • x)
        ∂(late k m l).variation) < ⊤) →
      nativePositionPlaneWords_half (L n).2 (late n) =
        nativePositionPlanePrescribedTrack base D 0 (nativePositionPlaneWords_half base.2 seed) E n := by
  obtain ⟨κ₀, hκ₀, hShell⟩ := selectedPositionPlaneShellAtRatio_half_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g w base seed n κ hκ hcap D L late E hz hDirs hWin
  induction n with
  | zero => rfl
  | succ n ih =>
    let early := nativePositionPlanePrescribedTrack base D 0 (nativePositionPlaneWords_half base.2 seed) E
    let z := nativeStepRatio D g (n+1)
    let ζ := nativeDivisor D g (n+2)
    let localRows := nativePositionContactAtoms nativePositionLocalWordLabels
      (nativePositionPrescribedContacts D g w (n+2))
    have hStep := hShell i g z n (hz n (Nat.le_succ n)) (hz (n+1) le_rfl) (hz (n+1) le_rfl)
      κ hκ hcap (L n).2 nativePositionLocalWordLabels (late n) localRows (1+z) ζ
      (nativePositionTrackLabels_directions_length_le_two base hDirs n)
      (hWin n (Nat.lt_succ_self n))
    have hLate : late (n+1) = nativePositionShellCoefficients (L n).2 nativePositionLocalWordLabels
        (nativePositionShellGeometryPAtRatio D (n+1) z) nativePositionTrimGeometryP
        (1+z) ζ (late n) localRows := by
      rw [show late (n+1) = nativePositionPlaneTrack base D g w 1 seed (n+1) from rfl,
        nativePositionPlaneTrack, Nat.add_comm 1 n]
      rfl
    have hEarly : early (n+1) = nativePositionShellCoefficients (L n).2 nativePositionLocalWordLabels
        (nativePositionShellGeometryPAtRatio D n z) nativePositionTrimGeometryP
        (1+z) ζ (early n) localRows := by
      simp only [early, nativePositionPlanePrescribedTrack, Nat.zero_add]
      rfl
    have hLocal : nativePositionPlaneWords_half nativePositionLocalWordLabels localRows = localRows :=
      nativePositionPlanePrescribedContacts_half D g w (n+2)
    have hPrev : nativePositionPlaneWords_half (L n).2 (late n) = early n :=
      ih (fun k hk => hz k (hk.trans (Nat.le_succ n)))
        (fun k hk => hWin k (hk.trans (Nat.lt_succ_self n)))
    let earlier := nativePositionShellCoefficients (L n).2 nativePositionLocalWordLabels
      (nativePositionShellGeometryPAtRatio D n z) nativePositionTrimGeometryP (1+z) ζ
    change nativePositionPlaneWords_half (L (n+1)).2 (late (n+1)) = early (n+1)
    exact ((congrArg (nativePositionPlaneWords_half (L (n+1)).2) hLate).trans hStep).trans
      ((congrArg₂ earlier hPrev hLocal).trans hEarly.symm)

end TiltedIsing.Impl.Reference.Packet7R1
