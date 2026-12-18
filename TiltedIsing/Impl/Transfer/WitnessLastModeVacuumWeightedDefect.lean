-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumLiftedMass
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedMass
import Mathlib.Tactic

/-! # Weighted determinant error for fully contracted bulk rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The same pinned mass holds when the slots are numbered by the
length of a relabelled occurrence word. -/
theorem witnessLastMode_liftedVacuumRow_mass_cast
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ v, ‖θ v‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s)
    (n : ℕ) (heven : Even (n + 2)) (b : Fin (n + 2) → Bool)
    (m : ℕ) (e : m = n + 2) (pin : Fin m) :
    let F := fun y : {y : Fin m → JetLeg × (ℤ × ℤ) // (y pin).2 = 0} =>
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖witnessLastModeLiftedVacuumRow K θ ρ s n b
          (fun j => (y.val ((finCongr e).symm j)).1)
          (fun j => (y.val ((finCongr e).symm j)).2)‖
    Summable F ∧ (∑' y, F y) =
      (ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
        (K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b)).toReal := by
  subst m
  exact witnessLastMode_liftedVacuumRow_mass K θ hθ κ ρ s hρ hs hK n heven b pin

/-- Removing the empty external position weight converts the
dimensionless BBF estimate back to scalar vacuum mass. -/
theorem witnessLastMode_vacuumScore_unweight {X L : Type*} [Fintype L]
    (Γ : AddSubgroup (ℤ × ℤ)) (l : X → Fin 0 → Q[Γ])
    (κ s : ℝ) (hs : 0 < s) (q : ℕ) (D : X → L → ℝ) (B : ℝ) :
    let M := fun z : X => ∑ h, D z h
    let score := fun z : X => ∑ h, (4 / 5 : ℝ) ^ (q + q + 0) *
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (l z) * D z h)
    Summable score → (∑' z, score z) ≤ B →
      Summable M ∧ (∑' z, M z) ≤ s ^ 2 * (5 / 4 : ℝ) ^ (2 * q) * B := by
  intro M score hsum hbound
  let fac := (4 / 5 : ℝ) ^ (q + q + 0) * (s ^ 2)⁻¹
  have heq : score = (fun z => fac * M z) := by
    funext z
    simp [finiteVolumeJetBBFPositionWeight, finiteVolumeJetDiameter, score, fac, M, Finset.mul_sum, mul_assoc]
  rw [heq] at hsum hbound
  have hfac : 0 < fac := by dsimp [fac]; positivity
  refine ⟨(summable_mul_left_iff hfac.ne').mp hsum, ?_⟩
  have hfactor : fac⁻¹ = s ^ 2 * (5 / 4 : ℝ) ^ (2 * q) := by
    simp only [fac, Nat.add_zero, mul_inv, inv_inv, ← inv_pow, ← two_mul]
    norm_num
    ring
  rw [tsum_mul_left] at hbound
  have hn := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfac.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul, hfactor] at hn

end TiltedIsing.Impl.Transfer
