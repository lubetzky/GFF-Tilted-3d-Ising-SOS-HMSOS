-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumLiftedRows
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Pinned vacuum row masses at the actual shell normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- The pinned, weighted mass of a normalized vacuum input is exactly
the masked bulk degree norm times its engineering scale. The
word-length factorial cancels the factorial in the pinned mass identity.
The shell power (s^{-2}) is on this one vertex. -/
theorem witnessLastMode_liftedVacuumRow_mass
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ v, ‖θ v‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s)
    (n : ℕ) (heven : Even (n + 2)) (b : Fin (n + 2) → Bool) (pin : Fin (n + 2)) :
    let F := fun y : {y : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pin).2 = 0} =>
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖witnessLastModeLiftedVacuumRow K θ ρ s n b
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖
    Summable F ∧ (∑' y, F y) =
      (ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
        (K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b)).toReal := by
  intro F
  let z : ℂ := ((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ)
  let fac : ℂ := (n + 2).factorial
  let c := fac⁻¹ * z
  have hτ (w : Fin 2) (v : ℤ × ℤ) : ‖finiteVolumeBBFFlavorTwist p θ w v‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) v * θ v‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let χ (a : JetLeg) := if a.1.val % 2 = 0 then
    (finiteVolumeBBFFlavorTwist p θ (infraredLabelFlavor a.1))⁻¹
    else finiteVolumeBBFFlavorTwist p θ (infraredLabelFlavor a.1)
  have hχ (a : JetLeg) (v : ℤ × ℤ) : ‖χ a v‖ = 1 := by
    dsimp only [χ]
    split_ifs
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  have hnorm (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
      ‖witnessLastModeLiftedVacuumRow K θ ρ s n b α x‖ =
        ‖if jetKernelOneStepWordColorMask b α then c * (K.rescaleJets s).value (n + 2) α x
          else 0‖ := by
    unfold witnessLastModeLiftedVacuumRow
    dsimp only
    split_ifs
    · rw [← mul_assoc fac⁻¹ z ((s : ℂ) ^ jetWordOrder α)]
      change ‖c * (s : ℂ) ^ jetWordOrder α * (K.value (n + 2) α x * ∏ j, χ (α j) (x j))‖ = _
      simp only [JetKernel.rescaleJets, norm_mul, norm_prod, hχ, Finset.prod_const_one,
        mul_one, mul_assoc]
    · simp
  have h := hK.masked_joint_summable_and_eq hρ hs n pin c (jetKernelOneStepWordColorMask b)
  have hF : F = fun y =>
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖if jetKernelOneStepWordColorMask b (fun j => (y.val j).1) then
          c * (K.rescaleJets s).value (n + 2) (fun j => (y.val j).1) (fun j => (y.val j).2)
        else 0‖ := by
    funext y
    dsimp only [F]
    rw [hnorm]
  rw [hF]
  refine ⟨h.1, h.2.trans ?_⟩
  have hfac : ‖fac‖ = ((n + 2).factorial : ℝ) := Complex.norm_natCast _
  have hne : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have hcancel : (s ^ 2)⁻¹ * ‖c‖ * ((n + 2).factorial : ℝ) = (s ^ 2)⁻¹ * ‖z‖ := by
    rw [show ‖c‖ = ‖fac‖⁻¹ * ‖z‖ by simp only [c, norm_mul, norm_inv], hfac]
    field_simp
  rw [hcancel, jetKernelOneStep_input_engineering (n + 2) heven ρ s hρ hs]

/-- All colour words of a fixed degree partition the normalized vacuum
row mass. The degree sum therefore uses the original bulk norm and has
no extra colour multiplicity. -/
theorem witnessLastMode_sum_liftedVacuumRow_mass
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ v, ‖θ v‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s)
    (n : ℕ) (heven : Even (n + 2)) (pin : Fin (n + 2)) :
    (∑ b : Fin (n + 2) → Bool,
      ∑' y : {y : Fin (n + 2) → JetLeg × (ℤ × ℤ) // (y pin).2 = 0},
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖witnessLastModeLiftedVacuumRow K θ ρ s n b (fun j => (y.val j).1)
          (fun j => (y.val j).2)‖) =
      K.oneStepInputDegreeMass κ ρ s (n + 2) := by
  simp_rw [(witnessLastMode_liftedVacuumRow_mass K θ hθ κ ρ s hρ hs hK n heven _ pin).2]
  rw [← Finset.mul_sum, hK.sum_wordColorMask_toReal hρ hs,
    JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [Nat.cast_add, Nat.cast_ofNat]

end TiltedIsing.Impl.Transfer
