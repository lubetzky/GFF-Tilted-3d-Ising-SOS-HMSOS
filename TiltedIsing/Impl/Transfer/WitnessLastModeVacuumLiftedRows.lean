-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints
import Mathlib.Tactic

/-! # Signed bulk rows in the Gram coordinates of the shell vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- One bulk input of the vacuum in the normalization of the shell
covariance. Its factor of (1/m!) is the ordered-word factorial,
separate from the logarithmic factorial for the whole channel. -/
@[expose] noncomputable def witnessLastModeLiftedVacuumRow
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ)
    (ρ s : ℝ) (n : ℕ) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → ℤ × ℤ) : ℂ :=
  let τ := finiteVolumeBBFFlavorTwist p θ
  let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
    (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
  ((n + 2).factorial : ℂ)⁻¹ *
    (((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ) * (s : ℂ) ^ jetWordOrder α) *
    (if jetKernelOneStepWordColorMask b α then
      V.value (n + 2) α x * ∏ j, χ (α j) (x j) else 0)

/-- The gauged input of the normalized vacuum is translation invariant
even when the chosen pivot is a white occurrence. -/
theorem witnessLastModeLiftedVacuumRow_translate
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ)
    (ρ s : ℝ) (n : ℕ) (b : Fin (n + 2) → Bool) (α : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → ℤ × ℤ) (t : ℤ × ℤ) :
    witnessLastModeLiftedVacuumRow V θ ρ s n b α (fun j => x j + t) =
      witnessLastModeLiftedVacuumRow V θ ρ s n b α x := by
  unfold witnessLastModeLiftedVacuumRow
  dsimp only
  split_ifs
  · by_cases hbal : InfraredBalancedLabels (fun j => (α j).1)
    · exact congrArg (fun u : ℂ => ((n + 2).factorial : ℂ)⁻¹ *
        (((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ) * (s : ℂ) ^ jetWordOrder α) * u)
        (finiteVolumeBBF_gaugedBulkInput_translate V θ α hbal x t)
    · simp only [V.support (n + 2) α (fun h => hbal h.2.2), zero_mul, mul_zero]
  · rfl

/-- The actual rescaled quotient input of a fully integrated word is
the absolutely convergent sum of its signed bulk row at any pivot.
The identity preserves the derivative powers and the ordered-word
factorial used in the vacuum expansion (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_liftedVacuumRow_hasSum_at_pivot
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (n : ℕ) (heven : Even (n + 2)) (b : Fin (n + 2) → Bool)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) (pivot : Fin (n + 2)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun a : JetLeg => if a.1.val % 2 = 0 then
      (τ (infraredLabelFlavor a.1))⁻¹ else τ (infraredLabelFlavor a.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV
    let Y := {z : Fin (n + 2) → ℤ × ℤ //
      z pivot = 0 ∧ ∀ i, (z i : Q[Γ]) = x i - x pivot}
    let F := fun z : Y => witnessLastModeLiftedVacuumRow V θ ρ s n b α z.val
    Summable (fun z => ‖F z‖) ∧ HasSum F
      (((n + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFRescaledInput Γ τ κ s u n b α x) := by
  intro τ χ phase hphase u Y F
  obtain ⟨hab, hsum⟩ :=
    finiteVolumeBBFPhysicalInput_hasSum_at_pivot V Γ θ hθ κ ρ s hκ hρ hs hV n b α x pivot hphase
  let c : ℂ := ((n + 2).factorial : ℂ)⁻¹ *
    (((ρ ^ (n + 2) * (Real.sqrt s) ^ (n + 2) : ℝ) : ℂ) * (s : ℂ) ^ jetWordOrder α)
  refine ⟨?_, ?_⟩
  · change Summable (fun z : Y => ‖c * (if jetKernelOneStepWordColorMask b α then
        V.value (n + 2) α z.val * ∏ j, χ (α j) (z.val j) else 0)‖)
    simp only [norm_mul]
    exact hab.mul_left ‖c‖
  · rw [finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs u n heven, ← mul_assoc]
    exact hsum.mul_left c

end TiltedIsing.Impl.Transfer
