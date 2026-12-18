-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalRescaling
public import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionBudget
import TiltedIsing.Impl.Transfer.LastModeMovingShellHistory
import Mathlib.Tactic

/-! # Physical prefix in the outgoing shell units -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers

set_option backward.isDefEq.respectTransparency false in
/-- The physical stopped prefix, followed by its terminal moment, can be
evaluated with the unscaled shell covariances. The bare shell has zero
correction. Each subsequent correction is the physical kinetic subtraction
in the preceding output fields. The terminal moment undoes the last field
change on both the integrated and retained legs (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalTerminalMoment_eq_outputRescaled
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {d n : ℕ} (θ : AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (X : Algebra d) (V : Matrix (Fin d) (Fin d) ℂ)
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace n) (J : ℕ) :
    let P := M.infrared
    let Z := M.bulk.referenceNormalization
    let τ := finiteVolumeBBFFlavorTwist P.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let L i := linearDispersion P.shell (grid i).1 (q i)
    let g := criticalCausalShells (criticalHalfCutoff P)
      (criticalMatchingShell (criticalHalfCutoff P) (adaptedInfraredCutoff P 0) false)
      (fun j => if j = 0 then 0 else Z j / Z (j - 1) - 1) Z false
    let t := M.torusHistory.fieldScale
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let G j := finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t j ^ 2 * g (j + 1) ν q)
    let A j := bilinearForm d (Matrix.diagonal fun i =>
      if adaptedInfraredCutoff P (j + 1) (q i) = 0 then 0
      else -((Z (j + 1) / Z j - 1 : ℝ) : ℂ) * L i)
    let B : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff P (j + 1) (q i) = 0 then 0
          else -(M.torusHistory.z (j + 1) * L i / (1 + M.torusHistory.z (j + 1))))
    let h : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t J)⁻¹ • LinearMap.id
    finiteVolumeShellMoment V LinearMap.id ψ
        (witnessUnnormalizedShellHistory G (fun _ => LinearMap.id) f A
          (finiteVolumeShellMoment (C 0) LinearMap.id LinearMap.id X) J) =
      finiteVolumeShellMoment (((t J)⁻¹) ^ 2 • V) LinearMap.id (ψ.comp h)
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B X (J + 1)) := by
  intro P Z τ q L g t f C G A B h
  have hA (j : ℕ) : IsNilpotent (A j) := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hB : B = (fun k => match k with
      | 0 => 0
      | j + 1 => ExteriorAlgebra.map (f j) (A j)) := by
    funext k
    cases k with
    | zero => rfl
    | succ j =>
      exact (M.causalKineticInsertion_eq_in_outputFields j (fun i => (grid i).1) q).symm
  have heq := lastMode_causalGridHistory_eq_outputRescaled Γ τ grid g t A X hA J
  change witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f
    (fun k => match k with
      | 0 => 0
      | j + 1 => ExteriorAlgebra.map (f j) (A j)) X (J + 1) =
    ExteriorAlgebra.map (f J) (witnessUnnormalizedShellHistory G (fun _ => LinearMap.id) f A
      (finiteVolumeShellMoment (C 0) LinearMap.id LinearMap.id X) J) at heq
  have ht : t J ≠ 0 := by
    intro hz
    have he := M.torusHistory.fieldScale_sq J
    change t J ^ 2 * M.torusHistory.Z (J + 1) = M.torusHistory.Z J at he
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at he
    exact M.torusHistory.Z_ne_zero J he.symm
  have hh : h.comp (f J) = LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp [h, f, smul_smul, ht]
  let Y := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B X (J + 1)
  have hterminal :
      finiteVolumeShellMoment V h (ψ.comp h) Y =
        finiteVolumeShellMoment (((t J)⁻¹) ^ 2 • V) LinearMap.id (ψ.comp h) Y := by
    have he := congrArg (ExteriorAlgebra.map ψ)
      (lastMode_shellMoment_eq_scaledNoiseCovariance V ((t J)⁻¹) Y)
    change ExteriorAlgebra.map ψ (finiteVolumeShellMoment V h h Y) =
      ExteriorAlgebra.map ψ (finiteVolumeShellMoment (((t J)⁻¹) ^ 2 • V) LinearMap.id h Y) at he
    have hmap (D : Matrix (Fin d) (Fin d) ℂ)
        (ξ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) :
        ExteriorAlgebra.map ψ (finiteVolumeShellMoment D ξ h Y) =
          finiteVolumeShellMoment D ξ (ψ.comp h) Y := by
      have hm := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external D ψ)
        (ExteriorAlgebra.map (ξ.prod h) Y)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hm
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at hm
      exact hm.symm
    simpa only [hmap] using he
  change _ = finiteVolumeShellMoment (((t J)⁻¹) ^ 2 • V) LinearMap.id (ψ.comp h) Y
  rw [← hterminal]
  dsimp only [Y]
  rw [hB, heq, ← finiteVolumeShellMoment_restrict, hh, LinearMap.comp_assoc, hh,
    LinearMap.comp_id]

/-- The transported subtraction in the physical prefix is represented by
the onsite chart on the active grid of the successor shell (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem LastModeMatchedDispersion.causalOutputCorrection_activeReadout
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) :
    let P := M.infrared
    let τ := finiteVolumeBBFFlavorTwist P.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let s := infraredScale P.shell (j + 1)
    let z := M.torusHistory.z (j + 1)
    let U := lastMode_causalLinearCorrectionChart Γ τ P.shell κ ρ s (z / (1 + z))
    let read := finiteVolumeBBFGridChartPolynomial Γ P.shell.p τ grid κ ρ s U
    let active := Finset.univ.filter (fun i : Fin d => adaptedInfraredCutoff P (j + 1) (q i) ≠ 0)
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let L i := linearDispersion P.shell (grid i).1 (q i)
    let A := bilinearForm d (Matrix.diagonal fun i =>
      if adaptedInfraredCutoff P (j + 1) (q i) = 0 then 0
      else -((M.bulk.referenceNormalization (j + 1) / M.bulk.referenceNormalization j - 1 : ℝ) : ℂ) * L i)
    WitnessGridChartBalanced U ∧
      E read = E (ExteriorAlgebra.map (M.torusHistory.fieldScale j • LinearMap.id) A) := by
  intro P τ q s z U read active E L A
  obtain ⟨hbal, _, hread⟩ :=
    lastMode_causalLinearCorrectionChart_activeReadout Γ P θ hθ grid κ ρ hρ (j + 1)
      (z / (1 + z))
  refine ⟨hbal, hread.trans ?_⟩
  rw [show ExteriorAlgebra.map (M.torusHistory.fieldScale j • LinearMap.id) A =
      bilinearForm d (Matrix.diagonal fun i =>
        if adaptedInfraredCutoff P (j + 1) (q i) = 0 then 0 else -(z * L i / (1 + z))) from
    M.causalKineticInsertion_eq_in_outputFields j (fun i => (grid i).1) q]
  congr 3
  funext i
  split_ifs
  · rfl
  · rw [neg_mul, div_mul_eq_mul_div]

/-- The output field change preserves the quadratic smallness of the
actual running correction. Its norm budget is uniform over the shell
index whenever the same bound on the normalization increment holds
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.causalOutputCorrection_norm_le
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (hτ : ∀ ν x, ‖τ ν x‖ = 1)
    (κ ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (C : ℝ) :
    let P := M.infrared.shell
    let s := infraredScale P (j + 1)
    let z := M.torusHistory.z (j + 1)
    ‖z‖ ≤ 1 / 2 → ‖z‖ ≤ C * δ ^ 2 →
    ‖lastMode_causalLinearCorrectionChart Γ τ P κ ρ s (z / (1 + z))‖ ≤
      (2 * ρ ^ 2 * C *
        (∑ ν : Fin 2, ∑ a : Fin 2,
          ‖linearDispersion P ν (if a = 0 then (1, 0) else (0, 1))‖)) * δ ^ 2 := by
  intro P s z hsmall hratio
  have hζ : 1 / 2 ≤ ‖(1 : ℂ) + z‖ := by
    have h := norm_sub_le ((1 : ℂ) + z) z
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hz : ‖z / (1 + z)‖ ≤ 2 * (C * δ ^ 2) := by
    rw [norm_div]
    calc
      _ ≤ ‖z‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hζ
      _ ≤ 2 * (C * δ ^ 2) := by linarith
  have hs : 0 < s := div_pos P.dStar.property (by positivity)
  refine (lastMode_causalLinearCorrectionChart_norm_le Γ τ hτ P κ ρ s hρ hs _).trans ?_
  calc
    _ ≤ (ρ ^ 2 * (2 * (C * δ ^ 2))) *
        (∑ ν : Fin 2, ∑ a : Fin 2,
          ‖linearDispersion P ν (if a = 0 then (1, 0) else (0, 1))‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (sq_nonneg _)) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.Transfer
