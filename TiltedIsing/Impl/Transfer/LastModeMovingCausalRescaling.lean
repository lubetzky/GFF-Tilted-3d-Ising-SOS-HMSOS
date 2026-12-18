-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.Transfer.LastModeMovingShellRescaling

/-! # Output field units of the grid history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers

private theorem lastMode_shellMoment_map_retained {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ)
    (ξ ψ u : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (X : Algebra d) :
    ExteriorAlgebra.map u (finiteVolumeShellMoment C ξ ψ X) =
      finiteVolumeShellMoment C ξ (u.comp ψ) X := by
  have h := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C u)
    (ExteriorAlgebra.map (ξ.prod ψ) X)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at h
  exact h.symm

/-- Move each field normalization to the output of the shell that produced
its jet. In these units the bare covariance is integrated first and each
following covariance is the unscaled shifted-grid sample of the causal
shell. The compensation for the next step is transported by the same
field map as the retained interaction ( and §5.4.1 [`sec:infrared-scales`]). -/
theorem lastMode_causalGridHistory_eq_outputRescaled
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    {d : ℕ} (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (g : SourceRGNormalizedShells)
    (t : ℕ → ℂ) (A : ℕ → Algebra d) (X : Algebra d)
    (hA : ∀ j, IsNilpotent (A j)) (J : ℕ) :
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let C j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let W := witnessUnnormalizedShellHistory
      (fun j => finiteVolumeBBFGridCovariance Γ τ grid (fun ν q => t j ^ 2 * g (j + 1) ν q))
      (fun _ => LinearMap.id) f A (finiteVolumeShellMoment (C 0) LinearMap.id LinearMap.id X)
    let correction : ℕ → Algebra d
      | 0 => 0
      | j + 1 => ExteriorAlgebra.map (f j) (A j)
    witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f correction X (J + 1) =
      ExteriorAlgebra.map (f J) (W J) := by
  intro f C W correction
  induction J with
  | zero =>
    change finiteVolumeShellMoment (C 0) LinearMap.id (f 0) (X * IsNilpotent.exp 0) =
      ExteriorAlgebra.map (f 0) (finiteVolumeShellMoment (C 0) LinearMap.id LinearMap.id X)
    rw [lastMode_shellMoment_map_retained, LinearMap.comp_id, IsNilpotent.exp_zero, mul_one]
  | succ j ih =>
    rw [witnessUnnormalizedShellHistory, ih]
    change finiteVolumeShellMoment (C (j + 1)) LinearMap.id (f (j + 1))
      (ExteriorAlgebra.map (f j) (W j) * IsNilpotent.exp (ExteriorAlgebra.map (f j) (A j))) = _
    rw [← IsNilpotent.map_exp (hA j), ← map_mul, ← finiteVolumeShellMoment_restrict,
      LinearMap.id_comp]
    have hw := lastMode_gridShellHistory_rescale Γ τ grid (fun k => g (k + 1)) t A
      (finiteVolumeShellMoment (C 0) LinearMap.id LinearMap.id X) j
    change W (j + 1) = finiteVolumeShellMoment (C (j + 1)) (f j) (f j)
      (W j * IsNilpotent.exp (A j)) at hw
    rw [hw, lastMode_shellMoment_map_retained]

/-- The transported physical compensation is the negative kinetic
insertion divided by the outgoing field ratio. It is evaluated only in
the active cutoff of the successor shell (§5.4.2 [`sec:critical-flow`]). -/
theorem LastModeMatchedDispersion.causalKineticInsertion_eq_in_outputFields
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ)
    {d : ℕ} (ω : Fin d → Fin 2) (q : Fin d → ℝ × ℝ) :
    let Z := M.bulk.referenceNormalization
    let z := Z (j + 1) / Z j - 1
    let ζ := 1 + M.torusHistory.z (j + 1)
    let χ i := adaptedInfraredCutoff M.infrared (j + 1) (q i)
    let L i := linearDispersion M.infrared.shell (ω i) (q i)
    ExteriorAlgebra.map (M.torusHistory.fieldScale j • LinearMap.id)
      (bilinearForm d (Matrix.diagonal fun i => if χ i = 0 then 0 else -(z : ℂ) * L i)) =
      bilinearForm d (Matrix.diagonal fun i =>
        if χ i = 0 then 0 else -(M.torusHistory.z (j + 1) * L i / ζ)) := by
  classical
  intro Z z ζ χ L
  let t := M.torusHistory.fieldScale j
  let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
  have hdiag (k : Fin d → ℂ) : bilinearForm d (Matrix.diagonal k) = ∑ i, k i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  have hζ : ζ ≠ 0 := by
    intro hz
    apply M.torusHistory.Z_ne_zero (j + 1)
    rw [M.torusHistory.z_recursion j, show 1 + M.torusHistory.z (j + 1) = 0 from hz, mul_zero]
  have ht : t ^ 2 = ζ⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hζ).2
    apply mul_left_cancel₀ (M.torusHistory.Z_ne_zero j)
    calc
      _ = t ^ 2 * (M.torusHistory.Z j * ζ) := by ac_rfl
      _ = M.torusHistory.Z j := by
        rw [← M.torusHistory.z_recursion j]
        exact M.torusHistory.fieldScale_sq j
      _ = _ := (mul_one _).symm
  have hz : (z : ℂ) = M.torusHistory.z (j + 1) := by
    change (z : ℂ) = (Z (j + 1) : ℂ) / (Z j : ℂ) - 1
    dsimp only [z]
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one]
  have hp (i : Fin d) : ExteriorAlgebra.map f (pair i i) = t ^ 2 • pair i i := by
    change ExteriorAlgebra.map f
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) = _
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, f, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, smul_mul_smul, pow_two]
    rfl
  change ExteriorAlgebra.map f _ = _
  rw [hdiag, hdiag, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hχ : χ i = 0
  · simp [hχ]
  · simp only [if_neg hχ, map_smul, hp, smul_smul, ht, hz]
    congr 1
    ring

end TiltedIsing.Impl.Transfer
