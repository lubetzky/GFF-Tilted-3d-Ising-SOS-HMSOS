-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCounterterm
public import TiltedIsing.Impl.Transfer.LastModeMovingReflectedCausalGrid
import TiltedIsing.Impl.Transfer.LastModeMovingCausalRescaling
import TiltedIsing.Impl.Transfer.LastModeMovingShellHistory
import all TiltedIsing.Impl.Transfer.LastModeMovingF54CausalMoment
import Mathlib.Tactic

/-! # The physical stopped moment in the fields of the sampled history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The signed-grid kinetic subtraction, transported through the field
change of the sampled normalization, has precisely the coefficient
used in the sampled finite vacuum prefix (§5.4.1 [`sec:infrared-scales`]). -/
theorem lastMode_sampledKineticInsertion_eq_in_outputFields
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    {d : ℕ} (ω : Fin d → Fin 2) (q : Fin d → ℝ × ℝ) (j : ℕ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ k, 0 < R.Z k) →
    let z := (R.z (j + 1) : ℂ)
    let t := (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ)
    let χ i := adaptedInfraredCutoff D (j + 1) (q i)
    let L i := linearDispersion D.shell (ω i) (q i)
    ExteriorAlgebra.map (t • LinearMap.id)
      (bilinearForm d (Matrix.diagonal fun i => if χ i = 0 then 0 else -z * L i)) =
      bilinearForm d (Matrix.diagonal fun i =>
        if χ i = 0 then 0 else -(z / (1 + z)) * L i) := by
  classical
  intro R hZ z t χ L
  let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
  have ht : t ^ 2 = (1 + z)⁻¹ := by
    rw [show 1 + z = _ from lastMode_prescribedRatio_eq_of_referenceRecursion R hZ j, inv_div]
    change (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ) ^ 2 = _
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg (hZ j).le (hZ _).le), Complex.ofReal_div]
  have hdiag (k : Fin d → ℂ) : bilinearForm d (Matrix.diagonal k) = ∑ i, k i • pair i i := by
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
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
  · simp only [if_neg hχ, map_smul, hp, smul_smul, ht]
    congr 1
    ring

set_option backward.isDefEq.respectTransparency false in
/-- The physical bare-and-absorbed grid moment uses the sampled normalization.
After the final shell, the inverse of the last field change acts on both
the terminal covariance and the selected legs. The right side uses the
same history and kinetic term as the retained vacuum factorization
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledCausalGridMoment_eq_outputRescaled
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (θ : AddChar (ℤ × ℤ) ℂ) {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (J : ℕ) (discarded : Finset (Fin d)) (select : Fin 2 → Fin d)
    (scale : ℝ) (X : Algebra d) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ k, 0 < R.Z k) →
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let L i := linearDispersion D.shell (grid i).1 (q i)
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let t j := Real.sqrt (R.Z j / R.Z (j + 1))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) * L i)
    let v i := if i ∈ discarded then
        (R.Z J : ℂ) * ((adaptedInfraredCutoff D (J + 1) (q i) : ℂ) /
          ((R.Z J : ℂ) * L i + (localDispersion D.shell (grid i).1 (q i) - L i)))
      else 0
    let h : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t J : ℂ)⁻¹ • LinearMap.id
    lastModeCausalGridMoment D Γ θ grid R.Z (fun j => R.z (j + 1)) t J discarded select scale X =
      finiteVolumeShellMoment (((t J : ℂ)⁻¹) ^ 2 • Matrix.diagonal v) LinearMap.id
        (((scale : ℂ) • lastModeGridRestriction select).comp h)
        (witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic X (J + 1)) := by
  intro R hZ τ q L g t f cov kinetic v h
  let z j := R.z (j + 1)
  let ψ := (scale : ℂ) • lastModeGridRestriction select
  let A j := bilinearForm d (Matrix.diagonal fun i =>
    if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0 else -(z j : ℂ) * L i)
  let G j := finiteVolumeBBFGridCovariance Γ τ grid (fun ν p => (t j : ℂ)^2 * g (j + 1) ν p)
  let W := witnessUnnormalizedShellHistory G (fun _ => LinearMap.id) f A
    (finiteVolumeShellMoment (cov 0) LinearMap.id LinearMap.id X)
  have hmoment : lastModeCausalGridMoment D Γ θ grid R.Z z t J discarded select scale X =
      finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ (W J) := by
    unfold lastModeCausalGridMoment
    dsimp only
    rw [witnessUnnormalizedShellHistory_tail]
    have hz : (fun k => if k = 0 then 0 else z (k - 1)) = R.z := by
      funext k
      cases k with
      | zero => simpa using R.z_zero.symm
      | succ k => simp [z]
    rw [hz]
    simp only [ite_true, one_smul, one_pow, one_mul, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hzero : bilinearForm d (Matrix.diagonal (fun _ : Fin d => (0 : ℂ))) = 0 := by
      simp [bilinearForm]
    rw [hzero, IsNilpotent.exp_zero, mul_one]
    rfl
  rw [hmoment]
  have hkin : kinetic = (fun k => match k with
      | 0 => 0
      | j + 1 => ExteriorAlgebra.map (f j) (A j)) := by
    funext k
    cases k with
    | zero => rfl
    | succ j =>
      exact (lastMode_sampledKineticInsertion_eq_in_outputFields D H (fun i => (grid i).1) q j hZ).symm
  have heq := lastMode_causalGridHistory_eq_outputRescaled Γ τ grid g
    (fun j => (t j : ℂ)) A X (fun j => ⟨_, bilinearForm_pow_eq_zero _⟩) J
  change witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f
    (fun k => match k with | 0 => 0 | j + 1 => ExteriorAlgebra.map (f j) (A j)) X (J + 1) =
    ExteriorAlgebra.map (f J) (W J) at heq
  have ht : (t J : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos (hZ J) (hZ (J + 1)))).ne'
  have hh : h.comp (f J) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (t J : ℂ)⁻¹ • ((t J : ℂ) • x) = x
    rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
  let Y := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic X (J + 1)
  have hY : Y = ExteriorAlgebra.map (f J) (W J) := by
    dsimp only [Y]
    rw [hkin, heq]
  have hterminal :
      finiteVolumeShellMoment (Matrix.diagonal v) h (ψ.comp h) Y =
        finiteVolumeShellMoment (((t J : ℂ)⁻¹) ^ 2 • Matrix.diagonal v) LinearMap.id (ψ.comp h) Y := by
    have he := congrArg (ExteriorAlgebra.map ψ)
      (lastMode_shellMoment_eq_scaledNoiseCovariance (Matrix.diagonal v) ((t J : ℂ)⁻¹) Y)
    change ExteriorAlgebra.map ψ (finiteVolumeShellMoment (Matrix.diagonal v) h h Y) =
      ExteriorAlgebra.map ψ (finiteVolumeShellMoment
        (((t J : ℂ)⁻¹) ^ 2 • Matrix.diagonal v) LinearMap.id h Y) at he
    have hmap (C : Matrix (Fin d) (Fin d) ℂ)
        (ξ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) :
        ExteriorAlgebra.map ψ (finiteVolumeShellMoment C ξ h Y) =
          finiteVolumeShellMoment C ξ (ψ.comp h) Y := by
      have hm := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C ψ)
        (ExteriorAlgebra.map (ξ.prod h) Y)
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hm
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map] at hm
      exact hm.symm
    simpa only [hmap] using he
  change _ = finiteVolumeShellMoment (((t J : ℂ)⁻¹) ^ 2 • Matrix.diagonal v) LinearMap.id (ψ.comp h) Y
  rw [← hterminal, hY, ← finiteVolumeShellMoment_restrict, hh, LinearMap.comp_assoc, hh,
    LinearMap.comp_id]

end TiltedIsing.Impl.Transfer
