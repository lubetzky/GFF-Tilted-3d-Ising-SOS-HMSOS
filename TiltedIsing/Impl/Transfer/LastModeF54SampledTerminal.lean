-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCausalMoment
public import TiltedIsing.Impl.Transfer.LastModeMovingF54SampledTerminalReadout
import TiltedIsing.Impl.Transfer.LastModeMovingActiveChartHistory
import Mathlib.Tactic

/-! # Terminal evaluation of the physical sampled retained factorization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the physical stopped moment on the retained factorization
of the sampled prefix, keeping its actual vacuum factor. The terminal
covariance and retained field map undo the last field change on exactly
the modes of the same stop (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sampledCausalGridMoment_eq_terminal_of_retainedFactorization
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (ω : Fin S.discarded → Fin 2)
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν))
    (hplateau : ∀ ν, adaptedInfraredCutoff D (S.J + 1) (S.q ν) = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (X Y : Algebra d) (L : ℂ) :
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    (∀ k, 0 < R.Z k) →
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let J := S.J + 1
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D J (q i) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let t j := Real.sqrt (R.Z j / R.Z (j + 1))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := (t j : ℂ) • LinearMap.id
    let kinetic : ℕ → Algebra d
      | 0 => 0
      | j + 1 => bilinearForm d (Matrix.diagonal fun i =>
          if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
          else -((R.z (j + 1) : ℂ) / (1 + (R.z (j + 1) : ℂ))) *
            linearDispersion D.shell (grid i).1 (q i))
    let finite := witnessUnnormalizedShellHistory cov (fun _ => LinearMap.id) f kinetic X J
    project finite = Complex.exp L • project Y →
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let select := (grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _)) ∘
      Fin.natAdd S.discarded
    let r := Real.sqrt (T.scale : ℝ)
    let a := (t S.J : ℂ)⁻¹
    let Z := (R.Z S.J : ℂ)
    let q₀ i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let L₀ i := linearDispersion D.shell (ω i) (q₀ i)
    let c i := Z * ((adaptedInfraredCutoff D J (q₀ i) : ℂ) /
      (Z * L₀ i + (localDispersion D.shell (ω i) (q₀ i) - L₀ i)))
    let discarded := Finset.univ.filter (fun i => c i ≠ 0)
    let e : Fin discarded.card ↪ Fin S.discarded :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩
    let E := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
    let k := discarded.card + 2
    let Y' := ExteriorAlgebra.map ((a • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)).comp
      ((diracScalarGeneratorMap (r : ℂ) id id).comp (lastModeGridRestriction E))) Y
    lastModeCausalGridMoment D Γ θ grid R.Z (fun j => R.z (j + 1)) t S.J (Finset.univ.image e₀) select r X =
      Complex.exp L • finiteVolumeShellMoment (Matrix.diagonal (fun i => c (e i) / (T.scale : ℂ)))
        (lastModeGridRestriction (Fin.castAdd 2 : Fin discarded.card → Fin k))
        (lastModeGridRestriction (Fin.natAdd discarded.card : Fin 2 → Fin k)) Y' := by
  intro R hZ Γ θ τ q J active project g cov t f kinetic finite hfinite
    e₀ select r a Z q₀ L₀ c discarded e E k Y'
  let ψ := (r : ℂ) • lastModeGridRestriction select
  let ψ' := ψ.comp (a • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
  let v i := if i ∈ Finset.univ.image e₀ then
      let L := linearDispersion D.shell (grid i).1 (q i)
      Z * ((adaptedInfraredCutoff D J (q i) : ℂ) /
        (Z * L + (localDispersion D.shell (grid i).1 (q i) - L)))
    else 0
  obtain ⟨hv, hψ, hterm⟩ := S.terminalMoment_eq_boundedReadout_of_cutoffPlateau
    D Z a ω hq hplateau grid Y
  change ψ.comp (finiteVolumeActiveModeProjection active) = ψ at hψ
  have hψ' : ψ'.comp (finiteVolumeActiveModeProjection active) = ψ' := by
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, ψ', LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      using congrArg (a • ·) (LinearMap.congr_fun hψ x)
  let v' i := a ^ 2 * v i
  have hv' (i : Fin d) (hi : i ∉ active) : v' i = 0 := by
    have hvi : v i = 0 := hv i hi
    change a ^ 2 * v i = 0
    rw [hvi, mul_zero]
  have hproject : project finite = project (Complex.exp L • Y) := by
    rw [map_smul, hfinite]
  have he := lastMode_selectedShellHistory_eq_of_activeChartReadouts
    (fun _ => active) (fun _ => v') (fun _ => 1) v' ψ' (fun _ => 0) (fun _ => 0)
    finite (Complex.exp L • Y) 0
    (fun j hj => (Nat.not_lt_zero j hj).elim) (fun j hj => (Nat.not_lt_zero j hj).elim)
    hv' hψ' (fun j hj => (Nat.not_lt_zero j hj).elim) (fun j hj => (Nat.not_lt_zero j hj).elim)
    (fun j hj => (Nat.not_lt_zero j hj).elim) hproject
  have hscalar :
      finiteVolumeShellMoment (Matrix.diagonal v') LinearMap.id ψ' finite =
        Complex.exp L • finiteVolumeShellMoment (Matrix.diagonal v') LinearMap.id ψ' Y := by
    simpa only [witnessUnnormalizedShellHistory, finiteVolumeShellMoment, map_smul] using he
  have hdiag : Matrix.diagonal v' = a ^ 2 • Matrix.diagonal v := by rw [← Matrix.diagonal_smul]; rfl
  rw [hdiag] at hscalar
  refine (lastMode_sampledCausalGridMoment_eq_outputRescaled D H Γ θ grid S.J
    (Finset.univ.image e₀) select r X hZ).trans (hscalar.trans ?_)
  apply congrArg (Complex.exp L • ·)
  dsimp only [Y']
  rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact hterm

end TiltedIsing.Impl.Transfer
