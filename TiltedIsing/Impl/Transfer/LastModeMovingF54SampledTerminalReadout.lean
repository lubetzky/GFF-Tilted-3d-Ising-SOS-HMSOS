-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTerminalGrid
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedMoment
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import Mathlib.Tactic

/-! # Exact terminal Gaussian in the outgoing sampled coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Grassmann Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- The outgoing sampled prefix uses the actual discarded covariance
and selected pair from the physical stop. Undoing the outgoing field
change and rescaling by `√N` gives exactly the bounded terminal carrier.
Its covariance is the physical stopped covariance divided by `N`,
and its input has the field change bounded in
`lastMode_sampledTerminalFieldScale_le_of_matchedFamily`
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.terminalMoment_eq_boundedReadout_of_cutoffPlateau
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (Z a : ℂ) (ω : Fin S.discarded → Fin 2)
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν))
    (hplateau : ∀ ν, adaptedInfraredCutoff D (S.J + 1) (S.q ν) = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D (S.J + 1) (q i) ≠ 0)
    let eigen (ν : Fin 2) (k : ℝ × ℝ) :=
      Z * ((adaptedInfraredCutoff D (S.J + 1) k : ℂ) /
        (Z * linearDispersion D.shell ν k + (localDispersion D.shell ν k - linearDispersion D.shell ν k)))
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let q₀ i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let g i := eigen (ω i) (q₀ i)
    let v i := if i ∈ Finset.univ.image e₀ then eigen (grid i).1 (q i) else 0
    let discarded := Finset.univ.filter (fun i => g i ≠ 0)
    let e : Fin discarded.card ↪ Fin S.discarded :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩
    let E := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
    let k := discarded.card + 2
    let r := (Real.sqrt (T.scale : ℝ) : ℂ)
    let select := (grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _)) ∘
      Fin.natAdd S.discarded
    let Y := ExteriorAlgebra.map
      ((diracScalarGeneratorMap r id id).comp (lastModeGridRestriction E)) X
    let ψ := r • lastModeGridRestriction select
    (∀ i, i ∉ active → v i = 0) ∧
    ψ.comp (finiteVolumeActiveModeProjection active) = ψ ∧
    finiteVolumeShellMoment (a ^ 2 • Matrix.diagonal v) LinearMap.id
        (ψ.comp (a • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))) X =
      finiteVolumeShellMoment (Matrix.diagonal (fun i => g (e i) / (T.scale : ℂ)))
        (lastModeGridRestriction (Fin.castAdd 2 : Fin discarded.card → Fin k))
        (lastModeGridRestriction (Fin.natAdd discarded.card : Fin 2 → Fin k))
        (ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)) Y) := by
  intro Γ τ q active eigen e₀ q₀ g v discarded e E k r select Y ψ
  obtain ⟨hactive, hsupp, hmem, hdiag, hselect, _⟩ :=
    S.terminalRestriction_of_cutoffPlateau D Z ω hq hplateau grid
  have hselect' : E ∘ Fin.natAdd discarded.card = select := hselect
  have hψ : ψ.comp (finiteVolumeActiveModeProjection active) = ψ := by
    dsimp only [ψ]
    rw [LinearMap.smul_comp, gridRestriction_comp_active]
    intro j
    rw [← hselect']
    exact hmem (Fin.natAdd discarded.card j)
  refine ⟨hactive, hψ, ?_⟩
  have hsupp' (i : Fin d) (hi : i ∉ Set.range (E ∘ Fin.castAdd 2)) : a ^ 2 * v i = 0 := by
    have h : v i = 0 := hsupp i hi
    rw [h, mul_zero]
  have hr : r ^ 2 = (T.scale : ℂ) := by
    change (↑(Real.sqrt (T.scale : ℝ)) : ℂ) ^ 2 = (T.scale : ℂ)
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  have hN : (T.scale : ℂ) ≠ 0 := by exact_mod_cast T.scale.ne_zero
  have hscale (i : Fin discarded.card) :
      (r * a) ^ 2 * (g (e i) / (T.scale : ℂ)) = a ^ 2 * v (E (Fin.castAdd 2 i)) := by
    have h : v (E (Fin.castAdd 2 i)) = g (e i) := hdiag i
    rw [h, mul_pow, hr, mul_comm (T.scale : ℂ), mul_assoc, mul_div_cancel₀ _ hN]
  have hcov : a ^ 2 • Matrix.diagonal v = Matrix.diagonal (fun i => a ^ 2 * v i) := by
    rw [← Matrix.diagonal_smul]
    rfl
  have hfield : ψ.comp
      (a • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) =
      (r * a) • lastModeGridRestriction (E ∘ Fin.natAdd discarded.card) := by
    dsimp only [ψ]
    rw [hselect']
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul,
      mul_comm a r]
  have hmap : (a • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)).comp
      ((diracScalarGeneratorMap r id id).comp (lastModeGridRestriction E)) =
      (diracScalarGeneratorMap (r * a) id id).comp (lastModeGridRestriction E) := by
    apply LinearMap.ext
    intro x
    change a • (r • gaussianGeneratorMap id id (lastModeGridRestriction E x)) =
      (r * a) • gaussianGeneratorMap id id (lastModeGridRestriction E x)
    rw [smul_smul, mul_comm a r]
  rw [hcov, hfield, lastMode_terminalSelectedMoment_rescale E _ hsupp' (r * a) _ hscale]
  dsimp only [Y]
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hmap]

/-- Terminal Gaussian readout specialized to the matched-dispersion normalization. -/
theorem LastModeMovingCoordinates.sampledTerminalMoment_eq_boundedReadout
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hq : ∀ ν, S.q ν = physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν))
    (hplateau : ∀ ν, adaptedInfraredCutoff M.infrared (S.J + 1) (S.q ν) = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (X : Algebra d) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := M.infrared
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D (S.J + 1) (q i) ≠ 0)
    let Z := (M.bulk.referenceNormalization S.J : ℂ)
    let eigen (ν : Fin 2) (k : ℝ × ℝ) :=
      Z * ((adaptedInfraredCutoff D (S.J + 1) k : ℂ) /
        (Z * linearDispersion D.shell ν k + (localDispersion D.shell ν k - linearDispersion D.shell ν k)))
    let e₀ := grid.symm ∘ S.discardedGridEmbedding ω
    let q₀ i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    let g i := eigen (ω i) (q₀ i)
    let v i := if i ∈ Finset.univ.image e₀ then eigen (grid i).1 (q i) else 0
    let discarded := Finset.univ.filter (fun i => g i ≠ 0)
    let e : Fin discarded.card ↪ Fin S.discarded :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe discarded)).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩
    let E := (S.terminalGridEmbedding ω e).trans grid.symm.toEmbedding
    let k := discarded.card + 2
    let r := (Real.sqrt (T.scale : ℝ) : ℂ)
    let a := (M.torusHistory.fieldScale S.J)⁻¹
    let select := (grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _)) ∘
      Fin.natAdd S.discarded
    let Y := ExteriorAlgebra.map
      ((diracScalarGeneratorMap r id id).comp (lastModeGridRestriction E)) X
    let ψ := r • lastModeGridRestriction select
    (∀ i, i ∉ active → v i = 0) ∧
    ψ.comp (finiteVolumeActiveModeProjection active) = ψ ∧
    finiteVolumeShellMoment (a ^ 2 • Matrix.diagonal v) LinearMap.id
        (ψ.comp (a • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))) X =
      finiteVolumeShellMoment (Matrix.diagonal (fun i => g (e i) / (T.scale : ℂ)))
        (lastModeGridRestriction (Fin.castAdd 2 : Fin discarded.card → Fin k))
        (lastModeGridRestriction (Fin.natAdd discarded.card : Fin 2 → Fin k))
        (ExteriorAlgebra.map (a • (LinearMap.id : GeneratorSpace k →ₗ[ℂ] GeneratorSpace k)) Y) :=
  S.terminalMoment_eq_boundedReadout_of_cutoffPlateau M.infrared (M.bulk.referenceNormalization S.J : ℂ)
    (M.torusHistory.fieldScale S.J)⁻¹ ω hq hplateau grid X

end TiltedIsing.Impl.Transfer
