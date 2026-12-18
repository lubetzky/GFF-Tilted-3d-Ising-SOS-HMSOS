-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedKinetic
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialGrid
import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridFields

/-! # Moving spatial fields on the grid with both selected pairs retained -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge

private theorem lastMode_orderedSpatialGridMap
    {T : RGTorusShape} {y : Fin 3 → ℂ} {n m d : ℕ}
    (rB rW : ℝ) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (E : Fin (m + 2) ↪ Fin d)
    (slow : Fin (m + 2) ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (perm : Equiv.Perm (Fin (m + 2))) (t : ℂ) (ht : t ≠ 0)
    (hE : ∀ i, torusFirstStepCharacterModeIndex T (grid (E i)).2⁻¹ = slow (perm.symm i)) :
    (t • lastModeGridRestriction E).comp (lastModeSpatialGridMap y rB rW out grid p) =
      (lastModeMovingFieldChange T perm t ht).toLinearMap.comp
        (witnessSpatialOutputToEmbedding y rB rW slow out) := by
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro j
  let B := torusFirstStepGeneratorColorEquiv (m + 2)
  let A := torusFirstStepGeneratorColorEquiv d
  let f := lastModeFourierNormalization T
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
  let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let site := torusFirstStepModeQuotientEquiv T (out j).1
  let a := (N : ℂ)⁻¹ * (rB : ℂ)⁻¹
  let b := (Fintype.card (HexCoord ⧸ Γ) : ℂ) *
    (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)
  let v := ∑ ν : Fin 2, finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
    (if (out j).2 then jetWhiteLabel ν else jetBlackLabel ν) JetMultiIndex.zero site
  let X := witnessSpatialOutputToEmbedding y rB rW slow out (Pi.single j 1)
  let Xall := witnessSpatialOutputToEmbedding y rB rW (Function.Embedding.refl (Fin N)) out (Pi.single j 1)
  have hX : B X = ((torusFirstStepGeneratorColorEquiv N Xall).1 ∘ slow,
      (torusFirstStepGeneratorColorEquiv N Xall).2 ∘ slow) := by
    simp only [X, Xall, B, witnessSpatialOutputToEmbedding, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rfl
  have hgrid :
      A (lastModeSpatialGridMap y rB rW out grid p ((Pi.basisFun ℂ (Fin (2 * n))) j)) =
        ((f * a) • (A v).2, (f⁻¹ * b) • (A v).1) := by
    simp only [lastModeSpatialGridMap, LinearMap.comp_apply, Module.Basis.constr_basis,
      LinearEquiv.coe_coe]
    change A (A.symm _) = _
    rw [A.apply_symm_apply]
    rfl
  have hfield :
      B (lastModeMovingFieldChange T perm t ht X) =
        ((f * t) • (B X).1 ∘ perm.symm, (t / f) • (B X).2 ∘ perm.symm) := by
    simp only [B, f, lastModeMovingFieldChange, lastMode_generatorChange,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply,
      torusFirstStepFunctionReindex, torusFirstStepScalarFunctionEquiv, LinearEquiv.coe_mk]
    rfl
  apply B.injective
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, LinearEquiv.coe_coe]
  rw [lastModeGridRestriction_colourCoords E,
    show torusFirstStepGeneratorColorEquiv d = A from rfl, hgrid, Pi.basisFun_apply]
  change _ = B (lastModeMovingFieldChange T perm t ht X)
  rw [hfield, hX]
  apply Prod.ext <;> funext i
  · have hi := congrArg Prod.fst
      (witnessEndpoint_shellGrid_siteFields_eq_spatialOutput y rB rW out grid p j (E i))
    change (torusFirstStepGeneratorColorEquiv N Xall).1
        (torusFirstStepCharacterModeIndex T (grid (E i)).2⁻¹) = a * (A v).2 (E i) at hi
    rw [hE i] at hi
    simp only [Prod.smul_fst, Function.comp_apply, Pi.smul_apply, smul_eq_mul, hi]
    ring
  · have hi := congrArg Prod.snd
      (witnessEndpoint_shellGrid_siteFields_eq_spatialOutput y rB rW out grid p j (E i))
    change (torusFirstStepGeneratorColorEquiv N Xall).2
        (torusFirstStepCharacterModeIndex T (grid (E i)).2⁻¹) = b * (A v).1 (E i) at hi
    rw [hE i] at hi
    simp only [Prod.smul_snd, Function.comp_apply, Pi.smul_apply, smul_eq_mul, hi, div_eq_mul_inv]
    ring

/-- In the full stopping order, the shifted-grid spatial map gives
exactly the stopped Fourier substitution on the actual ultraviolet
fields. This includes the selected momenta and both colour scalings
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.orderedSpatialOutput_eq_grid
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {n d : ℕ} (rB rW : ℝ)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2) (X : Algebra n) :
    let slow := witnessMovingRetainedEmbedding T y (sourceFastSetup S.family S.member)
    let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
    let E := (S.terminalGridEmbedding ω (Function.Embedding.refl _)).trans grid.symm.toEmbedding
    ExteriorAlgebra.map (lastModeMovingFieldChange T perm S.scale S.scale_ne).toLinearMap
      (lastModeCarrierCast h
        (ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW slow out) X)) =
      ExteriorAlgebra.map (S.scale • lastModeGridRestriction E)
        (ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p) X) := by
  intro slow h perm E
  have hE (i : Fin (S.discarded + 2)) :
      torusFirstStepCharacterModeIndex T (grid (E i)).2⁻¹ = (S.order i).val := by
    change torusFirstStepCharacterModeIndex T (grid (grid.symm _)).2⁻¹ = _
    rw [grid.apply_symm_apply]
    refine Fin.addCases (fun j => ?_) (fun ν => ?_) i
    · rw [S.terminalGridEmbedding_castAdd]
      simp [LastModeMovingCoordinates.discardedGridEmbedding]
    · rw [S.terminalGridEmbedding_natAdd, inv_inv, Equiv.apply_symm_apply]
  have hcast {a b : ℕ} (hab : a = b)
      (s : Fin a ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
      lastModeCarrierCast hab
        (ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW s out) X) =
        ExteriorAlgebra.map
          (witnessSpatialOutputToEmbedding y rB rW ((finCongr hab).symm.toEmbedding.trans s) out) X := by
    subst b
    rfl
  rw [hcast, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rw [lastMode_orderedSpatialGridMap rB rW out grid p E _ perm S.scale S.scale_ne]
  intro i
  rw [hE]
  change (S.order i).val =
    ((Fintype.equivFin _).symm ((finCongr h).symm (perm.symm i))).val
  simp [perm]

end TiltedIsing.Impl.Transfer
