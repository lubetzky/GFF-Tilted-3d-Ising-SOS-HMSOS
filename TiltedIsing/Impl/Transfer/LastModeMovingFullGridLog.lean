-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingFullSpatialGrid
public import TiltedIsing.Impl.Transfer.LastModeMovingFullMoment
import all TiltedIsing.Impl.Transfer.LastModeMovingFullMoment
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-! # The compensated ultraviolet grid exponential in the actual stopping order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

private theorem lastMode_scaledGridRestriction_diagonal {n d : ℕ}
    (E : Fin n ↪ Fin d) (t : ℂ) (a : Fin d → ℂ) :
    ExteriorAlgebra.map (t • lastModeGridRestriction E) (bilinearForm d (Matrix.diagonal a)) =
      bilinearForm n (Matrix.diagonal fun i => t ^ 2 * a (E i)) := by
  have h : t • lastModeGridRestriction E =
      (t • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)).comp
        (lastModeGridRestriction E) := by
    rw [LinearMap.smul_comp, LinearMap.id_comp]
  rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    lastModeGridRestriction_diagonal E E.injective a]
  have hdiag (b : Fin n → ℂ) : bilinearForm n (Matrix.diagonal b) = ∑ i, b i • pair i i := by
    classical
    simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
  rw [hdiag, hdiag, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ExteriorAlgebra.map (t • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n))
    (a (E i) • (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) =
      (t ^ 2 * a (E i)) • _
  simp only [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, LinearMap.smul_apply,
    LinearMap.id_apply, smul_mul_smul, smul_smul, pow_two, mul_comm (a (E i))]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The compensated first polynomial, with all positive-cutoff modes in
the actual stopping order, is the restriction of the full shifted-grid
ultraviolet exponential with its vacuum scalar restored. Coordinate
summability is the analytic input (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.orderedFirstPolynomial_eq_gridLog_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} {hT : T ∈ D.tori} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
    (cut : TorusFirstStepCutoff) (c : ℝ) (hc : c ≠ 0) {n d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2)
    (hplateau : ∀ k, physicalDispersionCutoff (sourceFastSetup S.family S.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k = 1) :
    let P := sourceFastSetup S.family S.member
    let V := witnessSpatialInteraction D β ξ hT cut y c out
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let moment := firstSourceExternalMomentSeries (externalCovarianceFunctional C) V
    (∀ U, Summable (fun j => ‖(monomialBasis n).coord U
      (firstSourceOrdinaryLogCoefficient moment j)‖)) →
    let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
    let e := lastModeMovingFieldChange T perm S.scale S.scale_ne
    let E := (S.terminalGridEmbedding ω (Function.Embedding.refl _)).trans grid.symm.toEmbedding
    let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
      (c * Real.sqrt cut.cutoff.d.1) out grid p
    let a (i : Fin d) :=
      witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let W := ∑' j, firstSourceOrdinaryLogCoefficient moment j
    let C₀ := grassmannScalarPart n W
    let jet j := witnessMovingCompensatingJet P (S.momentum j)
    ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
      (S.firstPolynomial D β ξ hT cut.cutoff.weights F 0 * bilinearExp _ (movingSlowJetKernel jet))) =
      Complex.exp C₀ • ExteriorAlgebra.map (S.scale • lastModeGridRestriction E)
        (NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) +
          bilinearForm d (Matrix.diagonal a))) := by
  intro P V C moment hsum h perm e E φ a W C₀ jet
  let proj := ExteriorAlgebra.map (S.scale • lastModeGridRestriction E)
  let L := proj.comp (ExteriorAlgebra.map φ)
  let B := bilinearForm d (Matrix.diagonal a)
  let B' := bilinearForm (S.discarded + 2) (Matrix.diagonal fun i => S.scale ^ 2 * a (E i))
  have hmap {m k : ℕ} (G : Algebra m →ₐ[ℂ] Algebra k) (v : Algebra m) :
      G (NormedSpace.exp v) = NormedSpace.exp (G v) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) G G.toLinearMap.continuous_of_finiteDimensional v
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top v 0)
  have hfirst := S.firstPolynomial_atZero_eq_spatial (β := β) (ξ := ξ) (hT := hT) F cut c hc out hplateau
  have hW := (firstSourceGaussian_exp_log_of_coordinates C V hsum).symm
  change externalCovarianceFunctional C (NormedSpace.exp V) = NormedSpace.exp W at hW
  rw [hW] at hfirst
  rw [map_mul, map_mul, hfirst,
    S.orderedSpatialOutput_eq_grid (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1)
      out grid p ω]
  change L (NormedSpace.exp W) * ExteriorAlgebra.map e.toLinearMap
    (lastModeCarrierCast h (bilinearExp _ (movingSlowJetKernel jet))) =
    Complex.exp C₀ • proj (NormedSpace.exp (ExteriorAlgebra.map φ (W - C₀ • 1) + B))
  have hjet : ExteriorAlgebra.map e.toLinearMap
      (lastModeCarrierCast h (bilinearExp _ (movingSlowJetKernel jet))) =
      bilinearExp _ (Matrix.diagonal fun i => S.scale ^ 2 * a (E i)) := by
    let b := lastModeFourierNormalization T
    have hb : b ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    have hscale : (b * S.scale) * (S.scale / b) = S.scale ^ 2 := by field_simp
    change ExteriorAlgebra.map e.toLinearMap (lastModeCarrierCast h
      (bilinearExp _ (Matrix.diagonal jet))) = _
    rw [lastMode_cast_diagonalExp, lastMode_map_diagonalExp e perm _ _
      (lastModeMovingFieldChange_spec T perm S.scale S.scale_ne), hscale]
    congr 2
    funext i
    have hi : (Fintype.equivFin _).symm ((finCongr h).symm (perm.symm i)) = S.order i := by
      simp [perm]
    change S.scale ^ 2 * witnessMovingCompensatingJet P
      (torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm
        ((Fintype.equivFin _).symm ((finCongr h).symm (perm.symm i))).val)) = _
    rw [hi]
    have he : ((torusFirstStepCharacterModeIndex T).symm (S.order i).val) = (grid (E i)).2⁻¹ := by
      change _ = (grid (grid.symm _)).2⁻¹
      rw [grid.apply_symm_apply]
      refine Fin.addCases (fun j => ?_) (fun ν => ?_) i
      · rw [S.terminalGridEmbedding_castAdd]
        simp [LastModeMovingCoordinates.discardedGridEmbedding]
      · rw [S.terminalGridEmbedding_natAdd, inv_inv]
    rw [he]
  let U := L (W - C₀ • 1)
  have hLW : L W = C₀ • 1 + U := by
    simp only [U, map_sub, map_smul, map_one]
    abel
  have hscalar : NormedSpace.exp (C₀ • (1 : Algebra (S.discarded + 2))) =
      algebraMap ℂ (Algebra (S.discarded + 2)) (Complex.exp C₀) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]
  have hcomm : Commute (C₀ • (1 : Algebra (S.discarded + 2))) U := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  have hprojB : proj B = B' := lastMode_scaledGridRestriction_diagonal E S.scale a
  let +nondep : NormedAlgebra ℚ (Algebra (S.discarded + 2)) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [hjet, hmap L, hmap proj, hLW, map_add, hprojB,
    NormedSpace.exp_add_of_commute hcomm, hscalar, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_mul_assoc]
  change Complex.exp C₀ • (NormedSpace.exp U * bilinearExp _ _) =
    Complex.exp C₀ • NormedSpace.exp (U + B')
  rw [NormedSpace.exp_add_of_commute (bilinearForm_commute _ U).symm,
    bipartiteBilinearExp_eq_nilpotent_exp,
    lastMode_exp_eq_nilpotent B' ⟨_, bilinearForm_pow_eq_zero _⟩]

end TiltedIsing.Impl.Transfer
