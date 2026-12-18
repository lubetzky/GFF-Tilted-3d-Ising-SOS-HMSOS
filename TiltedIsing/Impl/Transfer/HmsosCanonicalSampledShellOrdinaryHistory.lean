-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalIncoming
public import TiltedIsing.Impl.Transfer.LastModeMovingSampledHistory
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
import Mathlib.Tactic

/-! # The ordinary incoming chart is the sampled connected action -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
private noncomputable def sampledOrdinaryChartReadout
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ) :
    FiniteVolumeJetChart Γ →L[ℂ] Algebra d :=
  (monomialBasis d).equivFun.symm.toLinearMap.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun U => finiteVolumeJetChartCoefficientCLM Γ κ ρ s p
    (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
    (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
    (fun a => finiteVolumeBBFGridField Γ grid a.1 a.2)
    (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) LinearMap.id U)

set_option backward.isDefEq.respectTransparency false in
private theorem sampledOrdinaryChartReadout_apply
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (Z : FiniteVolumeJetChart Γ) :
    sampledOrdinaryChartReadout Γ p τ grid κ ρ s Z =
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s Z := by
  classical
  apply (monomialBasis d).equivFun.injective
  unfold sampledOrdinaryChartReadout
  rw [ContinuousLinearMap.comp_apply]
  change (monomialBasis d).equivFun ((monomialBasis d).equivFun.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  funext U
  rw [ContinuousLinearMap.pi_apply, finiteVolumeJetChartCoefficientCLM_apply,
    ExteriorAlgebra.map_id, AlgHom.id_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem sampledOrdinary_logOrder_eq_projected
    {d : ℕ} (G : HmsosCanonicalSampledShells d) (j r : ℕ)
    (U X : Algebra d) (hnext : G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (he : ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
      (U + bilinearForm d (G.kinetic j)) =
        ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j)) X) :
    G.logOrder j U r = ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active (j + 1)))
      (finiteVolumeBBFGridLogCoefficient (Matrix.diagonal (G.eigenvalue j))
        (G.fieldScale j • LinearMap.id) X r) := by
  let U' := X - bilinearForm d (G.kinetic j)
  have hU' : U' + bilinearForm d (G.kinetic j) = X := sub_add_cancel _ _
  rw [G.logOrder_eq_of_activeInput j r U U' hnext hcov (by rw [hU']; exact he)]
  unfold HmsosCanonicalSampledShells.logOrder finiteVolumeBBFGridLogCoefficient
  rw [hU', firstSourceOrdinaryLogCoefficient_map]
  congr 1
  ext k
  rw [firstSourceExternalMomentSeries_map]
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ContinuousLinearMap.coe_coe]
  congr 1
  exact (G.expectation_project j hnext hcov (X ^ k)).symm.trans
    (projectedShellMoment_eq_of_subset _ _ hnext _ hcov _ (X ^ k)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary chart history on the normalization's sampled grid
represents the incoming connected action at every shell. The same
chart and signed vacuum give absolute summability of the zero-source
logarithm. The shift vanishes on the retained fields, and the
kinetic correction is read before each connected expansion
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem HmsosCanonicalSampledShells.ordinaryHistory_of_chartOrders
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (base : Algebra d) (J : ℕ)
    (g : SourceRGNormalizedShells) (κ ρ : ℝ) (s cΓ : ℕ → ℝ)
    (hρ : 0 < ρ) (hs : ∀ j, 0 < s j) (hcΓ : ∀ j, 0 < cΓ j)
    (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ : ℕ → ℂ) (ht : ∀ j, (G.fieldScale j) ^ 2 = (ζ j)⁻¹)
    (A shift : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ)
    (hnext : ∀ j < J, G.active (j + 1) ⊆ G.active j)
    (hcov : ∀ j < J, ∀ i, i ∉ G.active j → G.eigenvalue j i = 0)
    (hU₀ : WitnessGridChartBalanced U₀) (hA : ∀ j < J, WitnessGridChartBalanced (A j))
    (hshift : ∀ j < J, WitnessGridChartBalanced (shift j)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    ∀ hτ : ∀ w z, ‖τ w z‖ = 1,
    let read j := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
    let U := lastModeSampledChartHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A shift U₀
    let order j r := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j) r
    let unproj j r := finiteVolumeBBFGridLogCoefficient (Matrix.diagonal (G.eigenvalue j))
      (G.fieldScale j • LinearMap.id) (read j (U j + A j)) r
    (∀ j < J, ∀ i, G.eigenvalue j i = g j (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i))) →
    (∀ j < J, Summable fun r => ‖order j r‖) →
    (∀ j < J, Summable fun r => ‖grassmannScalarPart d (unproj j r)‖) →
    (∀ j < J, E (j + 1) (read (j + 1) (shift j)) = 0) →
    (∀ j < J, E j (bilinearForm d (G.kinetic j)) = E j (read j (A j))) →
    E 0 base = E 0 (read 0 U₀) →
    (∀ j < J, WitnessGridChartBalanced (U j + A j) ∧
      E j (G.action base j + bilinearForm d (G.kinetic j)) = E j (read j (U j + A j)) ∧
      (Summable fun r => ‖G.logOrder j (G.action base j) r‖) ∧
      G.shellLog base j = ∑' r, grassmannScalarPart d (unproj j r)) ∧
    E J (G.action base J) = E J (read J (U J)) := by
  classical
  intro τ hτ read E U order unproj hg horder hvac hzero hcorr hinit
  have hbal (j : ℕ) (hj : j ≤ J) : WitnessGridChartBalanced (U j) := by
    induction j with
    | zero => exact hU₀
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      have hraw := witnessGridChart_step_balanced Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j)
        (ζ j) (U j + A j) ((ih hj'.le).add (hA j hj')) (horder j hj').of_norm
      exact (witnessGridChart_alternating_balanced Γ τ hτ κ ρ (s j / 2) hρ
        (half_pos (hs j)) _ hraw).add (hshift j hj')
  let I (j : ℕ) := E j (G.action base j) = E j (read j (U j))
  have hone : grassmannScalarPart d (1 : Algebra d) = 1 := by
    rw [grassmannScalarPart_eq_augmentation]
    exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
  have hStep (j : ℕ) (hj : j < J) (hin : I j) :
      (E j (G.action base j + bilinearForm d (G.kinetic j)) = E j (read j (U j + A j))) ∧
      (Summable fun r => ‖G.logOrder j (G.action base j) r‖) ∧
      G.shellLog base j = (∑' r, grassmannScalarPart d (unproj j r)) ∧ I (j + 1) := by
    have hIn : E j (G.action base j + bilinearForm d (G.kinetic j)) = E j (read j (U j + A j)) := by
      rw [map_add, hin, hcorr j hj]
      rw [show read j (U j + A j) = read j (U j) + read j (A j) from
        finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ (s j) _ _, map_add]
    let readCLM := sampledOrdinaryChartReadout Γ p τ grid κ ρ (s (j + 1))
    let f := (E (j + 1)).toLinearMap.toContinuousLinearMap.comp readCLM
    let v (r : ℕ) := grassmannScalarPart d (unproj j r)
    let L (r : ℕ) := G.logOrder j (G.action base j) r
    have hL (r : ℕ) : L r = f (order j r) + v r • 1 := by
      have h := sampledOrdinary_logOrder_eq_projected G j r (G.action base j)
        (read j (U j + A j)) (hnext j hj) (hcov j hj) hIn
      change L r = E (j + 1) (unproj j r) at h
      have hraw := finiteVolumeBBFGridLogCoefficient_eq_chart_add_vacuum Γ p θ hθ (g j) grid site
        κ ρ (s j) (cΓ j) hρ (hs j) (hcΓ j) (ζ j) (G.fieldScale j) (ht j) (U j + A j)
        ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j) hρ (hs j) _).mp
          ((hbal j hj.le).add (hA j hj))) r
      have hCov : finiteVolumeBBFGridCovariance Γ τ grid (g j) = Matrix.diagonal (G.eigenvalue j) := by
        unfold finiteVolumeBBFGridCovariance
        exact congrArg Matrix.diagonal (funext (hg j hj)).symm
      dsimp only at hraw
      rw [hCov] at hraw
      change unproj j r = finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j / 2) (order j r) +
        v r • 1 at hraw
      rw [h, hraw, map_add, map_smul, map_one, ← hhalf j]
      simp only [f, readCLM, ContinuousLinearMap.comp_apply, sampledOrdinaryChartReadout_apply]
      rfl
    let scalar : ℂ →L[ℂ] Algebra d := (Algebra.linearMap ℂ (Algebra d)).toContinuousLinearMap
    have hScalar (z : ℂ) : scalar z = z • 1 := Algebra.algebraMap_eq_smul_one z
    have hL' (r : ℕ) : L r = f (order j r) + scalar (v r) := by rw [hL, hScalar]
    have hf : Summable (fun r => ‖f (order j r)‖) :=
      ((horder j hj).mul_left ‖f‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun r => f.le_opNorm _
    have hvs : Summable (fun r => ‖scalar (v r)‖) :=
      ((hvac j hj).mul_left ‖scalar‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun r => scalar.le_opNorm _
    have hsum : Summable (fun r => ‖L r‖) := (hf.add hvs).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun r => by rw [hL']; exact norm_add_le _ _)
    have htotal : (∑' r, L r) = f (∑' r, order j r) + (∑' r, v r) • 1 := by
      simp_rw [hL']
      rw [hf.of_norm.tsum_add hvs.of_norm, ← f.map_tsum (horder j hj).of_norm,
        ← scalar.map_tsum (hvac j hj).of_norm, hScalar]
    have hfread : f (∑' r, order j r) = E (j + 1) (read (j + 1) (∑' r, order j r)) := by
      simp only [f, readCLM, read, ContinuousLinearMap.comp_apply, sampledOrdinaryChartReadout_apply]
      rfl
    have hfv : grassmannScalarPart d (f (∑' r, order j r)) = 0 := by
      rw [hfread, grassmannScalarPart_exteriorMap]
      exact finiteVolumeJetRowPolynomial_scalar_zero Γ _ _ _ _ _ _
    have hV : G.shellLog base j = ∑' r, v r := by
      change grassmannScalarPart d (∑' r, L r) = _
      rw [htotal, map_add, hfv, zero_add, map_smul, hone, smul_eq_mul, mul_one]
    refine ⟨hIn, hsum, hV, ?_⟩
    have hAction : G.action base (j + 1) = E (j + 1) (read (j + 1) (∑' r, order j r)) := by
      change (∑' r, L r) - G.shellLog base j • 1 = _
      rw [hV, htotal, add_sub_cancel_right, hfread]
    let raw := ∑' r, order j r
    let alt := witnessGridChartAlternating Γ τ hτ κ ρ (s j / 2) hρ (half_pos (hs j)) raw
    have hAlt : read (j + 1) alt = read (j + 1) raw := by
      dsimp only [read]
      rw [hhalf j]
      exact witnessGridChartAlternating_polynomial_eq Γ p θ hθ grid κ ρ (s j / 2) hρ
        (half_pos (hs j)) raw ((witnessGridChartBalanced_iff_decode Γ κ ρ (s j / 2)
          hρ (half_pos (hs j)) raw).mp (witnessGridChart_step_balanced Γ d τ (g j) κ ρ (s j)
            (cΓ j) hρ (hs j) (ζ j) (U j + A j) ((hbal j hj.le).add (hA j hj))
              (horder j hj).of_norm)) hτ
    change E (j + 1) (G.action base (j + 1)) = E (j + 1) (read (j + 1) (alt + shift j))
    rw [hAction, show read (j + 1) (alt + shift j) =
      read (j + 1) alt + read (j + 1) (shift j) from
        finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ (s (j + 1)) _ _,
      map_add, hzero j hj, add_zero, hAlt]
    change (ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active (j + 1))))
      ((ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active (j + 1)))) (read (j + 1) raw)) = _
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)]
  have hI (j : ℕ) (hj : j ≤ J) : I j := by
    induction j with
    | zero => exact hinit
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      exact (hStep j hj' (ih hj'.le)).2.2.2
  refine ⟨?_, hI J le_rfl⟩
  intro j hj
  obtain ⟨hh, hl, hv, _⟩ := hStep j hj (hI j hj.le)
  exact ⟨(hbal j hj.le).add (hA j hj), hh, hl, hv⟩

end TiltedIsing.Impl.Transfer

end
