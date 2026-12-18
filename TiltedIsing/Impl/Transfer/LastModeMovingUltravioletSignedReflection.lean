-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletDualShell
import Mathlib.Tactic

/-! # The signed spatial readout on the reflected ultraviolet grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped ComplexConjugate FirstSourceGaussianBanach

/-- A sign in the reflected black radius gives the positive dual map
on the actual spatial substitution. This is a signed change of
external field coordinates, with the same modulus for every radius
and the same positions for every output (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeSpatialGridMap_signedReflection
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ)
    (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    (rB rW : ℝ) (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) :
    let y' (i : Fin 3) := conj (y i)
    let out' j := ((out j).1, !(out j).2)
    let grid' := grid.trans (lastModeUltravioletGridReflection (torusFirstStepModePeriodLattice T))
    lastModeSpatialGridMap y' (-rW) rB out' grid' p =
      (firstBulkDualGeneratorMap d).comp
        ((torusFirstStepModeGauge y)⁻¹ • lastModeSpatialGridMap y rB rW out grid p) := by
  intro y' out' grid'
  let σ := firstTreeColumnGeneratorMap id (-1 : Matrix (Fin d) (Fin d) ℂ)
  have hσb (i : Fin d) : σ (blackVector i) = blackVector i :=
    firstTreeColumnGeneratorMap_black _ _ i
  have hσw (i : Fin d) : σ (whiteVector i) = -whiteVector i := by
    rw [show σ (whiteVector i) = _ from firstTreeColumnGeneratorMap_white _ _ i]
    simp [Matrix.one_apply]
  have hmap : lastModeSpatialGridMap y rB (-rW) out grid p =
      σ.comp (lastModeSpatialGridMap y rB rW out grid p) := by
    classical
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro j
    rw [Pi.basisFun_apply, LinearMap.comp_apply,
      lastModeSpatialGridMap_single, lastModeSpatialGridMap_single]
    have hb (w : Fin 2) : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
    have hw (w : Fin 2) : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
    cases hout : (out j).2
    · simp only [Bool.false_eq_true, ite_false, Complex.ofReal_neg, inv_neg, mul_neg,
        map_smul, map_sum, finiteVolumeBBFSiteField, finiteVolumeBBFGridField, hw,
        hσw, smul_neg, Finset.sum_neg_distrib, neg_smul]
    · simp only [ite_true, map_smul, map_sum, finiteVolumeBBFSiteField,
        finiteVolumeBBFGridField, hb, hσb]
  rw [lastModeSpatialGridMap_reflected y h₀ h₁ h₂ rB (-rW) out grid p, hmap]
  change _ = ((diracColourExchange d).comp σ).comp
    ((torusFirstStepModeGauge y)⁻¹ • lastModeSpatialGridMap y rB rW out grid p)
  rw [LinearMap.comp_smul, LinearMap.comp_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The moving bare annulus at the reflected character applies the
positive dual map to the compensated moment at the conjugate covariance.
The physical ordering of the ordinary and marked spatial polynomials is
retained and the diagonal coefficient carries the conjugate reflected
compensation (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem lastMode_ultravioletSignedReflection_bareSpatialMoment
    (D : AdaptedInfraredCutoffData) (T : RGTorusShape)
    (y : Fin 3 → ℂ) (h₀ : y 0 = 1) (h₁ : ‖y 1‖ = 1) (h₂ : ‖y 2‖ = 1)
    {d n k : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (rB rW qB qW : ℝ)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (outQ : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (W : Algebra n) (Q : Algebra k) (a : Fin d → ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let y' (i : Fin 3) := conj (y i)
    let p := D.shell.p
    let grid' := grid.trans (lastModeUltravioletGridReflection Γ)
    let g := criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false
    let C := finiteVolumeBBFGridCovariance Γ
      (finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹) grid g
    let C' := finiteVolumeBBFGridCovariance Γ
      (finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y')⁻¹) grid' g
    let u := (torusFirstStepModeGauge y)⁻¹
    let φ := u • lastModeSpatialGridMap y rB rW out grid p
    let ψ := u • lastModeSpatialGridMap y qB qW outQ grid p
    let φ' := lastModeSpatialGridMap y' (-rW) rB (fun j => ((out j).1, !(out j).2)) grid' p
    let ψ' := lastModeSpatialGridMap y' (-qW) qB (fun j => ((outQ j).1, !(outQ j).2)) grid' p
    let B := bilinearForm d (Matrix.diagonal (fun i => conj (a i)))
    finiteVolumeShellMoment C' LinearMap.id LinearMap.id
      (NormedSpace.exp (ExteriorAlgebra.map φ' W + B) * ExteriorAlgebra.map ψ' Q) =
      ExteriorAlgebra.map (firstBulkDualGeneratorMap d)
        (finiteVolumeShellMoment (C.map conj) LinearMap.id LinearMap.id
          (NormedSpace.exp (ExteriorAlgebra.map φ W + B) * ExteriorAlgebra.map ψ Q)) := by
  intro Γ y' p grid' g C C' u φ ψ φ' ψ' B
  have hφ : φ' = (firstBulkDualGeneratorMap d).comp φ :=
    lastModeSpatialGridMap_signedReflection y h₀ h₁ h₂ rB rW out grid p
  have hψ : ψ' = (firstBulkDualGeneratorMap d).comp ψ :=
    lastModeSpatialGridMap_signedReflection y h₀ h₁ h₂ qB qW outQ grid p
  have hC : C' = C.map conj :=
    lastMode_ultravioletReflectedGrid_bareCovariance D T y h₀ h₁ h₂ grid
  have htranspose : C'.transpose = C.map conj := by
    rw [← hC]
    unfold C' finiteVolumeBBFGridCovariance
    exact Matrix.diagonal_transpose _
  rw [hφ, hψ, ← ExteriorAlgebra.map_comp_map, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    AlgHom.comp_apply, ← htranspose]
  exact lastMode_ultravioletDualShellMoment C' (ExteriorAlgebra.map φ W)
    (ExteriorAlgebra.map ψ Q) (fun i => conj (a i))

end TiltedIsing.Impl.Transfer
