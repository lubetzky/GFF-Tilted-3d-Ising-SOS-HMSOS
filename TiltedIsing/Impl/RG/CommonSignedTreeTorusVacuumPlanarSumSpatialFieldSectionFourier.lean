-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldWaveGeometry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrder
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import Mathlib.Tactic

/-! # Fourier evaluation of a generator in the corrected spatial section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The original positive and negative Fourier phases of a section leg
are those of the grid source readout. The inverse volume stays on the
black Fourier basis vector. -/
theorem vacuumPlanarSpatial_gridEmit_jetGenerator_eq_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (x : JetLeg × V) :
    let Γ := torusFirstStepModePeriodLattice T
    let α := x.1.1
    let q (χ : AddChar (Pt ⧸ Γ) ℂ) := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O)
      (infraredLabelFlavor α,χ)
    vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix x) =
      ∑ χ : AddChar (Pt ⧸ Γ) ℂ,
        (jetLegMultiplier α x.1.2 (q χ) *
          Complex.exp (Complex.I * ((jetLabelSign α *
            momentumPairing (q χ) (rgIntegerDisplacement x.2.val) : ℝ) : ℂ))) •
          finiteVolumeBBFGridField Γ G.grid α χ
    := by
  classical
  intro Γ α q
  let w := infraredLabelFlavor α
  let N : ℂ := Fintype.card (Pt ⧸ Γ)
  let W (a : FiniteVolumeBBFGrid Γ) (sign : ℝ) :=
    if w = a.1 then jetLegMultiplier α x.1.2
        (finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) a) *
      Complex.exp (Complex.I * ((sign *
        momentumPairing (finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) a)
          (rgIntegerDisplacement x.2.val) : ℝ) : ℂ))
    else 0
  by_cases h : α.val % 2 = 0
  · have hblack : vacuumPlanarSpatial_jetGenerator ix x = blackVector (ix.symm x) := ite_eq_left h
    rw [hblack, vacuumPlanarSpatial_gridEmit, firstStepGaussianLinearGeneratorMap_black]
    simp only [Equiv.apply_symm_apply]
    have hSum : (∑ j, (N⁻¹ * W (G.grid j) 1) • blackVector j) =
        ∑ χ : AddChar (Pt ⧸ Γ) ℂ, (N⁻¹ * W (w,χ) 1) • blackVector (G.grid.symm (w,χ)) := by
      rw [← G.grid.symm.sum_comp]
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
      · intro f _ hf
        exact Finset.sum_eq_zero (fun χ _ => by simp [W, Ne.symm hf])
      · simp
    change (∑ j, (N⁻¹ * W (G.grid j) 1) • blackVector j) = _
    rw [hSum]
    apply Finset.sum_congr rfl
    intro χ _
    simp only [q, W, jetLabelSign, h, finiteVolumeBBFGridField, ite_true, smul_smul, N, w]
    exact congrArg (fun c : ℂ => c • blackVector (G.grid.symm (w,χ))) (mul_comm _ _)
  · have hwhite : vacuumPlanarSpatial_jetGenerator ix x = whiteVector (ix.symm x) := ite_eq_right h
    rw [hwhite, vacuumPlanarSpatial_gridEmit, firstStepGaussianLinearGeneratorMap_white]
    simp only [Equiv.apply_symm_apply]
    have hSum : (∑ j, W (G.grid j) (-1) • whiteVector j) =
        ∑ χ : AddChar (Pt ⧸ Γ) ℂ, W (w,χ) (-1) • whiteVector (G.grid.symm (w,χ)) := by
      rw [← G.grid.symm.sum_comp]
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single w]
      · intro f _ hf
        exact Finset.sum_eq_zero (fun χ _ => by simp [W, Ne.symm hf])
      · simp
    change (∑ j, W (G.grid j) (-1) • whiteVector j) = _
    rw [hSum]
    simp only [q, W, jetLabelSign, h, finiteVolumeBBFGridField, ite_true, ite_false, w]

end TiltedIsing.Impl.RG.Packet3

