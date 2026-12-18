-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalWedgeBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeUpperCoordinate
import Mathlib.Tactic

/-! # The section wedge of the physical grid emission is bounded uniformly in the window

The grid emission of a jet generator has, at each retained mode, a coefficient of modulus at most
the jet multiplier at that mode times the inverse volume (black) or one (white). Hence its `ℓ¹` norm
is bounded by a constant depending only on the retained modes. A fixed linear map composed with it
has the same property, and so does the wedge of four such generators.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The `ℓ¹` norm of a Gaussian linear map applied to a black generator is at most the `ℓ¹` norm of
its row of black coefficients. -/
theorem firstStepGaussianLinearGeneratorMap_black_sum_norm_le {n m : ℕ} (B W : Fin n → Fin m → ℂ)
    (i : Fin n) :
    ∑ p : Fin (2 * m), ‖firstStepGaussianLinearGeneratorMap B W (blackVector i) p‖ ≤
      ∑ k, ‖B i k‖ := by
  rw [firstStepGaussianLinearGeneratorMap_black]
  exact sum_norm_sum_smul_le (ι := Fin m) _ _ fun k => (sum_norm_pi_single_one _).le

theorem firstStepGaussianLinearGeneratorMap_white_sum_norm_le {n m : ℕ} (B W : Fin n → Fin m → ℂ)
    (i : Fin n) :
    ∑ p : Fin (2 * m), ‖firstStepGaussianLinearGeneratorMap B W (whiteVector i) p‖ ≤
      ∑ k, ‖W i k‖ := by
  rw [firstStepGaussianLinearGeneratorMap_white]
  exact sum_norm_sum_smul_le (ι := Fin m) _ _ fun k => (sum_norm_pi_single_one _).le

/-- A gated multiplier with a unimodular phase is bounded by the multiplier. -/
theorem norm_ite_mul_exp_le (P : Prop) [Decidable P] (z : ℂ) (r : ℝ) {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖(if P then z * Complex.exp (Complex.I * (r : ℂ)) else 0)‖ ≤ M := by
  split_ifs
  · rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hz
  · rw [norm_zero]
    exact (norm_nonneg z).trans hz

/-- The `ℓ¹` norm of the grid emission of a jet generator is bounded independently of the window. -/
theorem vacuumPlanarSpatial_gridEmit_generator_sum_norm_le {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData) {m : ℕ}
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (a : JetLeg × V) :
    ∑ k, ‖vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix a) k‖ ≤
      (‖((Fintype.card (Pt ⧸ torusFirstStepModePeriodLattice T) : ℕ) : ℂ)⁻¹‖ + 1) *
        ∑ i : Fin G.modes,
          (1 + |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
              (G.flavorTwist O) (G.grid i)).1| +
            |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
              (G.flavorTwist O) (G.grid i)).2|) ^ 2 := by
  unfold vacuumPlanarSpatial_gridEmit vacuumPlanarSpatial_jetGenerator
  simp only []
  set N : ℂ := ((Fintype.card (Pt ⧸ torusFirstStepModePeriodLattice T) : ℕ) : ℂ) with hN
  set K : ℝ := ∑ i : Fin G.modes,
    (1 + |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist O) (G.grid i)).1| +
      |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist O) (G.grid i)).2|) ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hj : ix (ix.symm a) = a := ix.apply_symm_apply a
  have hterm : ∀ (sgn : ℝ) (i : Fin G.modes),
      ‖(if infraredLabelFlavor a.1.1 = (G.grid i).1 then
        jetLegMultiplier a.1.1 a.1.2
          (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O)
            (G.grid i)) *
          Complex.exp (Complex.I * ((sgn * momentumPairing
            (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O)
              (G.grid i)) (rgIntegerDisplacement ((ix (ix.symm a)).2 : Pt)) : ℝ) : ℂ))
        else 0)‖ ≤
        (1 + |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
              (G.flavorTwist O) (G.grid i)).1| +
            |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
              (G.flavorTwist O) (G.grid i)).2|) ^ 2 := by
    intro sgn i
    exact norm_ite_mul_exp_le _ _ _ (jetLegMultiplier_norm_le _ _ _)
  by_cases hpar : (a.1.1.val % 2 = 0)
  · simp only [hpar, ↓reduceIte]
    refine (firstStepGaussianLinearGeneratorMap_black_sum_norm_le _ _ _).trans ?_
    simp only [hj, norm_mul]
    calc
      _ ≤ ∑ i : Fin G.modes, ‖N⁻¹‖ *
          (1 + |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
              (G.flavorTwist O) (G.grid i)).1| +
            |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
              (G.flavorTwist O) (G.grid i)).2|) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by simpa using hterm 1 i) (norm_nonneg _)
      _ = ‖N⁻¹‖ * K := by rw [← Finset.mul_sum]
      _ ≤ (‖N⁻¹‖ + 1) * K := by nlinarith
  · simp only [hpar, ↓reduceIte]
    refine (firstStepGaussianLinearGeneratorMap_white_sum_norm_le _ _ _).trans ?_
    simp only [hj]
    calc
      _ ≤ K := Finset.sum_le_sum fun i _ => by simpa using hterm (-1) i
      _ ≤ (‖N⁻¹‖ + 1) * K := by nlinarith [norm_nonneg N⁻¹]

/-- `hW`: for a fixed linear map `M` out of the retained mode space, the wedge of four section
generators emitted by `M ∘ gridEmit` is bounded by a constant independent of the window `V`, the
enumeration `ix`, the output set `I` and the generators. -/
theorem uvPlaneSectionWedge_gridEmit_le {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData) {d : ℕ}
    (M : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace d) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
      (I : Finset (Fin (2 * d))) (α : Fin 4 → JetLeg) (x : Fin 4 → V),
      ‖uvPlaneSectionWedge ix (M.comp (vacuumPlanarSpatial_gridEmit G O V ix)) I α x‖ ≤ W := by
  set CM : ℝ := ∑ j : Fin (2 * G.modes), ∑ i, ‖M (Pi.single j 1) i‖ with hCM
  set Cg : ℝ := (‖((Fintype.card (Pt ⧸ torusFirstStepModePeriodLattice T) : ℕ) : ℂ)⁻¹‖ + 1) *
        ∑ i : Fin G.modes,
          (1 + |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
              (G.flavorTwist O) (G.grid i)).1| +
            |(finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
              (G.flavorTwist O) (G.grid i)).2|) ^ 2 with hCg
  have hCM0 : 0 ≤ CM := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(CM * Cg) ^ 4, by positivity, ?_⟩
  intro m V ix I α x
  refine uvPlaneSectionWedge_norm_le ix _ I (fun a => ?_) α x
  calc
    _ ≤ CM * ∑ k, ‖vacuumPlanarSpatial_gridEmit G O V ix (vacuumPlanarSpatial_jetGenerator ix a) k‖ :=
      sum_norm_linearMap_le M _
    _ ≤ CM * Cg :=
      mul_le_mul_of_nonneg_left (vacuumPlanarSpatial_gridEmit_generator_sum_norm_le G O V ix a) hCM0

/-- `hW` for the physical emission of the independent plane (`PhysicalIndependentPlaneParent`): the
four-site readout of the projected grid emission. -/
theorem uvPlaneSectionWedge_physicalEmit_le {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O D' : AdaptedInfraredCutoffData) (j : ℕ)
    (u : Fin 4 → JetLeg × (Pt ⧸ torusFirstStepModePeriodLattice T)) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
      (I : Finset (Fin (2 * 2))) (α : Fin 4 → JetLeg) (x : Fin 4 → V),
      ‖uvPlaneSectionWedge ix ((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp
        ((G.projection D' j).comp (vacuumPlanarSpatial_gridEmit G O V ix))) I α x‖ ≤ W :=
  uvPlaneSectionWedge_gridEmit_le G O
    ((PhysicalT3Successor.uvQuarticSiteReadoutMap G u).comp (G.projection D' j))

end TiltedIsing.Impl.RG.Packet3
