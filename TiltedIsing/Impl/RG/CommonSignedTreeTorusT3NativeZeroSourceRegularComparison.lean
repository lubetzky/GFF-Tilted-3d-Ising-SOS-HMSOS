-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
public import TiltedIsing.Impl.Transfer.LastModeMovingPhysicalShellBudget
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPlanarOrder
import TiltedIsing.Impl.Transfer.LastModeMovingSampledVacuumBound
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Tactic

/-! # Comparison with the planar vacuum of the same history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

private theorem nativeRegularMultiplier_zero_of_inactive
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℕ → ℂ) (w : Fin 2) (q : ℝ × ℝ)
    (hzero : adaptedInfraredCutoff D j q = 0)
    (hnext : adaptedInfraredCutoff D (j + 1) q = 0) :
    criticalComplexShells D z false j w q = 0 := by
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier,
    adaptedInfraredShellCutoff, hzero, hnext, sub_self, Complex.ofReal_zero, zero_div, mul_zero]

private theorem nativeRegularGaussian_project
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : Hist j) (X : Algebra G.modes) :
    let D := physicalNativeShellChart A
    let C := physicalTorusGridMatrix G A j h
    gaussianCovarianceFunctional C (ExteriorAlgebra.map (G.projection D j) X) =
      gaussianCovarianceFunctional C X := by
  classical
  intro D C
  let Γ := torusFirstStepModePeriodLattice T
  let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
  let S := coefficientRgRetainedCutoffModes D j q
  let g := criticalComplexShells D (physicalShellRatio h) false j
  have hC : C = Matrix.diagonal (fun i => g (G.grid i).1 (q i)) :=
    physicalTorusGridMatrix_eq_grid G A j h
  change gaussianCovarianceFunctional C
    (ExteriorAlgebra.map (finiteVolumeActiveModeProjection S) X) = _
  rw [hC]
  apply finiteVolumeActiveModeProjection_diagonal
  intro i hi
  have hzero : adaptedInfraredCutoff D j (q i) = 0 := by
    by_contra hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  have hnext : adaptedInfraredCutoff D (j + 1) (q i) = 0 := by
    by_contra hn
    exact hi (coefficientRgRetainedCutoffModes_succ_subset D j q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  exact nativeRegularMultiplier_zero_of_inactive D j (physicalShellRatio h) (G.grid i).1
    (q i) hzero hnext

/-- A quotient chart that agrees with the actual prepared interaction
on the incoming active modes has the same signed vacuum coefficients.
This equality retains every ordinary cumulant order. -/
theorem physicalT3_nativeRegularVacuumOrder_eq_chart_of_projection
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (UV : Algebra G.modes) (κ ρ : ℝ)
    (j : ℕ) (incoming : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) :
    let D := physicalNativeShellChart A
    let X := physicalT3NativeRegularPrepared G A u UV j
    let Y := G.read D κ ρ j incoming
    let P := ExteriorAlgebra.map (G.projection D j)
    P X = P Y →
    ∀ r, physicalT3NativeRegularVacuumOrder G A u UV j r =
      grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
        (finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T) (G.flavorTwist D)
          G.grid (PhysicalT2BulkHistory.shells A V j)) LinearMap.id Y r) := by
  intro D X Y P hProj r
  rw [physicalT3_nativeRegularVacuumOrder_eq_prepared_of_history G h UV j r]
  let C := physicalTorusGridMatrix G A j (u j).1
  have hC : C = finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
      (G.flavorTwist D) G.grid (PhysicalT2BulkHistory.shells A V j) := by
    rw [show C = _ from physicalTorusGridMatrix_eq_grid G A j (u j).1]
    rw [h.eq_state j]
    rfl
  rw [← hC]
  let E := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod (LinearMap.id : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes))).toLinearMap
  change firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X) r =
      (grassmannScalarPart G.modes) (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries E Y) r)
  rw [grassmannScalarPart_eq_augmentation]
  let aug : Algebra G.modes →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  change _ = aug (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E Y) r)
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  rw [firstSourceExternalMomentSeries_map]
  apply PowerSeries.ext
  intro k
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  congr 1
  rw [show aug (E (Y ^ k)) = grassmannScalarPart G.modes
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id (Y ^ k)) by
    rw [grassmannScalarPart_eq_augmentation]
    rfl]
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  calc
    _ = gaussianCovarianceFunctional C ((P X) ^ k) := by
      rw [← map_pow]
      exact (nativeRegularGaussian_project G A j (u j).1 (X ^ k)).symm
    _ = gaussianCovarianceFunctional C ((P Y) ^ k) := by rw [hProj]
    _ = _ := by
      rw [← map_pow]
      exact nativeRegularGaussian_project G A j (u j).1 (Y ^ k)

/-- Compare the exact regular vacuum on the native prefix with the
independent planar series of its inputs. The finite-volume input
is measured before contraction, in the balanced quotient chart.
Its projection is all the scalar readout needs. The winding rate and
degree reserve are fixed before the history, the torus and the stop. -/
theorem physicalT3_nativeRegularComparison_of_chartBounds
    (κ H lo hi I c₁ cΓ M₀ B₀ cap : ℝ)
    (hκ : 0 < κ) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) (hI : 1 ≤ I)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM₀ : 0 ≤ M₀) (hB₀ : 0 ≤ B₀) (hcap : 0 < cap) :
    ∃ c cGram : ℝ, 0 < c ∧ c ≤ cap ∧ 0 < cGram ∧
      cGram = lastMode_physicalShellGramCost H I lo c₁ cΓ ∧
      ∀ rate : ℝ, 0 < rate → ∃ Cvac Cbulk : ℝ, 0 < Cvac ∧ 0 ≤ Cbulk ∧
      ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
      PhysicalT3ReferenceHistory A V u →
      let D := physicalNativeShellChart A
      let g := PhysicalT2BulkHistory.shells A V
      let input := PhysicalT2BulkHistory.input A V
      let s := infraredScale D.shell
      ‖jetAdaptedMomentumInverse D‖ ≤ I →
      ∀ (Λ ρ R δ : ℝ) (hρ : 0 < ρ), c₁ / cGram ≤ Λ → 0 ≤ δ →
      Λ * (M₀ * δ) ≤ 1 → Λ * R ≤ 1 → 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1 →
      (∀ j, SourceRGShellBounds D j (κ + c) c₁ cΓ (g j)) →
      (∀ j, (input j).FiniteAt (κ + c) ρ (s j)) →
      (∀ j, ((input j).normAt (κ + c) ρ (s j)).toReal ≤ M₀ * δ) →
      let Δvac := ∑' j, ∑' r, witnessLastModePlanarVacuumOrder D (g j) ρ (s j) cGram r (input j)
      ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (UV : Algebra G.modes) (J : ℕ) (selected : Fin 2 → Fin G.modes),
      PhysicalT3TerminalGeometry G A u selected J lo hi →
      rgTorusShapeNorm T ≤ H → H ^ 2 / 4 ≤ (T.scale : ℝ) →
      let Γ := torusFirstStepModePeriodLattice T
      let P j := ExteriorAlgebra.map (G.projection D j)
      ∀ (incoming : ℕ → FiniteVolumeJetChart Γ)
        (hf : ∀ j < J, (input j).FiniteAt κ ρ (s j)),
      (∀ j < J, (input j).FiniteAt (κ + c) ((5 / 4) * ρ) (s j)) →
      (∀ j < J, ((input j).normAt (κ + c) ((5 / 4) * ρ) (s j)).toReal ≤ M₀ * δ) →
      (∀ j < J, ((input j).normAt (κ + c) ρ (s j)).toReal +
        (B₀ * δ) * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s j)) ≤ R) →
      (∀ j < J, WitnessGridChartBalanced (incoming j)) →
      (∀ j (hj : j < J), ‖incoming j - G.periodize D hκ.le hρ j (input j) (hf j hj)‖ ≤
        (B₀ * δ) * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s j))) →
      (∀ j < J, P j (physicalT3NativeRegularPrepared G A u UV j) =
        P j (G.read D κ ρ j (incoming j))) →
      (∀ j < J, Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖)) ∧
      ‖Δvac‖ ≤ Cbulk * δ ∧
      ‖(∑ j ∈ Finset.range J, ∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r) -
        (rgTorusVolume T : ℂ) * Δvac‖ ≤ Cvac * δ := by
  obtain ⟨K, c, cGram, hK, hc, hccap, hGram, hcost, hCompare⟩ :=
    lastMode_torusVacuum_of_incomingChartBounds κ H lo I c₁ cΓ M₀ B₀ hc₁ hcΓ hM₀ hB₀
      hκ hH hlo hI cap hcap
  refine ⟨c, cGram, hc, hccap, hGram, hcost, ?_⟩
  intro rate hrate
  obtain ⟨Cvac, Cbulk, hCvac, hCbulk, hCompare⟩ := hCompare hi rate hhi hrate
  refine ⟨Cvac, Cbulk, hCvac, hCbulk, ?_⟩
  intro A V u h D g input s hInv Λ ρ R δ hρ hΛ hδ hM hR hρReserve
    hShell hFinite hMass Δvac T G UV J selected hGeo hShape hSize Γ P incoming hf
    hWide hWideMass hMargin hBalanced hClose hProj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show J ≠ 0 by have := hGeo.1; omega)
  have hStar : D.shell.dStar.val ≤ 1 := by
    linarith [D.shell.chart_radius, Real.pi_lt_four]
  have hfloor (j : ℕ) (hj : j < k + 1) : lo ≤ (T.scale : ℝ) * s j := by
    refine hGeo.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold s infraredScale
    exact div_le_div_of_nonneg_left D.shell.dStar.property.le (pow_pos zero_lt_two j)
      (pow_le_pow_right₀ one_le_two hj.le)
  let θ := physicalTorusBoundary G
  have hθ x : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hphase := finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ
  let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
  simp only [Nat.zero_add] at hCompare
  obtain ⟨hSum, hBulk, hErr⟩ := hCompare D hInv g input Λ ρ R δ hρ hΛ hδ hM hR hρReserve
    T hShape hSize θ hθ hτ k hfloor
    (fun j _ => (infraredScale_le_dStar D.shell j).trans hStar)
    hShell
    hf hFinite hWide hMass hWideMass hMargin (fun _ a i x => hphase (a i.succ).1 x)
    G.grid site incoming hGeo.2.2.1 hBalanced hClose
  have hOrder j (hj : j < k + 1) := physicalT3_nativeRegularVacuumOrder_eq_chart_of_projection
    G h UV κ ρ j (incoming j) (hProj j hj)
  refine ⟨fun j hj => (hSum j hj).congr (fun r => congrArg norm (hOrder j hj r).symm), ?_, ?_⟩
  · exact hBulk
  · let vac j r := grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ (G.flavorTwist D) G.grid (g j))
      LinearMap.id (G.read D κ ρ j (incoming j)) r)
    have hEqual : (∑ j ∈ Finset.range (k + 1), ∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r) =
        ∑ j ∈ Finset.range (k + 1), ∑' r, vac j r := by
      apply Finset.sum_congr rfl
      intro j hj
      exact tsum_congr (hOrder j (Finset.mem_range.mp hj))
    rw [hEqual]
    exact hErr

end

end TiltedIsing.Impl.RG.Packet3
