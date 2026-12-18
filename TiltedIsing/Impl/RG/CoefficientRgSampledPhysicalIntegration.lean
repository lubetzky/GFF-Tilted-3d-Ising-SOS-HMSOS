-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedPhysicalHistory
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedPhysicalReadouts
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation

/-! # The two inputs to the physical finite-integration test -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann Lozenge
open scoped ENNReal FirstSourceGaussianBanach

/-- The exterior exponential in the finite ultraviolet Banach algebra. -/
noncomputable def coefficientRgSampledUltravioletExp {d : ℕ} (X : Algebra d) : Algebra d :=
  let h := @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance
  @NormedSpace.exp (Algebra d) _ _ h X

/-- The original site enumeration and the two shifted Fourier grids of one
physical torus. The same orientation character is used throughout. -/
structure CoefficientRgSampledPhysicalGrid (T : RGTorusShape) where
  twist : Fin 3 → ℂ
  sitePairs : ℕ
  sites : Fin (2 * sitePairs) ≃ QuotientHexVertex (rgPeriodLattice T.basis)
  modes : ℕ
  grid : Fin modes ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)

namespace CoefficientRgSampledPhysicalGrid

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)

local notation "Γ" => torusFirstStepModePeriodLattice T

/-- The original, inverse-orientation Fermi shift. -/
noncomputable def flavorTwist (D : AdaptedInfraredCutoffData) : Fin 2 → AddChar (ℤ × ℤ) ℂ :=
  finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter G.twist)⁻¹

/-- The actual retained modes are the modes with nonzero remaining cutoff. -/
noncomputable def projection (D : AdaptedInfraredCutoffData) (j : ℕ) :
    GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes :=
  finiteVolumeActiveModeProjection (coefficientRgRetainedCutoffModes D j
    (finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid))

/-- Evaluate a signed chart polynomial in the original Fourier coordinates. -/
noncomputable def read (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) (j : ℕ) :
    FiniteVolumeJetChart Γ → Algebra G.modes :=
  finiteVolumeBBFGridChartPolynomial Γ D.shell.p (G.flavorTwist D) G.grid κ ρ
    (infraredScale D.shell j)

/-- The periodized bulk representative in the same chart and spatial norm. -/
noncomputable def periodize (D : AdaptedInfraredCutoffData) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (j : ℕ) (V : JetKernel D.shell.p)
    (hV : (V).FiniteAt κ ρ (infraredScale D.shell j)) : FiniteVolumeJetChart Γ :=
  let phase := finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D)
  let hphase := finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
    (torusFirstStepOrientationCharacter G.twist)⁻¹
    (fun x => by simp [torusFirstStepOrientationCharacter_norm])
  V.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
    (fun _ a i x => hphase (a i.succ).1 x) κ ρ (infraredScale D.shell j) hκ hρ
    (div_pos D.shell.dStar.property (by positivity)) hV

/-- The running finite shell covariance of the sampled member, restricted
to the physical Fourier grid. -/
noncomputable def covariance {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (j : ℕ) :
    Matrix (Fin G.modes) (Fin G.modes) ℂ :=
  finiteVolumeBBFGridCovariance Γ (G.flavorTwist D) G.grid (O.normalizedShells j)

/-- The outgoing field map with the member's causal normalization. -/
noncomputable def fieldMap {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (j : ℕ) :
    GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes :=
  (Real.sqrt (O.referenceNormalization j / O.referenceNormalization (j + 1)) : ℂ) • LinearMap.id

/-- The bulk kinetic term on the actual active modes at the next scale.
Here the reference scalar uses the member's own quartic history. -/
noncomputable def kinetic {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) : ℕ → Algebra G.modes
  | 0 => 0
  | j + 1 =>
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D O.flow.history.lambda)
    let q i := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) (G.grid i)
    bilinearForm G.modes (Matrix.diagonal fun i =>
      if adaptedInfraredCutoff D (j + 1) (q i) = 0 then 0
      else -((R.z (j + 1) : ℂ) / O.prescribedHistory.normalization j) *
        linearDispersion D.shell (G.grid i).1 (q i))

/-- The physical partition after any finite number of shell integrations,
with its ultraviolet scalar still included (§5.5.2 [`sec:finite-volume-sources`]). -/
noncomputable def partition {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    (log : ℂ × Algebra G.modes) : ℕ → Algebra G.modes :=
  finiteVolumeUnnormalizedPartitionHistory (G.covariance O) (fun _ => LinearMap.id)
    (G.fieldMap O) (G.kinetic O) (coefficientRgSampledUltravioletExp (log.1 • 1 + log.2))

end CoefficientRgSampledPhysicalGrid

section Estimates

variable {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
variable (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow)
variable (C : JetFlowConstants) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)

local notation "Γ" => torusFirstStepModePeriodLattice T
local notation "s" => infraredScale D.shell
local notation "κ" => (C.κ / 2)
local notation "ρ" => C.ρ
local notation "hκ" => le_of_lt (half_pos (JetFlowConstants.κ_pos C))
local notation "hρ" => (zero_lt_one.trans_le C.rho_ge_one)
local notation "V" => O.initialInteraction
local notation "I" => sourceRGSampledSourceFreeInput D O.normalizedShells O.prescribedHistory V
local notation "K" => coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory V

/-- The ultraviolet conclusion at the selected member and grid. The
three terms are the signed planar-transfer, regular-winding and exceptional
errors, in the order they occur in
`lastMode_sampledUltravioletSeed_uniform_of_compactCharts`. The same
input includes the scale-zero conclusion of
`lastMode_sampledInitialTrim_uniform_of_pressureFloor` on the same
compensated kernel (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
def CoefficientRgSampledPhysicalUltravioletEstimate
    (U V₀ : JetKernel D.shell.p) (log : ℂ × Algebra G.modes)
    (δ err₁ err₂ err₃ : ℝ) : Prop :=
  U.FiniteAt C.κ ρ (s 0) ∧ V₀.FiniteAt C.κ ρ (s 0) ∧
  (@JetKernel.trim (jetF54SamplingKernel D) _ V₀ D.shell 0).normAt C.κ ρ (s 0) ≤
    ENNReal.ofReal (3 * C.cS * δ) ∧
  ∀ hV : V₀.FiniteAt κ ρ (s 0), ∃ U₀ : FiniteVolumeJetChart Γ,
    FiniteVolumeJetChart.Balanced U₀ ∧
    ExteriorAlgebra.map (G.projection D 0) (coefficientRgSampledUltravioletExp log.2) =
      ExteriorAlgebra.map (G.projection D 0) (IsNilpotent.exp (G.read D κ ρ 0 U₀)) ∧
    ENNReal.ofReal ‖U₀ - G.periodize D hκ hρ 0 V₀ hV‖ ≤
      ENNReal.ofReal err₁ + (ENNReal.ofReal err₂ + ENNReal.ofReal err₃)

/-- The winding and exact partition conclusions of
`lastMode_sampledF54Vacuum_of_compensatedHistory` used at a finite
prefix. The premise on the seed is the incoming defect in that
theorem. The shift compares the corrected chart at the successor scale
to the untrimmed output at the corresponding integration index. The
vacuum sum uses the finite history with the same bulk counterterms
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
def CoefficientRgSampledPhysicalWindingEstimate
    (log : ℂ × Algebra G.modes) (J : ℕ) (δ B uvRate E rate : ℝ) : Prop :=
  ∀ (U₀ : FiniteVolumeJetChart Γ) (hbare : (I 0).FiniteAt κ ρ (s 0)),
    ‖U₀ - G.periodize D hκ hρ 0 (I 0) hbare‖ ≤
      B * δ * Real.exp (-uvRate * Real.sqrt ((T.scale : ℝ) * s 0)) →
    FiniteVolumeJetChart.Balanced U₀ →
    ExteriorAlgebra.map (G.projection D 0) (coefficientRgSampledUltravioletExp log.2) =
      ExteriorAlgebra.map (G.projection D 0) (IsNilpotent.exp (G.read D κ ρ 0 U₀)) →
    ∃ sampled rawBulk U A : ℕ → FiniteVolumeJetChart Γ,
      let vac j r := grassmannScalarPart G.modes
        (finiteVolumeBBFGridLogCoefficient (G.covariance O j) (G.fieldMap O j)
          (G.read D κ ρ j (U j + A j)) r)
      (∀ j < J, ∃ hf : (K (j + 1)).FiniteAt κ ρ (s (j + 1)),
        rawBulk j = G.periodize D hκ hρ (j + 1) (K (j + 1)) hf) ∧
      (∀ j ≤ J, FiniteVolumeJetChart.Balanced (U j)) ∧
      (∀ j ≤ J, ‖U j - sampled j‖ ≤
        E * δ * Real.exp (-(rate / 2) * Real.sqrt ((T.scale : ℝ) * s j))) ∧
      (∀ j < J, ExteriorAlgebra.map (G.projection D (j + 1))
        (G.read D κ ρ (j + 1) (sampled (j + 1) - rawBulk j)) = 0) ∧
      ∀ j ≤ J,
        let v := Complex.exp (log.1 + ∑ k ∈ Finset.range j, ∑' r, vac k r)
        ExteriorAlgebra.map (G.projection D j) (G.partition O log j) =
          v • ExteriorAlgebra.map (G.projection D j) (IsNilpotent.exp (G.read D κ ρ j (U j))) ∧
        grassmannScalarPart G.modes (G.partition O log j) = v

end Estimates

end TiltedIsing.Impl.RG
