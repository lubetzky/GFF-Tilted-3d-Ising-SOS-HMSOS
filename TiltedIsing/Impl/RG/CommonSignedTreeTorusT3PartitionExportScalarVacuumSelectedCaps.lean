-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportVacuumComponents
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportUVVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportRegularVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticUniform
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportVacuumWeights
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVRadiusTransport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Vacuum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- Use the ordinary UV seed for the regular comparison and the generated
reference history for the kinetic comparison. Both contribute to the
selected normalization density on the same frame. -/
theorem s8Stopped_rawVacuum_of_selectedScaleCaps_and_quarticBound
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {lo I κ c₁ cΓ cap M Buv rateUV ρ ρChart cgDensity : ℝ}
    (hlo : 0 < lo) (hI : 1 ≤ I) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hcap : 0 < cap) (hM : 0 ≤ M) (hBuv : 0 ≤ Buv) (hRateUV : 0 < rateUV)
    (hρ : 0 < ρ) (hρChart : 2 ≤ ρChart) (hDensityGram : 0 < cgDensity) :
    let cg := lastMode_physicalShellGramCost S.H.val I lo c₁ cΓ
    50 * Real.sqrt cg ≤ ρ →
    let scaleCap := min (physicalT3_nativeKineticRemainder_uniform_on_member_of_quarticBound
      S.support.val S.H.val lo (2 * lo) S.support.property S.H.property hlo).choose (physicalT3_nativeUVVacuum_on_member F.D hL hP W
      S.support.property S.H.property hlo).choose
    ∃ e₀ Ckin Creg ε Cchart ηterm Cterm : ℝ,
       0 < e₀ ∧ 0 < Ckin ∧ 0 < Creg ∧ 0 < ε ∧
      0 ≤ Cchart ∧ 0 < ηterm ∧ 0 ≤ Cterm ∧
    (S.s.val ≤ scaleCap → ∃ Cuv > 0,
    ∀ᶠ β : ℝ in atTop, ∀ _ : β ∈ (F.D.slice β).betaRange, ∃ Nuv : ℕ,
    ∀ {N : ℕ} (p : S8SelectorPoint S N β), Nuv ≤ p.T.scale → ∀ (hw : p.Marked)
      (rUV rSeed : ℝ) (_hrUV : rUV ≠ 0) (_hrSeed : rSeed ≠ 0)
      (selected : Fin 2 → Fin p.G.modes) (E : Finset CoefficientRgEdge)
      (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let V := p.kernel hw
    let u := PhysicalT2BulkHistory.state A V
    let g := PhysicalT2BulkHistory.shells A V
    let input := PhysicalT2BulkHistory.input A V
    let s := infraredScale D.shell
    let ζ := PhysicalT2BulkHistory.divisor A V
    let J := p.frame.J
    let G := p.G
    let UV r := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT G p.frame
      O (S.P.cut p.i) r G.sites E
    let disp := rgDressedFourierDispersion (sourceFastSetup (S.P.fast p.i) p.y)
    let Δ := physicalT3NativeVacuumDensity (F.D.slice β) β p.ξ.val S.P p.i p.y V u S.ρ cgDensity
    ‖jetAdaptedMomentumInverse D‖ ≤ I → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
    S.H.val ^ 2 / 4 ≤ (p.T.scale : ℝ) → 2 * S.H.val < (p.T.scale : ℝ) →
    ∀ {δ e : ℝ}, 0 ≤ δ → δ ≤ ε → 0 ≤ e → e ≤ e₀ →
    (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
    (∀ j, SourceRGShellBounds D j (κ + cap) c₁ cΓ (g j)) →
    (∀ j, (input j).normAt (κ + cap) ρ (s j) ≤ ENNReal.ofReal (M * δ)) →
    (∀ j, ‖ζ j - 1‖ ≤ 1 / 96) →
    (∀ j, (2 * ‖ζ j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1) →
    (∀ j, (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ j‖)) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1) →
    ∀ (h₀ : (input 0).FiniteAt κ ρ (s 0))
      (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
    GrassmannEven (UV rSeed 0) → WitnessGridChartBalanced U₀ →
    ExteriorAlgebra.map (G.projection D 0) (physicalT3NativeRegularPrepared G A u (UV rSeed 0) 0) =
      ExteriorAlgebra.map (G.projection D 0) (G.read D κ ρ 0 U₀) →
    ‖U₀ - G.periodize D hκ.le hρ 0 (input 0) h₀‖ ≤
      Buv * δ * Real.exp (-rateUV * Real.sqrt ((p.T.scale : ℝ) * s 0)) →
    ∀ {R Berr Bmass c Cdet η : ℝ},
    S8StoppedTerminalChartAt G A u J selected (UV rUV) Q lo κ ρChart R Bmass Berr c →
    ‖KernelChart.z (u J).1‖ ≤ 1 / 4 → Cchart * ‖Q‖ ≤ ηterm →
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let det := deletedDeterminant (rgKasteleynModeBasis p.T.basis) (rgKasteleynModeShift p.T G.twist)
      disp (mode 0) (mode 1)
    let size := (p.T.scale : ℝ)^2 * Real.exp (rgTorusVolume p.T * dispersionPressure disp)
    Cuv * coefficientRgMovingScale S.Cd S.cd β + Creg * δ + Ckin * e ^ 2 +
      Cterm * ‖Q‖ ≤ η →
    Cdet⁻¹ * size ≤ ‖det‖ → ‖det‖ ≤ Cdet * size →
    S8StoppedRawVacuumAt (β := β) (ξ := p.ξ.val) p.hT G p.frame O (S.P.cut p.i)
      rUV u selected E disp Δ Cdet η) := by
  intro cg hDegree
  have hLowerDegree : 4 * ((5 / 4 : ℝ) * Real.sqrt cg / ((4 / 5 : ℝ) * ρ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (4 / 5 : ℝ) * ρ), one_mul]
    nlinarith only [hDegree, Real.sqrt_nonneg cg]
  let kinetic := physicalT3_nativeKineticRemainder_uniform_on_member_of_quarticBound
    S.support.val S.H.val lo (2 * lo) S.support.property S.H.property hlo
  obtain ⟨e₀, Ckin, _, he₀, hCkin, hKinetic⟩ := kinetic.choose_spec
  obtain ⟨Creg, _, ε, hCreg, _, hε, hRegular⟩ :=
    physicalT3_nativeRegularVacuum_of_uvSeed_and_sampledDegree κ S.H.val lo (2 * lo)
      I c₁ cΓ cap M Buv rateUV hκ S.H.property hlo (by positivity) hI hc₁ hcΓ hcap hM hBuv hRateUV ρ hρ hLowerDegree
  obtain ⟨Cchart, ηterm, Cterm, hCchart, hηterm, hCterm, hRaw⟩ :=
    s8Stopped_rawVacuum_of_scalarComparisons_and_terminalChart S.H.property hlo
      (zero_lt_one.trans_le hI)
  let uvProducer := physicalT3_nativeUVVacuum_on_member F.D hL hP W
    S.support.property S.H.property hlo
  refine ⟨e₀, Ckin, Creg, ε, Cchart, ηterm, Cterm,
    he₀, hCkin, hCreg, hε, hCchart, hηterm, hCterm, ?_⟩
  intro hs
  obtain ⟨Cuv, hCuv, hUv⟩ := s8Stopped_uvVacuumRemainder_of_memberCap S hL hP hlo
    (hs.trans (min_le_right ..))
  refine ⟨Cuv, hCuv, hUv.mono ?_⟩
  intro β hUv hβ
  obtain ⟨Nuv, hUv⟩ := hUv hβ
  refine ⟨Nuv, ?_⟩
  intro N p hNu hw rUV rSeed hrUV hrSeed selected E Q O A D V u g input s ζ J G UV disp Δ
    hInv hInvA hLarge hLargeKin δ e hδ hδε he heSmall hQuartic hShell hMass hNear hPlanar hReserve
    h₀ U₀ hEven hBal hRead hSeed R Berr Bmass c Cdet η hChart hz hSmall
    mode det size hBudget hLow hHigh
  obtain ⟨hUVBound, hOrd, hExp⟩ := hUv p hNu rUV hrUV E
  have hHist : PhysicalT3ReferenceHistory A V u := PhysicalT3ReferenceHistory.generated A V
  have hUV : UV rSeed 0 = UV rUV 0 :=
    physicalTorusCompensatedUVPolynomial_eq_of_nonzero_radius (F.D.slice β) β p.ξ.val
      p.hT G p.frame O (S.P.cut p.i) rSeed rUV hrSeed hrUV G.sites E 0
  obtain ⟨hSum, _, hReg⟩ := hRegular A V u hHist hInv δ hδ hδε hShell hMass hNear hPlanar
    hReserve G (UV rSeed 0) hEven _ ((congrArg (grassmannScalarPart G.modes) hUV).trans hExp) J selected hChart.1 p.shape hLarge h₀ U₀
    hBal hRead hSeed
  rw [hUV] at hSum hReg
  obtain ⟨hKin, _⟩ := hKinetic W S.s S.b S.P (hs.trans (min_le_left ..)) p.i p.y V u hHist e he heSmall hQuartic
    p.shape hLargeKin G selected J hChart.1
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left _ _)
  have hDensity := physicalT3_nativeVacuumDensity_weights_eq (F.D.slice β) β p.ξ.val S.P
    p.i p.y V u (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) S.rho) (by positivity : 0 < (4 / 5 : ℝ) * ρ) hDensityGram hcg
  exact hRaw p.hT G p.frame O (S.P.cut p.i) rUV u selected E Q disp Δ _ _ _ Cdet η
    hκ.le hρChart p.shape hInvA hz hChart hSmall p.uvJetFactor_zero_ne hOrd hSum hDensity
    hUVBound hReg hKin hBudget hLow hHigh

end TiltedIsing.Impl.RG.Packet3

end
