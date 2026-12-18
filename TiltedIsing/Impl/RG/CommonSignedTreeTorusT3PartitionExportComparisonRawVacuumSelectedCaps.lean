-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportScalarVacuumSelectedCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonVacuumGuards
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportUVVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportRegularVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticUniform

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

local instance comparisonRawFieldOrderWithCaps : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Obtain the raw vacuum estimate from the literal ordinary seed at the
comparison cutoff. The matched history supplies the divisor and degree
inequalities, and the normalization density uses the comparison Gram cost. -/
theorem s8Stopped_comparisonRawVacuum_of_selectedScaleCaps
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
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates) (rUV : ℝ) (_hrUV : rUV ≠ 0)
      (selected : Fin 2 → Fin p.G.modes) (E : Finset CoefficientRgEdge)
      (Q : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
    let O := S.P.O p.i p.y
    let A := movingNativeChart O
    let T := p.toNativeTrajectory hm critical
    let D := physicalNativeShellChart A
    let V := p.kernel hw
    let u := PhysicalT2BulkHistory.state A V
    let g := PhysicalT2BulkHistory.shells A V
    let input := PhysicalT2BulkHistory.input A V
    let s := infraredScale D.shell
    let J := p.frame.J
    let G := p.G
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT G p.frame
      O (S.P.cut p.i) rUV G.sites E
    let disp := rgDressedFourierDispersion (sourceFastSetup (S.P.fast p.i) p.y)
    let Δ := physicalT3NativeVacuumDensity (F.D.slice β) β p.ξ.val S.P p.i p.y V u S.ρ cgDensity
    T.IsMatched → ‖jetAdaptedMomentumInverse D‖ ≤ I → ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
    S.H.val ^ 2 / 4 ≤ (p.T.scale : ℝ) → 2 * S.H.val < (p.T.scale : ℝ) →
    ∀ {δ e : ℝ}, 0 ≤ δ → δ ≤ ε → 0 ≤ e → e ≤ e₀ →
    (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
    (∀ j, SourceRGShellBounds D j (κ + cap) c₁ cΓ (g j)) →
    (∀ j, (input j).normAt (κ + cap) ρ (s j) ≤ ENNReal.ofReal (M * δ)) →
    ∀ (h₀ : (input 0).FiniteAt κ ρ (s 0))
      (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice p.T)),
    GrassmannEven (UV 0) → WitnessGridChartBalanced U₀ →
    ExteriorAlgebra.map (G.projection D 0) (physicalT3NativeRegularPrepared G A u (UV 0) 0) =
      ExteriorAlgebra.map (G.projection D 0) (G.read D κ ρ 0 U₀) →
    ‖U₀ - G.periodize D hκ.le hρ 0 (input 0) h₀‖ ≤
      Buv * δ * Real.exp (-rateUV * Real.sqrt ((p.T.scale : ℝ) * s 0)) →
    ∀ {R Berr Bmass c Cdet η : ℝ},
    S8StoppedTerminalChartAt G A u J selected (UV) Q lo κ ρChart R Bmass Berr c →
    Cchart * ‖Q‖ ≤ ηterm →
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
  obtain ⟨e₀, Ckin, Creg, ε, Cchart, ηterm, Cterm, he₀,
    hCkin, hCreg, hε, hCchart, hηterm, hCterm, hVac⟩ :=
    s8Stopped_rawVacuum_of_selectedScaleCaps_and_quarticBound S hL hP hlo hI hκ hc₁ hcΓ
      hcap hM hBuv hRateUV hρ hρChart hDensityGram hDegree
  refine ⟨e₀, Ckin, Creg, ε, Cchart, ηterm, Cterm, he₀,
    hCkin, hCreg, hε, hCchart, hηterm, hCterm, ?_⟩
  intro hs
  obtain ⟨Cuv, hCuv, hVac⟩ := hVac hs
  refine ⟨Cuv, hCuv, hVac.mono ?_⟩
  intro β hVac hβ
  obtain ⟨Nuv, hVac⟩ := hVac hβ
  refine ⟨Nuv, ?_⟩
  intro N p hNu hw hm critical rUV hr selected E Q O A T D V u g input s J G UV disp Δ
    hMatch hInv hInvA hLarge hLargeKin δ e hδ hδε he heSmall hQuartic hShell hMass
    h₀ U₀ hEven hBal hRead hSeed R Berr Bmass c Cdet η hChart hSmall mode det size hBudget hLow hHigh
  obtain ⟨hz, hGuards⟩ :=
    s8Stopped_comparisonVacuumGuards_of_matched_and_degree p hm critical hρ hDegree hMatch
  exact hVac p hNu hw rUV rUV hr hr selected E Q hInv hInvA hLarge hLargeKin hδ hδε he
    heSmall hQuartic hShell hMass (fun j => (hGuards j).1) (fun j => (hGuards j).2.1)
    (fun j => (hGuards j).2.2) h₀ U₀ hEven hBal hRead hSeed hChart (hz J) hSmall hBudget hLow hHigh

end TiltedIsing.Impl.RG.Packet3

end
