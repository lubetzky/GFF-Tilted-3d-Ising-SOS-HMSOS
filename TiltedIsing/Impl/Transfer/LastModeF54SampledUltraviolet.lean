-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalFullChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalCompensation
import TiltedIsing.Impl.RG.FirstStepFamilyRows
import Mathlib.Tactic

/-! # The compensated ultraviolet seed for the sampled history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology ComplexConjugate FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- At the common physical scale, the actual ultraviolet logarithm
including its vacuum and diagonal compensation restarts on the sampled
retained grid. The incoming error against the same compensated planar
endpoint is uniform over the weights and their recorded exterior cutoffs. The endpoint
may use the packing supplied by the matched member
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledUltravioletSeed_uniform_of_cutoffInterval
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {I : Type*} (K : Set NormalizedLiquidWeight) (weightOf : I → K)
    (family : I → DressedDispersionSourceFastFamily)
    (cutOf : I → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (constants : I → FirstStepFamilyConstants) (hi : ℝ)
    (hConstants : ∀ i, (constants i).ordinaryMass = C₁.ordinaryMass ∧
      (constants i).rowExponent = C₁.rowExponent ∧ (constants i).rowMass = C₁.rowMass ∧
      (constants i).externalExponent = C₁.externalExponent ∧
      (constants i).externalMass = C₁.externalMass)
    (r : ℝ) (hr : 0 < r)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.val = (constants w).scale ∧
      C₁.scale ≤ (cutOf w).cutoff.d.val ∧ (cutOf w).cutoff.d.val ≤ hi)
    (p extMass extRate : ℝ) (hp : 0 < p) (hExtMass : 0 < extMass) (hExtRate : 0 < extRate)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ extRate * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        extMass * r ^ (j : ℕ))
    (hmargin : r * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt hi ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (hRegularCost : ∀ i, r * lastMode_ultravioletExteriorCost (constants i) *
      Real.sqrt (constants i).scale ≤ p / 128)
    (hPlanarCost : ∀ i, firstStepFamilyExternalCostConstant (constants i) (2 * Real.exp 1 * r) *
      Real.sqrt (constants i).scale ≤ p / 32) :
    ∃ (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
    ∀ (w : I) {ι : Type*} (D : FirstStepFamilyData ι (constants w)), D.weights = (weightOf w).val.toLiquidHoneycombWeights →
    let cut := cutOf w
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out →
    ∀ (P : AdaptedInfraredCutoffData),
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    let hs := div_pos P.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ (0 : ℕ))
    s = setup.s0.val →
    (∀ ν, p₀ ν = physicalDispersionPointCoordinates setup ν) →
    (∀ q, P.A q = physicalDispersionCoordinateMap setup q) →
    (∀ q, P.shell.chi q = setup.chi q) →
    ∀ (packingScale : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (a₁ c₁ radius : {x : ℝ // 0 < x})
      (hsep : ∀ ν ν', ν ≠ ν' → 2 * radius.val < momentumTorusDistance (p₀ ν) (p₀ ν'))
      (hK : anchoredKernelNorm
        (movingFirstStepSignedKernel Q D packingScale packing 1 sites member) a₁ c₁ ≠ ⊤),
    let bulk := (movingFirstStepPhysicalInteraction Q packingScale packing D member sites
      a₁ c₁ radius p₀ hsep hK).toJetKernel
    let compensated := coefficientRgCompensatedInitialInteraction bulk setup.s0.val setup.y
    ∀ (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ), 2 * ρ * Real.sqrt s ≤ r →
      κ * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    ∀ (hbulk : bulk.FiniteAt κ ρ s) (hcomp : compensated.FiniteAt κ ρ s),
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p₀ θ
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (α i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α i.succ).1))⁻¹
        else τ (infraredLabelFlavor (α i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ ν z, ‖τ ν z‖ = 1) (hphase : ∀ n α i x, ‖phase n α i x‖ = 1)
      {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid Γ),
    let chart := S.ultravioletSignedSameGridChart β ξ hT cut r out p₀ κ ρ s hρ hs
    let U₀ := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (chart + lastMode_compensatingChart Γ τ κ ρ s setup)
    let W := ∑' j, log j
    let uvLog := grassmannScalarPart d W
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p₀
    let initialLog :=
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ) (W - uvLog • 1) +
        bilinearForm m (Matrix.diagonal fun i =>
          witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹))
    let active := Finset.univ.filter (fun i =>
      adaptedInfraredCutoff P 0 (finiteVolumeBBFGridMomentum Γ τ (grid i)) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ p₀ τ grid κ ρ s
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - compensated.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  let Ccol := 3 * Real.exp rowRadius * rowMass
  have hCcol : 0 < Ccol := by dsimp only [Ccol]; positivity
  have hcolumns (w : I) : LastModeMovingFastBounds (family w) rowRadius Ccol Cfast := by
    refine ⟨hrowRadius, hCcol, hCfast.le, ?_, ?_⟩
    · intro z wt n t support j f
      obtain ⟨hsum, hbound⟩ := hrow w z
      obtain ⟨hcol, hcost⟩ := firstStepFamilyBlackKernel_weightedL1_le support wt _ j
        rowRadius hrowRadius.le hsum
      exact ⟨hcol, hcost.trans (mul_le_mul_of_nonneg_left hbound (by positivity))⟩
    · intro z k hk
      exact hfast w z k (by simpa only [physicalMomentumFundamentalSquare, momentumSquare] using hk)
  obtain ⟨L, matching, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hcompare⟩ :=
    lastMode_movingUltraviolet_physicalChartError_uniform_of_cutoffInterval A hexistence hparity
      K weightOf family cutOf C₁ constants hi hConstants r hr hcut p extMass extRate hp hExtMass hExtRate hpress hexterior
      hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
      rowRadius Ccol hrowRadius hCcol hcolumns sites hRegularCost hPlanarCost
  refine ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, ?_⟩
  filter_upwards [hcompare] with β hcompare
  intro hβ
  obtain ⟨N, hcompare⟩ := hcompare hβ
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hN w ι D hw cut y hy₀ hy₁ hy₂ S member hF hbare hf hm d out
    log hlog htuple P setup p₀ s hs hscale hcenter hcoord hprofile packingScale packing a₁ c₁ radius
    hsep hK bulk compensated κ ρ hκ hρ hradius hweight hbulk hcomp Γ θ τ phase hτ hphase m grid
    chart U₀ W uvLog φ initialLog active project read decay
  let M := matching D.weights
  have hcutoff (q : ℝ × ℝ) : adaptedInfraredCutoff P 0 q = physicalDispersionAdaptedCutoff setup q := by
    unfold adaptedInfraredCutoff physicalDispersionAdaptedCutoff
    rw [show infraredScale P.shell 0 = setup.s0.val from hscale, map_smul, hcoord, hprofile]
    congr 1
    apply Prod.ext <;> simp [div_eq_mul_inv, mul_comm]
  obtain ⟨hbalanced, hreadout, _, _⟩ :=
    S.ultravioletSignedSameGridSeed_of_chart_and_summable hβ hξ P hcenter hcutoff
      hT cut r out grid κ ρ hρ hlog hτ
  refine ⟨hbalanced, hreadout, ?_⟩
  have hnorm := S.compensatedOuterChartNorm_eq_physicalError_of_seed Q packingScale packing D member
    sites p₀ a₁ c₁ radius hsep hK hT cut ⟨r, hr⟩ out κ ρ s hκ hρ hs hlog hτ hphase hbulk hcomp
  have herr := hcompare ξ hξ Q T hT hN w D hw y hy₀ hy₁ hy₂ S member hF hbare hf hm out
    hlog htuple p₀ κ ρ s hρ hs hradius hweight
  dsimp only at hnorm herr
  rw [lastMode_movingSignedKernel_eq_of_patchChoice Q L packingScale M packing D member r sites] at herr
  change ENNReal.ofReal ‖U₀ - compensated.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤ _
  rw [hnorm]
  exact herr

set_option backward.isDefEq.respectTransparency false in
/-- At the common physical scale, the actual ultraviolet logarithm
including its vacuum and diagonal compensation restarts on the sampled
retained grid. The incoming error against the same compensated planar
endpoint is uniform over the weights and uses one radius. The endpoint
may use the packing supplied by the matched member
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledUltravioletSeed_uniform_of_compactCharts
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 < r)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (p extMass extRate : ℝ) (hp : 0 < p) (hExtMass : 0 < extMass) (hExtRate : 0 < extRate)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ extRate * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        extMass * r ^ (j : ℕ))
    (hmargin : r * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt C₁.scale ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ p / 32) :
    ∃ (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
    ∀ (w : K) {ι : Type*} (D : FirstStepFamilyData ι C₁), D.weights = w.val.toLiquidHoneycombWeights →
    let cut := cutOf w
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out →
    ∀ (P : AdaptedInfraredCutoffData),
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    let hs := div_pos P.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ (0 : ℕ))
    s = setup.s0.val →
    (∀ ν, p₀ ν = physicalDispersionPointCoordinates setup ν) →
    (∀ q, P.A q = physicalDispersionCoordinateMap setup q) →
    (∀ q, P.shell.chi q = setup.chi q) →
    ∀ (packingScale : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (a₁ c₁ radius : {x : ℝ // 0 < x})
      (hsep : ∀ ν ν', ν ≠ ν' → 2 * radius.val < momentumTorusDistance (p₀ ν) (p₀ ν'))
      (hK : anchoredKernelNorm
        (movingFirstStepSignedKernel Q D packingScale packing 1 sites member) a₁ c₁ ≠ ⊤),
    let bulk := (movingFirstStepPhysicalInteraction Q packingScale packing D member sites
      a₁ c₁ radius p₀ hsep hK).toJetKernel
    let compensated := coefficientRgCompensatedInitialInteraction bulk setup.s0.val setup.y
    ∀ (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ), 2 * ρ * Real.sqrt s ≤ r →
      κ * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    ∀ (hbulk : bulk.FiniteAt κ ρ s) (hcomp : compensated.FiniteAt κ ρ s),
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p₀ θ
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (α i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α i.succ).1))⁻¹
        else τ (infraredLabelFlavor (α i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ ν z, ‖τ ν z‖ = 1) (hphase : ∀ n α i x, ‖phase n α i x‖ = 1)
      {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid Γ),
    let chart := S.ultravioletSignedSameGridChart β ξ hT cut r out p₀ κ ρ s hρ hs
    let U₀ := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (chart + lastMode_compensatingChart Γ τ κ ρ s setup)
    let W := ∑' j, log j
    let uvLog := grassmannScalarPart d W
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p₀
    let initialLog :=
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ) (W - uvLog • 1) +
        bilinearForm m (Matrix.diagonal fun i =>
          witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹))
    let active := Finset.univ.filter (fun i =>
      adaptedInfraredCutoff P 0 (finiteVolumeBBFGridMomentum Γ τ (grid i)) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ p₀ τ grid κ ρ s
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - compensated.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, H⟩ :=
    lastMode_sampledUltravioletSeed_uniform_of_cutoffInterval
      A hexistence hparity K id family cutOf C₁ (fun _ => C₁) C₁.scale
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) r hr
      (fun w => ⟨(hcut w).1, (hcut w).2.1, (hcut w).2.2, (hcut w).2.2.ge, (hcut w).2.2.le⟩)
      p extMass extRate hp hExtMass hExtRate hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
      sites (fun _ => hRegularCost) (fun _ => hPlanarCost)
  refine ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, ?_⟩
  filter_upwards [H] with β H
  intro hb
  obtain ⟨N, hN⟩ := H hb
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hsize w ι D hw cut y hy₀ hy₁ hy₂ S m hF hbare hfast _hd hExt d out
  exact hN ξ hξ Q T hT hsize w D hw y hy₀ hy₁ hy₂ S m hF hbare hfast hExt out

end TiltedIsing.Impl.Transfer
