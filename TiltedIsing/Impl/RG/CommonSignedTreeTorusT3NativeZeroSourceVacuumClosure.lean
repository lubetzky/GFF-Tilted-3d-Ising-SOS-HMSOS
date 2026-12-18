-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularClosure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVVacuumMember
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm
import Mathlib.Tactic

/-! # Native signed vacuum comparison from the prepared ultraviolet chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable section

local instance nativeVacuumClosureRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

private theorem nativeVacuum_degreeReserves (ζ : ℂ) (ρ cΓ cGram : ℝ) (hρ : 0 < ρ)
    (hNear : ‖ζ - 1‖ ≤ 1 / 96) (hPlanar : 16 * Real.sqrt cΓ ≤ ρ)
    (hGrid : 50 * Real.sqrt cGram ≤ ρ) :
    (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / ρ)) ≤ 1 := by
  have hNorm : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have h := norm_add_le ζ (-(ζ - 1))
    rw [show ζ + -(ζ - 1) = 1 by ring, norm_one, norm_neg] at h
    linarith
  have hSqrt : (7 / 5 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hInv : 1 / Real.sqrt (2 * ‖ζ‖) ≤ 5 / 7 :=
    (div_le_iff₀ (by linarith only [hSqrt])).mpr (by linarith only [hSqrt])
  have hTerm : Real.sqrt cΓ / ρ ≤ 1 / 16 := (div_le_iff₀ hρ).mpr (by linarith only [hPlanar])
  have hTerm' : Real.sqrt cGram / ρ ≤ 1 / 50 := (div_le_iff₀ hρ).mpr (by linarith only [hGrid])
  constructor
  · rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div]
    linarith only [hInv, hTerm]
  · linarith only [hInv, hTerm']

/-- On a supplied packet with the planar bounds, the size
threshold is common to the ultraviolet and regular comparisons. The
prepared ultraviolet chart is the finite-volume input to the regular
induction, which produces the terminal chart on the same history and
with the same selected modes. The full scalar retains the complex
Fourier phase and both cancelling field factors. The prepared bulk
norm bound gives the common activity for the ratio estimates. -/
theorem physicalT3_nativeSignedVacuum_on_member_of_uvSeed_and_planarBounds
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    (support H lo hi I c₁ cΓ : ℝ)
    (hSupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi)
    (hI : 1 ≤ I) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ cap > 0,
    ∀ (κ ρ space M Bseed rate : ℝ)
      (hκ : 0 < κ) (hρ : 2 ≤ ρ) (hSpace : 0 < space) (hM : 0 ≤ M)
      (hBseed : 0 ≤ Bseed) (hRate : 0 < rate),
    16 * Real.sqrt cΓ ≤ ρ → 50 * Real.sqrt cGram ≤ ρ →
    ∃ δ₀ > 0, ∃ Cu > 0,
    ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∃ Cr > 0, ∀ᶠ β : ℝ in atTop, let Fβ := F.slice β
    ∀ (hβ : β ∈ Fβ.betaRange) (δ : ℝ), 0 < δ → δ ≤ δ₀ → ∃ N₀ : ℕ,
    ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ Fβ.parameterRange)
      (Q : RGCoefficientSplitCertificate Fβ β hβ ξ hξ)
      (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let O := P.O i y
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let setup := sourceFastSetup (P.fast i) y
    let dispersion := rgDressedFourierDispersion setup
    (∀ k, dispersion k = 0 ↔ k = rgFourierProjection (A.shell.p 0) ∨
      k = rgFourierProjection (A.shell.p 1)) →
    ∀ (V : JetKernel A.shell.p)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
    PhysicalT3ReferenceHistory A V u →
    let input := PhysicalT2BulkHistory.input A V
    let g := PhysicalT2BulkHistory.shells A V
    let radius := infraredScale D.shell
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    (∀ j, SourceRGShellBounds D j (κ + space) c₁ cΓ (g j)) →
    (∀ j, (input j).normAt (κ + space) ((5/4) * ρ) (radius j) ≤ ENNReal.ofReal (M * δ)) →
    let uvBulk := physicalT3NativeUVPlanarOrder Fβ β ξ i.val (physicalVacuumNativeLatticeRow (P.fast i) y O 0)
    let z j := KernelChart.z (u j).1
    let Z := criticalComplexCumulativeNormalization z
    let Δ := (physicalT3NativeUVJetDensity O setup + ∑' k, uvBulk k) +
      (∑' j, ∑' k, witnessLastModePlanarVacuumOrder D (g j) ρ (radius j) cGram k (input j)) +
      ((2 * Real.pi)^2 : ℝ)⁻¹ * ∑' j, physicalT3NativeKineticDensity A z Z j
    ∀ {T : RGTorusShape} (hT : T ∈ Fβ.tori), N₀ ≤ T.scale → rgTorusShapeNorm T ≤ H →
    ∀ (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
      (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
      (r : ℝ) (selected : Fin 2 → Fin G.modes),
    hf ▸ frame.member = y → r ≠ 0 →
    let J := frame.J
    PhysicalT3TerminalGeometry G A u selected J lo hi →
    2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
      dist (rgFourierProjection (A.shell.p 0)) (rgFourierProjection (A.shell.p 1)) →
    let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      dispersion (mode 0) (mode 1)
    det ≠ 0 →
    let UV := physicalTorusCompensatedUVPolynomial Fβ β ξ hT G frame O (P.cut i) r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    let proj := ExteriorAlgebra.map (G.projection D 0)
    ∀ (h₀ : (input 0).FiniteAt κ ρ (radius 0)) (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
    WitnessGridChartBalanced U₀ →
    proj (physicalT3NativeRegularPrepared G A u UV 0) = proj (G.read D κ ρ 0 U₀) →
    ‖U₀ - G.periodize D hκ.le (by linarith) 0 (input 0) h₀‖ ≤
      Bseed * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * radius 0)) →
    let W₀ := physicalT3NativeStoppedPolynomial G A u J selected UV
    let aug := grassmannScalarPart 2 W₀
    let bare w := (T.scale : ℂ) *
      (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + z J))
    let ZJ := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
    let phase := (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹
    ZJ ≠ 0 ∧ (ZJ ^ 2)⁻¹ * (ZJ / (T.scale : ℂ)) ^ 2 = ((T.scale : ℂ)^2)⁻¹ ∧ aug ≠ 0 ∧
    (∃ rem : ℂ, ‖rem‖ ≤ Cr * δ ∧
      rgBerezin Fβ β hβ ξ hξ T hT i.val G.twist hy.1 (fun _ => 0) =
        phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) * (ZJ ^ 2)⁻¹ * (ZJ / (T.scale : ℂ)) ^ 2 *
          det * Complex.exp rem * berezin 2 (aug⁻¹ • W₀)) ∧
    (∃ up um v : ℂ,
      aug⁻¹ • W₀ = NormedSpace.exp ((bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
        v • (pair 0 0 * pair 1 1)) ∧ ‖up‖ + ‖um‖ + ‖v‖ ≤ Cu * δ) := by
  intro cGram
  obtain ⟨capVac, hCapVac, hVac⟩ :=
    physicalT3_nativeSignedVacuum_on_member_of_orderAndChartBounds support H lo hi
      hSupport hH hlo hhi
  obtain ⟨capUv, hCapUv, hUv⟩ := physicalT3_nativeUVVacuum_on_member F hexistence hparity W hSupport hH hlo
  obtain ⟨capRatio, e₀, _, hCapRatio, he₀, _, hRatio⟩ :=
    physicalT3_nativeReferenceRatio_le_of_quarticBound support hSupport
  refine ⟨min (min capVac capUv) capRatio, lt_min (lt_min hCapVac hCapUv) hCapRatio, ?_⟩
  intro κ ρ space M Bseed rate hκ hρ hSpace hM hBseed hRate hPlanarReserve hGridReserve
  have hρpos : 0 < ρ := by linarith
  obtain ⟨Cterm, Creg, _, ε, hCterm, hCreg, _, hε, hReg⟩ :=
    physicalT3_nativeRegularVacuum_of_uvSeed_and_planarBounds
      κ H lo hi I c₁ cΓ space M Bseed rate hκ hH hlo hhi hI hc₁ hcΓ hSpace hM hBseed hRate ρ hρpos
  obtain ⟨δVac, hδVac, Cu, hCu, hVac⟩ :=
    hVac κ ρ M 1 Creg Cterm hκ hρ hM zero_le_one hCreg.le hCterm.le
  let m := 24 * M / ρ ^ 4
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hm₁ : 0 < m + 1 := by positivity
  refine ⟨min (min ε δVac) (e₀ / (m + 1)),
    lt_min (lt_min hε hδVac) (div_pos he₀ hm₁), Cu, hCu, ?_⟩
  intro s b P hCap
  obtain ⟨Cr, hCr, hVacP⟩ := hVac W s b P ((hCap.trans (min_le_left _ _)).trans (min_le_left _ _))
  obtain ⟨_, _, hUvP⟩ := hUv P ((hCap.trans (min_le_left _ _)).trans (min_le_right _ _))
  refine ⟨Cr, hCr, ?_⟩
  filter_upwards [hUvP] with β hUvβ
  intro Fβ hβ δ hδ hδ₀
  obtain ⟨NUv, hUvN⟩ := hUvβ hβ δ hδ
  obtain ⟨n, hn⟩ := exists_nat_ge (max (H^2 / 4) (max (2 * H + 1) δ⁻¹))
  refine ⟨max NUv n, ?_⟩
  intro ξ hξ Q i y O A D setup dispersion hZero V u hHist input g radius hInv hShell hMass
    uvBulk z Z Δ T hT hN hShape G hy frame hf r selected hMember hr J hGeo hSep mode det
    hDet UV proj h₀ U₀ hBal₀ hRead₀ hSeed W₀ aug bare ZJ phase
  have hN' : (n : ℝ) ≤ T.scale := by exact_mod_cast (le_max_right NUv n).trans hN
  have hRegularSize : H^2 / 4 ≤ (T.scale : ℝ) := (le_max_left _ _).trans (hn.trans hN')
  have hSize : 2 * H < (T.scale : ℝ) :=
    (lt_add_one _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans (hn.trans hN')))
  have hMesh : (T.scale : ℝ)⁻¹ ≤ δ :=
    (inv_le_comm₀ (by positivity) hδ).mpr ((le_max_right _ _).trans ((le_max_right _ _).trans (hn.trans hN')))
  have hSetup : sourceFastSetup frame.family frame.member = setup := by
    cases frame with
    | mk family member discarded length depth q scale hScale =>
      change family = P.fast i at hf
      subst family
      change member = y at hMember
      subst member
      rfl
  obtain ⟨hBulk, hDiff, hDiffBound, hVacUV, _⟩ := hUvN ξ hξ Q i y hT
    ((le_max_left _ _).trans hN) hShape G hy frame hf hMember r hr
  have hEven : GrassmannEven UV :=
    physicalTorusCompensatedUVPolynomial_even Fβ β ξ hT G frame O (P.cut i) r G.sites ∅ 0
  have hIn (j : ℕ) : (input j).normAt κ ρ (radius j) ≤ ENNReal.ofReal (M * δ) := by
    have hs : 0 ≤ radius j := div_nonneg D.shell.dStar.property.le (by positivity)
    exact ((JetKernel.normAt_le_of_spatialWeight_le (input j) (ρ := ρ) (s := radius j) hs
      (by linarith : κ ≤ κ + space)).trans
      (JetKernel.normAt_le_of_degreeWeight_le (input j) (κ := κ + space) (s := radius j)
        hs hρpos.le (by linarith : ρ ≤ (5/4) * ρ))).trans (hMass j)
  have hFin (j : ℕ) : (input j).FiniteAt κ ρ (radius j) := (hIn j).trans_lt ENNReal.ofReal_lt_top
  have hNorm (j : ℕ) : ((input j).normAt κ ρ (radius j)).toReal ≤ M * δ :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM hδ.le) (hIn j)
  obtain ⟨he, hActivity⟩ := hHist.quartic_le_of_inputNorm hκ hρpos hM hδ.le hFin hNorm
  have heBound : m * δ ≤ e₀ := by
    have h := (le_div_iff₀ hm₁).mp (hδ₀.trans (min_le_right _ _))
    rw [mul_comm δ] at h
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans h
  let ζ := PhysicalT2BulkHistory.divisor A V
  have hNear (j : ℕ) : ‖ζ j - 1‖ ≤ 1 / 96 := by
    change ‖1 + KernelChart.z (PhysicalT2BulkHistory.state A V (j+1)).1 - 1‖ ≤ 1 / 96
    rw [← hHist.eq_state (j+1), add_sub_cancel_left]
    exact (hRatio W s b P (hCap.trans (min_le_right _ _)) i y V u hHist (m * δ) he heBound
      hActivity (j+1)).2.le
  have hReserve j := nativeVacuum_degreeReserves (ζ j) ρ cΓ cGram hρpos (hNear j) hPlanarReserve hGridReserve
  obtain ⟨hOrders, _, hRegBound, U, hBal, hU, hRead⟩ :=
    hReg A V u hHist hInv δ hδ.le ((hδ₀.trans (min_le_left _ _)).trans (min_le_left _ _)) hShell hMass
      hNear (fun j => (hReserve j).1) (fun j => (hReserve j).2)
      G UV hEven _ hVacUV J selected hGeo hShape hRegularSize h₀ U₀ hBal₀ hRead₀ hSeed
  obtain ⟨hZJ, hCancel, hAug, hRem, hSigned, hAct⟩ := hVacP i y hZero V u hHist δ hδ.le
    ((hδ₀.trans (min_le_left _ _)).trans (min_le_right _ _)) hFin hNorm uvBulk cGram hBulk hβ hξ hT hShape hSize hMesh
    G hy frame r selected hSetup hr hGeo hSep hDet hDiff (by simpa only [one_mul] using hDiffBound)
    hOrders hRegBound U hBal hU hRead
  exact ⟨hZJ, hCancel, hAug, ⟨_, hRem, hSigned⟩, hAct⟩

end

end TiltedIsing.Impl.RG.Packet3
