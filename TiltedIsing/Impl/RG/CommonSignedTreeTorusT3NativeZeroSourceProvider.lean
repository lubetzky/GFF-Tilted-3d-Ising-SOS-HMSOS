-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceBulkShells
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumClosure
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceFrame
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSpectrum
import Mathlib.Tactic

/-! # The native zero-source provider on a common prepared history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

noncomputable section

/-- The generated history on the corrected endpoint obeys the native
terminal contract at every depth. -/
theorem PhysicalT3ReferenceHistory.generated (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) :
    PhysicalT3ReferenceHistory A V (PhysicalT2BulkHistory.state A V) :=
  ⟨rfl, fun _ => rfl⟩

/-- The twist-independent native bulk vacuum density on the supplied history.
The three terms are the cutoff-zero density, the ordinary regular vacuum density
and the kinetic log density (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def physicalT3NativeVacuumDensity
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    (V : JetKernel (movingNativeChart (P.O i y)).shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i y)) false) j)
    (ρ cGram : ℝ) : ℂ :=
  let O := P.O i y
  let A := movingNativeChart O
  let D := physicalNativeShellChart A
  let g := PhysicalT2BulkHistory.shells A V
  let input := PhysicalT2BulkHistory.input A V
  let radius := infraredScale D.shell
  let uvBulk := physicalT3NativeUVPlanarOrder F β ξ i.val (physicalVacuumNativeLatticeRow (P.fast i) y O 0)
  let z j := KernelChart.z (u j).1
  let Z := criticalComplexCumulativeNormalization z
  (physicalT3NativeUVJetDensity O (sourceFastSetup (P.fast i) y) + ∑' k, uvBulk k) +
    (∑' j, ∑' k, witnessLastModePlanarVacuumOrder D (g j) ρ (radius j) cGram k (input j)) +
    ((2 * Real.pi)^2 : ℝ)⁻¹ * ∑' j, physicalT3NativeKineticDensity A z Z j

/-- The quantitative UV input to the native vacuum induction. The comparison
is in the weighted finite-volume chart, with the same slow projection and
the independently periodized prepared planar input (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def PhysicalT3NativePreparedUVSeed
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    (V : JetKernel (movingNativeChart O).shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (Bseed rate δ : ℝ) : Prop :=
  let A := movingNativeChart O
  let D := physicalNativeShellChart A
  let radius := infraredScale D.shell 0
  let input := PhysicalT2BulkHistory.input A V 0
  let proj := ExteriorAlgebra.map (G.projection D 0)
  ∃ (r : ℝ) (h₀ : input.FiniteAt κ ρ radius)
    (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
    r ≠ 0 ∧ WitnessGridChartBalanced U₀ ∧
    proj (physicalT3NativeRegularPrepared G A u
      (physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites ∅ 0) 0) =
      proj (G.read D κ ρ 0 U₀) ∧
    ‖U₀ - G.periodize D hκ hρ 0 input h₀‖ ≤
      Bseed * δ * Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * radius))

/-- The cutoff-zero preparation depends on the packet family and its dressed
member. Changing the later stopping data has no effect on this chart estimate. -/
theorem physicalT3_nativePreparedUVSeed_iff_of_frame
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame frame' : LastModeMovingCoordinates T G.twist)
    (hf : frame.family = frame'.family) (hy : hf ▸ frame.member = frame'.member)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff)
    (V : JetKernel (movingNativeChart O).shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (Bseed rate δ : ℝ) :
    PhysicalT3NativePreparedUVSeed F β ξ hT G frame O cut V u hκ hρ Bseed rate δ ↔
      PhysicalT3NativePreparedUVSeed F β ξ hT G frame' O cut V u hκ hρ Bseed rate δ := by
  cases frame with
  | mk family member n order J q scale hScale =>
    cases frame' with
    | mk family' member' n' order' J' q' scale' hScale' =>
      change family = family' at hf
      subst family'
      change member = member' at hy
      subst member'
      rfl

private theorem nativeZeroSource_ratios_of_prefix
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (hHist : PhysicalT3ReferenceHistory A V u) (hz : ∀ j, ‖KernelChart.z (u j).1‖ ≤ 1 / 4) :
    (∀ j k, ‖physicalShellRatio (u j).1 k‖ ≤ 1 / 4) ∧
      ∀ j, criticalComplexCumulativeNormalization (physicalShellRatio (u j).1) j ≠ 0 := by
  have hAll (j k : ℕ) : ‖physicalShellRatio (u j).1 k‖ ≤ 1 / 4 := by
    by_cases hk : k ≤ j
    · rw [hHist.scalar_prefix.2 j k hk]
      exact hz k
    · norm_num [physicalShellRatio, hk]
  refine ⟨hAll, ?_⟩
  have hZ (j : ℕ) : criticalComplexCumulativeNormalization (fun k => KernelChart.z (u k).1) j ≠ 0 := by
    induction j with
    | zero => exact one_ne_zero
    | succ j ih =>
      rw [criticalComplexCumulativeNormalization]
      refine mul_ne_zero ih fun h => ?_
      have hj := hz (j + 1)
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hj
      norm_num at hj
  intro j
  rw [hHist.scalar_normalization j j le_rfl]
  exact hZ j

/-- The signed native zero-source comparison with the deleted determinant,
on the same prepared planar history and ultraviolet chart. The stopping
window, chart scale cap and native Gram bounds precede the member.
The working weights and ultraviolet rate can use that member's spatial
budget. The common size threshold precedes slope, weight and twist. -/
theorem physicalT3_nativeZeroSource_on_member_of_uvSeed_and_planarBounds
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    (support H : ℝ)
    (hSupport : 0 < support) (hH : 0 < H) (hShapeFamily : F.shapeConstant ≤ H) :
    ∃ lo > 0, ∃ κCap I c₁ cΓ : ℝ, 0 < κCap ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ cap > 0,
    ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    (∀ i, s.val ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) →
    (∀ i, b ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) →
    ∀ (κ ρ space M Bseed rate : ℝ) (hκ : 0 < κ) (hρ : 2 ≤ ρ),
    0 < space → κ + space ≤ κCap → 0 ≤ M → 0 ≤ Bseed → 0 < rate →
    16 * Real.sqrt cΓ ≤ ρ → 50 * Real.sqrt cGram ≤ ρ →
    ∀ (Cd cd : ℝ), 0 < Cd → 0 < cd →
    ∃ Cdet A S g Cr Cu Cq K L : ℝ, 0 < Cdet ∧ 0 ≤ A ∧ 0 < S ∧ 0 < g ∧
      S ≤ min (g / 2) (g ^ 2 / 8) ∧ 0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop, let Fβ := F.slice β
    ∀ (hβ : β ∈ Fβ.betaRange) (Nseed : ℕ), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ Fβ.parameterRange)
      (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let O := P.O i y
    let A₀ := movingNativeChart O
    let D := physicalNativeShellChart A₀
    let δ := coefficientRgMovingScale Cd cd β
    ∀ (V : JetKernel A₀.shell.p)
      (u : (j : ℕ) → KernelState (physicalKernelChart A₀ false) j),
    PhysicalT3ReferenceHistory A₀ V u →
    (∀ j, (PhysicalT2BulkHistory.input A₀ V j).normAt (κ + space) ((5/4) * ρ)
      (infraredScale D.shell j) ≤ ENNReal.ofReal (M * δ)) →
    (∀ {T : RGTorusShape} (hT : T ∈ Fβ.tori), Nseed ≤ T.scale → rgTorusShapeNorm T ≤ H →
      ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
      ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
        hf ▸ frame.member = y ∧
        PhysicalT3NativePreparedUVSeed Fβ β ξ hT G frame O (P.cut i) V u
          (ρ := ρ) hκ.le (by linarith) Bseed rate δ) →
    let Δ := physicalT3NativeVacuumDensity Fβ β ξ P i y V u ρ cGram
    let setup := sourceFastSetup (P.fast i) y
    let p := hmsosTunedDressedPressure setup + Δ.re
    let B := Cdet * Real.exp 1
    let c := B⁻¹ * (g ^ 2 / 8)
    let C := 4 * (B * ((A + S) ^ 2 + S) + 1)
    PhysicalT3NativeZeroSourceAt hβ hξ P i y Δ u H lo (2 * lo) 1 Cdet A S g Cd cd Cr Cu Cq K L N₀ ∧
      0 < c ∧ HmsosTunedBulkNormalizationAt hβ hξ i.val N₀ c C p ∧
      HmsosTunedBoundaryProductAt hβ hξ i.val setup N₀ L Cd cd Δ p := by
  obtain ⟨capFrame, hCapFrame, lo, hlo, hFrame⟩ :=
    physicalT3_nativeFrame_uniform_on_member_of_separation support H hSupport hH
  obtain ⟨capShell, e₀, κCap, I, c₁, cΓ, hCapShell, he₀, hκCap, hI, hc₁, hcΓ, hPlanarShell⟩ :=
    physicalT3_nativeBulkShells_of_quarticBound support hSupport
  refine ⟨lo, hlo, κCap, I, c₁, cΓ, hκCap, hI, hc₁, hcΓ, ?_⟩
  intro cGram
  obtain ⟨capVac, hCapVac, hVac⟩ :=
    physicalT3_nativeSignedVacuum_on_member_of_uvSeed_and_planarBounds F hexistence hparity W
      support H lo (2 * lo) I c₁ cΓ hSupport hH hlo (by positivity) hI hc₁ hcΓ
  obtain ⟨NRec, hRec⟩ := physicalT3_fourCharacterReconstruction_of_shape hparity H
  refine ⟨min (min capFrame capVac) capShell, lt_min (lt_min hCapFrame hCapVac) hCapShell, ?_⟩
  intro s b P hCap hs hb κ ρ space M Bseed rate hκ hρ hSpace hκle hM hBseed hRate
    hPlanarReserve hGridReserve Cd cd hCd hcd
  obtain ⟨δ₀, hδ₀, Cu, hCu, hVac⟩ :=
    hVac κ ρ space M Bseed rate hκ hρ hSpace hM hBseed hRate hPlanarReserve hGridReserve
  obtain ⟨Cr, hCr, hVac⟩ := hVac P ((hCap.trans (min_le_left ..)).trans (min_le_right ..))
  obtain ⟨NFrame, hFrame⟩ := hFrame P ((hCap.trans (min_le_left ..)).trans (min_le_left ..))
  obtain ⟨c, U, Cdet, hc, hU, hCdet, NDet, hSpectrum⟩ :=
    physicalT3_nativeSpectrum_of_exactZeroGuards P H hH hs hb
  let g := c * (Real.pi / (4 * H))
  let S := min (g / 2) (g ^ 2 / 8)
  let K := (2 * Real.pi) * H * U
  let Cq := U * ((2 * Real.pi) * H)^2 * (Real.sqrt (s.val / lo) + 1)
  let A := K + g
  let k := max A K
  let L := Cdet * (2 * Cr * ((k + 1) ^ 2 + 1) + (2 * k + 2) * (Cu + Cq))
  have hg : 0 < g := by dsimp only [g]; positivity
  have hS : 0 < S := lt_min (by positivity) (by positivity)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
  have hA : 0 ≤ A := add_nonneg hK hg.le
  have hk : 0 ≤ k := hK.trans (le_max_right ..)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨NGood, hGood⟩ := physicalT3_nativeGoodTwist_sizeThreshold H (2 * s.val) Cq g
    (mul_pos (by norm_num) s.property) hg
  let m := 24 * M / ((5/4) * ρ) ^ 4
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hRate₀ : Tendsto (coefficientRgMovingScale Cd cd) atTop (nhds 0) :=
    firstBulkRate_tendsto_zero Cd cd hcd
  refine ⟨Cdet, A, S, g, Cr, Cu, Cq, K, L, hCdet, hA, hS, hg, le_rfl, hCr, hCu, hCq, hK, hL, ?_⟩
  filter_upwards [hVac, hRate₀.eventually_le_const hδ₀,
    hRate₀.eventually_le_const (div_pos (by norm_num : (0 : ℝ) < 1) hCr),
    hRate₀.eventually_le_const (div_pos (lt_min hS one_pos) hCu),
    hRate₀.eventually_le_const (div_pos he₀ (by positivity : 0 < m + 1))]
    with β hVac hδSmall hCrSmall hCuSmall hRatioSmall
  intro Fβ hβ Nseed
  let δ := coefficientRgMovingScale Cd cd β
  have hδ : 0 < δ := mul_pos hCd (Real.exp_pos _)
  obtain ⟨NVac, hVac⟩ := hVac hβ δ hδ hδSmall
  let NGeom := max (max NFrame NGood) (max NDet NRec)
  let N₀ := max (max NVac NGeom) Nseed
  refine ⟨N₀, le_max_right .., ?_⟩
  intro ξ hξ i y O A₀ D δ' V u hHist hMass hSeed Δ setup p B clower Cupper
  have hρ' : 0 < (5/4 : ℝ) * ρ := by linarith
  have hκspace := add_pos hκ hSpace
  have ⟨he, hQuartic⟩ := hHist.quartic_le_of_inputNorm hκspace hρ' hM hδ.le
    (fun j => (hMass j).trans_lt ENNReal.ofReal_lt_top)
    (fun j => ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM hδ.le) (hMass j))
  have hmδ : m * δ ≤ e₀ := calc
    m * δ ≤ (m + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
    _ ≤ e₀ := (le_div_iff₀' (by positivity : 0 < m + 1)).mp hRatioSmall
  obtain ⟨hInv, hShell, hz⟩ :=
    hPlanarShell P (hCap.trans (min_le_right ..)) i y V u hHist (m * δ) (κ + space)
      he hmδ hκspace.le hκle hQuartic
  have ⟨hRatios, hZ⟩ := nativeZeroSource_ratios_of_prefix hHist hz
  obtain ⟨hZero, hSep, hSymbol, hTaylor, hDet⟩ := hSpectrum i y
  let Q := Classical.choice (propFermionInputCoefficientSplitting Fβ β hβ ξ hξ)
  have hShapeSlice := (F.shapeConstant_bound β hβ).trans hShapeFamily
  suffices hNative : PhysicalT3NativeZeroSourceAt hβ hξ P i y Δ u H lo (2 * lo) 1 Cdet A S
      g Cd cd Cr Cu Cq K L N₀ from
    ⟨hNative, physicalT3_tunedZeroSource_of_nativeProvider hβ hξ P i y Δ u H lo (2 * lo) 1 Cdet A S
      g Cd cd Cr Cu Cq K L N₀ hShapeSlice hCdet hA hS.le hg le_rfl hNative⟩
  intro T hT hShape hN
  have hCoreN := (le_max_left (max NVac NGeom) Nseed).trans hN
  have hGeomN := (le_max_right NVac NGeom).trans hCoreN
  have hFrameN := (le_max_left NFrame NGood).trans ((le_max_left ..).trans hGeomN)
  have hGoodN := (le_max_right NFrame NGood).trans ((le_max_left ..).trans hGeomN)
  have hDetN := (le_max_left NDet NRec).trans ((le_max_right ..).trans hGeomN)
  have hRecN := (le_max_right NDet NRec).trans ((le_max_right ..).trans hGeomN)
  have ⟨hSepN, hErrorN⟩ := hGood T hGoodN
  have hCrδ : Cr * δ ≤ min (1 : ℝ) 1 := by
    rw [min_self, mul_comm]
    exact (le_div_iff₀ hCr).mp hCrSmall
  have hCuδ : Cu * δ ≤ min S 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hCu).mp hCuSmall
  apply physicalT3_nativeZeroSourceTorus_of_signedReadouts hβ hξ P i y Δ u hT lo (2*lo)
    1 Cdet A S g Cd cd Cr Cu Cq K hCdet hA hCr.le hCu.le hCq hCd.le
    (hRec T hShape hRecN i.val) hZero hCrδ hCuδ
  intro G hy
  obtain ⟨frame, hf, selected, hMember, hGeo, _, hFrameScale⟩ :=
    hFrame i y hSep hFrameN hShape G u hZ
  obtain ⟨seedFrame, hSeedFamily, hSeedMember, hSeedUV⟩ :=
    hSeed hT ((le_max_right ..).trans hN) hShape G hy
  have hFrameFamily := hSeedFamily.trans hf.symm
  have hFrameMember : hFrameFamily ▸ seedFrame.member = frame.member := by
    cases seedFrame with
    | mk seedFamily seedMember n₀ order₀ J₀ q₀ t₀ ht₀ =>
      cases frame with
      | mk family member n order J q t ht =>
        change seedFamily = P.fast i at hSeedFamily
        change family = P.fast i at hf
        subst seedFamily
        subst family
        exact hSeedMember.trans hMember.symm
  obtain ⟨r, h₀, U₀, hr, hBal, hRead, hSeedMass⟩ :=
    (physicalT3_nativePreparedUVSeed_iff_of_frame Fβ β ξ hT G seedFrame frame hFrameFamily
      hFrameMember O (P.cut i) V u hκ.le (by linarith) Bseed rate δ).mp hSeedUV
  let J := frame.J
  let mode w := rgFourierProjection (A₀.shell.p w + physicalT3NativeMomentum G A₀ (selected w))
  let Dphys := rgDressedFourierDispersion (sourceFastSetup (P.fast i) y)
  let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
    Dphys (mode 0) (mode 1)
  obtain ⟨hDetLo, hDetHi⟩ := hDet T hShape hDetN G u selected J lo (2 * lo) hGeo
  have hDetPos : 0 < ‖det‖ := lt_of_lt_of_le (by positivity) hDetLo
  have hScale : A₀.shell.dStar.val ≤ s.val := by
    change (P.O i y).shell.dStar.val / 2 ≤ s.val
    rw [congrArg Subtype.val (P.chart i y).1]
    exact half_le_self s.property.le
  have hSymbolEq w : Dphys (mode w) = localDispersion A₀.shell w (physicalT3NativeMomentum G A₀ (selected w)) := by
    change rgDressedFourierDispersion (sourceFastSetup (P.fast i) y)
      (rgFourierProjection (A₀.shell.p w + physicalT3NativeMomentum G A₀ (selected w))) = _
    rw [rgDressedFourierDispersion_projection]
    exact ((P.chart i y).2.2.1 _).symm
  have ⟨_, hModeNe, hBare⟩ :=
    physicalT3_nativeBareBounds_of_spectralBounds G A₀ u selected J lo (2 * lo) H U c s.val
      hGeo hlo hShape hH hU hc hScale (hRatios J) (hSepN.trans_le hSep) hErrorN
      (fun w => hTaylor w _) (fun w => hSymbolEq w ▸ hSymbol (mode w))
  obtain ⟨hZj, _, hAug, ⟨rem, hRem, hSigned⟩, hAction⟩ :=
    hVac ξ hξ Q i y hZero V u hHist hInv hShell hMass hT ((le_max_left ..).trans hCoreN) hShape
      G hy frame hf r selected hMember hr hGeo (hSepN.trans_le hSep) (norm_pos_iff.mp hDetPos) h₀ U₀
      hBal hRead hSeedMass
  refine ⟨frame, hf, selected, r, rem, hMember, hr, hGeo, hModeNe, hZj, hFrameScale, hAug,
    hRem, hDetLo, hDetHi, hSigned, ?_, hAction⟩
  intro w
  obtain ⟨hError, hUpper, hBareBound, hLower⟩ := hBare w
  rw [← hSymbolEq w] at hError hUpper
  refine ⟨hError, hUpper, hBareBound, fun hw => hLower (?_ : _ ≤ dist (mode w) _)⟩
  apply le_trans _ hw
  exact div_le_div_of_nonneg_left Real.pi_pos.le
    (by positivity [Fβ.shapeConstant_pos, T.scale.pos])
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hShapeSlice (by norm_num)) (by positivity))

end

end TiltedIsing.Impl.RG.Packet3
