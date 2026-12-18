-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingTrackStep
public import TiltedIsing.Impl.RG.RouteBReferenceCompactNativeSymbols
import TiltedIsing.Impl.RG.RouteBReferenceNativeTrackNeutral
import TiltedIsing.Impl.RG.RouteBReferenceBulkSupport
import TiltedIsing.Impl.RG.RouteBReferenceSelectedNativeGuards
import TiltedIsing.Impl.RG.RouteBReferenceNativeOppositeLimit
import TiltedIsing.Impl.RG.RouteBReferenceSingletonDiscPropagation
import TiltedIsing.Impl.RG.DensityReferenceVolume
import TiltedIsing.Impl.RG.DensitySampledHistoryDisc
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
import TiltedIsing.Impl.Reference.W4SelectedUVFamilyTransfer
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.RG.InfraredCovariance
import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import all TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonalZero

/-! # The all-depth restored singleton on one compact UV family -/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock Weak51 Weak51.FiniteWindow.TwoRun

private theorem compactTrack_price {Γ a : ℝ} (hΓ : 1 ≤ Γ) (ha : 1 ≤ a) :
    let A := 2*a + 8*Real.sqrt Γ
    let G := max Γ (A^2)
    0 < A ∧ a + 4 * Real.sqrt Γ ≤ A ∧ a + A/4 ≤ A ∧ Γ ≤ (A/4)^2 ∧
    ∀ ρ, 20 * Real.sqrt G ≤ ρ → 2 ≤ ρ ∧ 2*A ≤ ρ ∧ 20 * Real.sqrt Γ ≤ ρ := by
  intro A G
  have hA : 0 < A := by dsimp only [A]; linarith [Real.sqrt_nonneg Γ]
  have hΓ' : 0 ≤ Γ := by linarith
  have hΓA : Real.sqrt Γ ≤ A/4 := by dsimp only [A]; linarith [Real.sqrt_nonneg Γ]
  refine ⟨hA, ?_, ?_, ?_, ?_⟩
  · dsimp only [A]
    linarith [Real.sqrt_nonneg Γ]
  · dsimp only [A]
    linarith [Real.sqrt_nonneg Γ]
  · simpa only [Real.sq_sqrt hΓ'] using pow_le_pow_left₀ (Real.sqrt_nonneg Γ) hΓA 2
  · intro ρ hρ
    have hAρ := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γ (A^2)))
      (by norm_num : (0 : ℝ) ≤ 20)).trans hρ
    rw [Real.sqrt_sq hA.le] at hAρ
    refine ⟨?_, by linarith, (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left ..))
      (by norm_num)).trans hρ⟩
    dsimp only [A] at hAρ
    linarith [Real.sqrt_nonneg Γ]

private theorem compactTrack_trimPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) :
    let D := packet7C3SelectedChart P i
    let C := 2 * max 1 (planeSlotConst D * (2*D.shell.dStar.val))
    1 ≤ C ∧ planeSlotConst D * (2*infraredScale D.shell j) ≤ C * (((2 : ℝ)^j)⁻¹/2) ∧
      C^2 ≤ 4 * planeRhoFloor support := by
  intro D C
  have hMax : 1 ≤ max 1 (planeSlotConst D * (2*D.shell.dStar.val)) := le_max_left ..
  refine ⟨by dsimp only [C]; linarith, ?_, ?_⟩
  · rw [infraredScale, div_eq_mul_inv]
    dsimp only [C]
    calc
      _ = (planeSlotConst D * (2*D.shell.dStar.val)) * ((2 : ℝ)^j)⁻¹ := by ring
      _ ≤ max 1 (planeSlotConst D * (2*D.shell.dStar.val)) * ((2 : ℝ)^j)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
      _ = _ := by ring
  · have h := mul_le_mul_of_nonneg_left (planeSlotConst_selected_sq_le P i le_rfl)
      (by norm_num : (0 : ℝ) ≤ 4)
    dsimp only [C]
    rwa [mul_pow, show (2 : ℝ)^2 = 4 by norm_num]

/-- On one compact UV family at the supplied positive band, the restored
reference run satisfies the diagonal and the singleton restoration at every
depth. The sampled spatial price can be chosen below any supplied cap. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ cap bWide : ℝ, 0 < cap → 0 < bWide → 2*bWide < Real.pi →
      let K := Icc (s.val / (4 * (1 + b*s.val))) (1/2)
      ∃ δ > 0, ∃ M > 0, ∃ C : JetFlowConstants, C.κ ≤ cap ∧ ∃ V : K → RouteBReferenceOrders,
        ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw : packet7InitialRadius D / 2 ∈ K, let F := V ⟨_, hw⟩
        F.PinnedViaUV D ∧ (
        ∀ (g : ℝ), ‖g‖ < δ → ∀ (c : Fin 3 → Fin 2 → ℂ), ∃ hfin,
        let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)
        (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
          (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          ∀ n, F f m hf χ α n = 0) ∧
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) ∧
        (∀ k, ‖nativeStepRatio D g k‖ ≤ M * ‖g‖ ∧ ‖packet7C3Quartic D g k‖ ≤ M * ‖g‖) ∧
        (∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ (criticalComplexShells D (nativeStepRatio D g) true k)) ∧
        (∀ j, X.toPrimitive.sourcePrepared j [] = (bulk D (selectedOrdinaryUVEndpoint P i) g j).value) ∧
        (∀ (e : Fin 3) (j : ℕ), Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight C.κ C.ρ (infraredScale D.shell j) 0 z *
            ‖X.toPrimitive.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) ∧
        (∀ k e t, X.toPrimitive.bilinearRead k e t t =
          c e.2 t * (nativeDivisor D g (k+1) *
            packet7C3Density D g (k+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D t)))) ∧
        ∀ k e t u, X.source (k+1) e t u =
          (1 + (X.history (k+1)).2)⁻¹ * X.toPrimitive.bilinearRead k e t u) := by
  obtain ⟨S₀, hS₀, hLinear⟩ := packet8Density_selectedLinearHistory_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁, hS₁, hNative⟩ := routeB_selectedNativeGuards_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hDensity⟩ := selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10
    support hsupport hPrinted
  obtain ⟨S₃, hS₃, hOpposite⟩ := routeB_selectedNativeOppositeProbe_tendsto_zero_of_proposition10
    support hsupport hPrinted
  obtain ⟨S₄, hS₄, hTracks⟩ := routeB_selectedCanonicalNativeTracks_of_compactBounds support hsupport hPrinted
  obtain ⟨S₅, hS₅, hSupport⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  obtain ⟨cap₀, hcap₀, hPropagation⟩ := routeBRestoredInitialOrdinaryQuartic_singletonDiscMass_of_seed_and_bulkBounds
  refine ⟨min (min S₀ S₁) (min (min S₂ S₃) (min S₄ (min S₅ 1))),
    lt_min (lt_min hS₀ hS₁) (lt_min (lt_min hS₂ hS₃) (lt_min hS₄ (lt_min hS₅ one_pos))), ?_⟩
  intro W b s P hs cap bWide hcap hb hbπ K
  simp only [le_min_iff] at hs
  obtain ⟨r, M, hr, hM, hLin⟩ := hLinear P hs.1.1
  obtain ⟨d₁, hd₁, hRun⟩ := hNative P hs.1.2
  obtain ⟨d₂, hd₂, hDen⟩ := hDensity P hs.2.1.1
  obtain ⟨d₃, hd₃, hOpp⟩ := hOpposite P hs.2.1.2
  obtain ⟨_, d₅, _, _, hd₅, _, hSuppSeed⟩ := hSupport W s b P hs.2.2.2.1
  obtain ⟨θ, Γ, capS, hθ, hΓ, hcapS, hStep⟩ :=
    routeBRestoredInitialOrdinaryQuartic_receivingStep_of_matchedTracks P
  obtain ⟨capN, hcapN, hNeutral⟩ := routeB_nativeRestoredPlaneTrack_neutral_of_comparedTracks P
  let a := 1 + 4*planeRhoFloor support
  have ha : 1 ≤ a := by dsimp only [a]; linarith [planeRhoFloor_pos support]
  let A₀ := 2*a + 8*Real.sqrt Γ
  let G := max Γ (A₀^2)
  obtain ⟨hA₀, haA, haA', hΓA, hRho⟩ := compactTrack_price hΓ ha
  obtain ⟨d₄, κ, ρ, B₀, hd₄, hκ, hκcap, hρ, hPrice, hB₀, hTrack⟩ :=
    hTracks P hs.2.2.1 G (min capS capN) (lt_min hcapS hcapN)
  obtain ⟨hρ₂, hAρ, hΓρ⟩ := hRho ρ hPrice
  let widthFloor := s.val / (4 * (1 + b*s.val))
  have hw : 0 < widthFloor := by dsimp only [widthFloor]; positivity [P.hb, s.property]
  have hpos : K ⊆ Ioi 0 := fun _ hx => hw.trans_le hx.1
  obtain ⟨d₀, hd₀, C, V, hSampleCap, hGram, hSeed⟩ :=
    routeBSelectedOrientedMatchedSeed_at_sampledPrice_withAllUV_of_linearHistory P K isCompact_Icc hpos
      widthFloor bWide (min cap cap₀) hw hb hbπ (lt_min hcap hcap₀) (fun _ hw' => hw'.1) hr hM.le hLin
  let d := min r (min (min d₀ d₁) (min (min d₂ d₃) (min (min d₄ d₅) ((1/(8*θ))/B₀))))
  refine ⟨d, lt_min hr (lt_min (lt_min hd₀ hd₁) (lt_min (lt_min hd₂ hd₃)
    (lt_min (lt_min hd₄ hd₅) (by positivity)))), M, hM, C, hSampleCap.trans (min_le_left ..), V, ?_⟩
  intro i A D hw' F
  obtain ⟨hAllUV, hSeedAt⟩ := hSeed i hw'
  refine ⟨hAllUV, ?_⟩
  intro g hg c
  have ⟨hgr, hg⟩ := lt_min_iff.mp hg
  simp only [lt_min_iff] at hg
  have hgC : ‖(g : ℂ)‖ = ‖g‖ := Complex.norm_real _
  obtain ⟨⟨L₀, hVac⟩, hRatio, hq, _⟩ := hRun i g hg.1.2
  obtain ⟨hfin, hF, hOrd, hCarry, hBounds, hMarginal⟩ :=
    hSeedAt g hg.1.1 L₀ hVac hRatio c
  obtain ⟨ordT, hOrdTrack, hMarked, hON, hBInv⟩ := hTrack i g
    (hgC.trans_lt hg.2.2.1.1) C hGram hBounds
  let ordP := selectedOrdinaryUVSeedWords P i g
  let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)
  let B := bulk D (selectedOrdinaryUVEndpoint P i) g
  have hρSample : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hMN := hNeutral i g κ ρ B₀ hκ.le (hκcap.trans (min_le_right ..))
    (by linarith) ordT ordP hOrdTrack hON hMarked
  have hDisc (e : Fin 3) := hPropagation A bWide g c F hfin C.κ_pos
    (hSampleCap.trans (min_le_right ..)) hρSample hGram hRatio B
    (fun j => ⟨(hBounds j).2.2.2.1, hOrd j, (hBounds (j+1)).2.2.1, (hBounds j).2.2.2.2⟩)
    e (hMarginal e).1
  have hM₀ (e : Fin 3) : RouteBRestoredMarkedMarginalAt A X.toPrimitive g C.κ C.ρ (c e) e ordP 0 := by
    obtain ⟨J, hJ, hJN, hJS, hRead, hInv⟩ := (hMarginal e).2
    exact ⟨J, hJ, hJN, hJS, hRead, routeB_receivingTrack_symbol_zero_of_compactSeed D g (c e) J ordP hq hInv⟩
  have hAct : θ * (B₀ * ‖(g : ℂ)‖) ≤ 1/8 := calc
    _ ≤ θ * (B₀ * ((1/(8*θ))/B₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hgC.trans_lt hg.2.2.2).le hB₀.le) hθ.le
    _ = _ := by field_simp [hθ.ne', hB₀.ne']
  have hDen' := hDen i (g : ℂ) (mem_ball_zero_iff.mpr (hgC.trans_lt hg.2.1.1))
  have hOpp' (w : ℤˣ) (k : ℕ) : Tendsto (fun T => nativeOutgoingProbe D g w T k
      (nativePositionTorusTrackTarget D g (-w) 0 k T 1)) atTop (𝓝 0) := by
    simp only [nativePositionTorusTrackTarget, show (1 : Fin 2) ≠ 0 by decide, ite_false, Nat.zero_add]
    simpa only [neg_neg] using hOpp i (-w) (g : ℂ) (mem_ball_zero_iff.mpr (hgC.trans_lt hg.2.1.2)) k
  have hSeedSupport := (hSuppSeed i (g : ℂ) (hgC.trans_le hg.2.2.1.2.le)).2.2.1
  rw [← nativeStepRatio_zero_eq] at hSeedSupport
  obtain ⟨_, hSharp⟩ := compactDiagonal_gramReserves hρSample hGram
  let q := C.c₁ / C.cΓ
  let x := (1/2)/q
  have hqPos : 0 < q := div_pos C.c₁_pos C.cΓ_pos
  have hx : 0 ≤ x := div_nonneg (by norm_num) hqPos.le
  have hqx : q*x ≤ 1 := by
    dsimp only [x]
    rw [mul_comm, div_mul_cancel₀ _ hqPos.ne']
    norm_num
  have hNorm (j : ℕ) : (B j).normAt C.κ C.ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_toReal (hBounds j).2.2.2.2.1.ne]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hqPos).mpr (by rw [mul_comm]; exact (hBounds j).2.2.2.2.2)
  have hBS j := (routeB_bulk_exactMomentumSupport_of_shellBounds D (selectedOrdinaryUVEndpoint P i)
    (g : ℂ) C.κ_pos hρSample hx hqx hSeedSupport (fun k => (hBounds k).1) hSharp
    (fun k => (hBounds k).2.2.2.1.1.2) hNorm j).1
  have hAdvance (j : ℕ) (e : Fin 3)
      (hJ : RouteBRestoredMarkedMarginalAt A X.toPrimitive g C.κ C.ρ (c e) e ordP j) :
      (∀ t, X.toPrimitive.bilinearRead j (0,e) t t = c e t * (nativeDivisor D g (j+1) *
        packet7C3Density D g (j+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D t)))) ∧
      RouteBRestoredMarkedMarginalAt A X.toPrimitive g C.κ C.ρ (c e) e ordP (j+1) := by
    obtain ⟨hC, hPrice, hCA⟩ := compactTrack_trimPrice P i j
    have hDStar : D.shell.dStar.val ≤ 1 := by
      have h := packet7W4_selectedChart_infraredScale_zero P i
      rw [infraredScale, pow_zero, div_one] at h
      linarith only [h, hs.2.2.2.2]
    exact hStep i g bWide j e B₀ κ ρ a A₀ c hκ (hκcap.trans (min_le_left ..)) hρ₂ hΓρ
      ha hA₀ haA haA' hΓA hAρ hB₀.le hAct _ hC hPrice (hCA.trans (by dsimp only [a]; linarith))
      F hfin hF hRatio (hCarry (0,e)) hDen' hOpp' ordT ordP (hOrdTrack j) hMarked hq (hBounds (j+1)).2.1
      (hON j) hMN (hBounds j).2.2.2.1.1.2.some ((infraredScale_le_dStar D.shell j).trans hDStar)
      C.κ_pos hρSample hGram (hBounds (j+1)).2.2.1 (B j) (hOrd j) (hBounds j).2.2.2.2.1
      (hBounds j).2.2.2.2.2 (hBS j) (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g j)
      (hBInv j) (hDisc e) hJ
  have hLinearAt k : ‖nativeStepRatio D g k‖ ≤ M * ‖g‖ ∧ ‖packet7C3Quartic D g k‖ ≤ M * ‖g‖ := by
    simpa only [packet7C3ComplexQuartic_real, Complex.norm_real] using
      hLin i (g : ℂ) (hgC.trans_lt hgr) k
  exact ⟨hfin, hF, hRatio, hLinearAt, fun k => (hBounds k).2.2.2.1, hOrd, hDisc,
    routeBRestoredInitialOrdinaryQuartic_diagonal_of_matchedReceiving A bWide g C.κ C.ρ c F hfin
      ordP hF hRatio hM₀ hAdvance,
    routeBRestoredInitialOrdinaryQuartic_singleton_local_of_matchedReceiving A bWide g C.κ C.ρ c F hfin
      ordP hF hRatio hM₀ hAdvance⟩

/-- The ordered diagonal and singleton restoration on the compact reference member. -/
theorem routeBRestoredInitialOrdinaryQuartic_diagonal_on_compact_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ cap bWide : ℝ, 0 < cap → 0 < bWide → 2*bWide < Real.pi →
      let K := Icc (s.val / (4 * (1 + b*s.val))) (1/2)
      ∃ δ > 0, ∃ C : JetFlowConstants, C.κ ≤ cap ∧ ∃ V : K → RouteBReferenceOrders,
        ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw : packet7InitialRadius D / 2 ∈ K, let F := V ⟨_, hw⟩
        ∀ (g : ℝ), ‖g‖ < δ → ∀ (c : Fin 3 → Fin 2 → ℂ), ∃ hfin,
        let X := routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)
        (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
          (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          ∀ n, F f m hf χ α n = 0) ∧
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) ∧
        (∀ j, X.toPrimitive.sourcePrepared j [] = (bulk D (selectedOrdinaryUVEndpoint P i) g j).value) ∧
        (∀ (e : Fin 3) (j : ℕ), Summable fun z : HmsosSampledSourceCoefficient =>
          hmsosSampledSourceDiscWeight C.κ C.ρ (infraredScale D.shell j) 0 z *
            ‖X.toPrimitive.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) ∧
        (∀ k e t, X.toPrimitive.bilinearRead k e t t =
          c e.2 t * (nativeDivisor D g (k+1) *
            packet7C3Density D g (k+1) (packet7C3Chirality (referenceLatticeOrientedFlavor D t)))) ∧
        ∀ k e t u, X.source (k+1) e t u =
          (1 + (X.history (k+1)).2)⁻¹ * X.toPrimitive.bilinearRead k e t u := by
  obtain ⟨S, hS, hRun⟩ := routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs cap bWide hCap hb hbπ K
  obtain ⟨δ, hδ, _, _, C, hSample, V, hAt⟩ := hRun P hs cap bWide hCap hb hbπ
  refine ⟨δ, hδ, C, hSample, V, ?_⟩
  intro i A D hw FF g hg c
  obtain ⟨hfin, hF, hRatio, _, _, hOrd, hDisc, hDiag, hLocal⟩ := (hAt i hw).2 g hg c
  exact ⟨hfin, hF, hRatio, hOrd, hDisc, hDiag, hLocal⟩

end TiltedIsing.Impl.RG.Packet3
