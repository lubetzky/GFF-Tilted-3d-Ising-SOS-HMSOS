-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagStrengthenedSelection
public import TiltedIsing.Impl.RG.DensityShortLagPrimitiveSignedSplit
import TiltedIsing.Impl.RG.DensityShortLagBirthPinnedTrack
import TiltedIsing.Impl.RG.DensityShortLagBirthSelectedDiagonal
import TiltedIsing.Impl.RG.DensityShortLagPinnedEndpoint
import TiltedIsing.Impl.RG.DensityShortLagPinnedCharge
import TiltedIsing.Impl.RG.DensityShortLagStoppedCurvatureUnit
import TiltedIsing.Impl.RG.DensityShortLagFixedPriceLinear
import TiltedIsing.Impl.RG.DensityShortLagUnitExhaustion
import TiltedIsing.Impl.RG.AtomicDensityCouplingOn
import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import all TiltedIsing.Impl.RG.RouteBMatchedBudget
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Packet3.Item5PrescribedExpansion FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference GMT17Printed Packet7R1
open scoped ENNReal Topology

private theorem shortLag_restoredChart_transport
    {A A' : AdaptedInfraredCutoffData} (h : A = A')
    (g b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
        V f m hf χ α r).variation Set.univ) ≠ ⊤)
    (hfin' : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A')).discriminant)^r •
        V f m hf χ α r).variation Set.univ) ≠ ⊤)
    (read : ∀ A, Item5PrescribedExpansion (physicalKernelChart A false) → Prop) :
    read A' (routeBRestoreInitialOrdinaryQuartic A' g (routeBOrientedTaylorRun A' b g c V hfin')) →
    read A (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A b g c V hfin)) := by
  subst A'
  exact id

/-- Both retained guards give the signed primitive comparison on the same
stopped member: the degree prices the unit insertion and the UV ceilings
identify its reference read with the moving birth. -/
theorem packet8_shortLagPrimitiveComparison_of_retainedUnitDegreeAndOrdinaryUV
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hMark : Packet8C3OrdinaryHistoryMarkOn P) (hWeights : Nonempty P.weights.weights)
    (hRemerge : P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val)
    (hShort : P.hRun.selection.s.val ≤ (packet8AtomicDensityShortLagScaleCap P.hRun.support hPrinted).val)
    {C : JetFlowConstants} (hEnvelope : P.hRun.selection.CorrectedDensityEnvelope C)
    {B M K cPlanar Cp : ℝ} (hB : 0 < B) (hM : 0 < M) (hK : 0 < K)
    (hPlanar : 0 < cPlanar) (hCp : 0 < Cp) (hGram : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hFlow : P188.Along P.hRun.selection
      (fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp))
    (hDegree : packet8ShortLagPreselectionUnitDegree P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support)
      ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩ ≤ C.ρ)
    (hOrdinaryUV : P.hRun.selection.s.val ≤ (packet8ShortLagOrdinaryUVScaleCap P.hRun.support).val) :
    Packet8ShortLagPrimitiveComparisonOn P := by
  let sp := P.hRun.support
  let S := P.hRun.selection
  let u := packet8RouteBEndpointRate sp
  let q : P188.Pos := ⟨C.κ, C.κ_pos⟩
  let iPrice : P188.Pos := ⟨C.c₁, C.c₁_pos⟩
  let gPrice : P188.Pos := ⟨C.cΓ, C.cΓ_pos⟩
  let p := packet8RouteBItem5PricesAt sp u q iPrice gPrice
  let caps : Packet8SelectedCausalFlowCapsAlong S :=
    ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hFlow⟩
  have hScale : S.s.val ≤ (packet8AtomicDensityStoppedScaleCap sp hPrinted).val := hShort.trans (min_le_left ..)
  have hs : S.s.val / 2 ≤ 1 := by
    have hRoot := (le_mul_of_one_le_left (Real.sqrt_nonneg (S.s.val / 2)) C.rho_ge_one).trans hEnvelope.1
    simpa only [one_pow] using (Real.sqrt_le_iff.mp hRoot).2
  have hR0 := hRemerge.trans (packet10StoppedP188RemergeScaleCap_le_innerR0 sp hPrinted)
  have hCurv := hRemerge.trans (packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap sp hPrinted)
  have hRefCap := hRemerge.trans (packet10StoppedP188RemergeScaleCap_le_routeBCompactCap sp hPrinted)
  let r0 := (packet7C3SelectedR0WithIncrementRate_of_proposition10 sp.val sp.property hPrinted).choose_spec.2
  obtain ⟨aR, haR, hIncrement, _⟩ := r0.choose_spec.2.2 _ _ _ S.P hR0
  have hRateR := packet7R0QuarticIncrementRate_of_ball haR hIncrement
  let H := packet8Density_selectedLinearHistory_of_proposition10 sp.val sp.property hPrinted
  obtain ⟨r, M₀, hr, hM₀, hHistory⟩ := H.choose_spec.2 S.P (packet8AtomicDensityStoppedScaleCap_spec hScale).1
  obtain ⟨dBirth, hdBirth, hBirthAt⟩ := shortLag_birthDiagonalReads_of_pinnedUV_and_ordinaryCeilings
    S.P sp.property hs hOrdinaryUV hRateR hr hM₀.le hHistory
  obtain ⟨k, κ, τ, b, ε, B₀, W, hdeg, hε, _, hb, hB₀, hW, hκ, hκCap, hτ, hWide, hLine,
    hGap, _, hCert⟩ := packet8ShortLagPreselectionUnitDegree_spec sp u q iPrice gPrice
  obtain ⟨i₀⟩ := hWeights
  let y₀ : DressedSourceParameter S.s.val S.b := ⟨0, by
    simpa [physicalChartParameterNorm] using mul_nonneg S.P.hb.le S.s.property.le⟩
  have hNamed := (hCert (movingNativeChart (S.P.O i₀ y₀))
    (packet8RouteB_unitJetSum_le_of_member S.P i₀ y₀)).1
  have hk : 0 < k := hNamed.1
  have hkPrice : k ≤ p.2.2.val := hNamed.2.1
  have hb₀ : 0 ≤ 2*b := by linarith
  have hbC : 2*b ≤ C.ρ := hdeg ▸ hDegree
  have hRate : 12 * k ≤ C.κ / 8 := by
    have h := hkPrice.trans (show p.2.2.val ≤ C.κ / 96 from min_le_left ..)
    linarith only [h]
  have h₁ : C.c₁ ≤ p.1.val / 2 := by
    dsimp only [p, packet8RouteBItem5PricesAt]
    rw [mul_comm (2 : ℝ), mul_div_cancel_right₀ _ two_ne_zero]
    exact le_max_left C.c₁ _
  have hΓ : C.cΓ ≤ p.2.1.val / 2 := by
    dsimp only [p, packet8RouteBItem5PricesAt]
    rw [mul_comm (2 : ℝ), mul_div_cancel_right₀ _ two_ne_zero]
    exact le_max_left C.cΓ _
  obtain ⟨δ, rRef, hδ, hδε, hrRef, V, hRefAt⟩ :=
    routeBSelected_referenceUnitRows_at_prescribedPrices_of_proposition10 sp q iPrice gPrice
      hPrinted S.P hRefCap hCurv hs hk hkPrice (by linarith : 0 < 2*b) hε
  obtain ⟨L, dEnd, hL, hdEnd, hRefEnd⟩ :=
    shortLag_restoredEndpoint_le_coupling_of_pinnedUV sp q iPrice gPrice S.P hs hkPrice
      (by linarith : 0 < 2*b) hr hM₀.le (fun i g hg => hHistory i g hg 0)
  obtain ⟨G, hG, hInput⟩ := packet8_atomicDensityCouplingAndQuarticOn_of_quarticOn P hQuartic
  obtain ⟨Q, hQ, hEndpoints⟩ := packet8_shortLagOrdinaryEndpointBudget_on_stoppedSelection
    P hEnvelope caps hk.le hb₀ hRate hbC
  obtain ⟨Hpair, hHpair, hPairing⟩ := packet8_shortLagPairingPrices_on_stoppedSelection P hPrinted
    hQuartic hMark caps hR0 hCurv u q iPrice gPrice
  obtain ⟨Hhist, hHhist, hHist⟩ := packet8_shortLagHistoryDifference_on_stoppedSelection
    P hPrinted hQuartic hMark caps hR0
  have hLinear := hPairing.mono fun _ hAt hbase β hβ hbβ x y hx j =>
    sourceRGShellBounds_kappa_mono ((hAt hbase β hβ hbβ x y hx).1 j) hk.le hkPrice
  have hAd := packet8_shortLagPhysicalAndLinearUnitAdmission_of_causalShells
    P hEnvelope caps hFlow hk.le hb₀ hRate hbC hδ h₁ hΓ hLinear
  obtain ⟨Kcurv, hKcurv, hCurvature⟩ := packet8_shortLagCurvatureUnit_on_stoppedSelection_of_unitDegree
    P hPrinted hQuartic hMark ⟨i₀⟩ hRemerge hEnvelope hB hM hK hPlanar hCp hGram hFlow hDegree
  let Bnd := max (L * G + Q) (max Hpair Hhist)
  have hBnd : 0 ≤ Bnd := (mul_nonneg hL hG.le).trans
    ((le_add_of_nonneg_right hQ.le).trans (le_max_left ..))
  apply packet8_shortLagPrimitiveComparison_of_birthColumn_and_unitBounds
    P hPrinted hQuartic hScale hBnd hW hKcurv
  let rSmall := min rRef (min dBirth dEnd)
  have hSmall := routeBSelected_coupling_eventually_lt_of_quarticOn P hQuartic (lt_min hrRef (lt_min hdBirth hdEnd))
  unfold Packet8ShortLagBirthUnitBoundsOn
  filter_upwards [hSmall, hInput, hEndpoints, hPairing, hHist, hAd, hCurvature,
    routeBSelected_outer_mem_compact_on_stoppedTrace P] with β₀ hSmall hInput hEndpoints hPairing hHist hAd hCurvature hChart
  intro hbase β hβ hbβ x y hx T D g d Z Y
  obtain ⟨i, hEq⟩ := hChart hbase β hβ hbβ x y hx
  let A := movingNativeChart (S.P.O i.1 i.2)
  let J := packet8AtomicReferenceAtOn P β₀ hbase β hβ hbβ x y hx
  let tr := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hbβ hx
  have hA : D = A := hEq
  have hNative : T.native = packet7C3SelectedChart S.P i := congrArg physicalNativeShellChart hA
  have hCold : ‖g‖ < rSmall := hSmall hbase β hβ hbβ x y hx
  obtain ⟨hgRef, hgBirth, hgEnd⟩ := lt_min_iff.mp hCold |>.imp_right lt_min_iff.mp
  have hGd : ‖g‖ ≤ G * d := (hInput hbase β hβ hbβ x y hx).1
  have hw := (packet7C3SelectedChart_gaussianWidth_mem_compact S.P i).2
  obtain ⟨hPinned, hRun⟩ := hRefAt i hw
  obtain ⟨hfin, hGuard, _, hXAd⟩ := hRun g hgRef
  let V₀ := V ⟨_, hw⟩
  have hfinT : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart D)).discriminant)^r •
        V₀ f m hf χ α r).variation Set.univ) ≠ ⊤ := by
    change ∀ f m hf χ α, (∑' r, (((g : ℂ) / (packet7C3Parameters T.native).discriminant)^r •
      V₀ f m hf χ α r).variation Set.univ) ≠ ⊤
    rw [hNative]
    exact hfin
  let X := routeBRestoreInitialOrdinaryQuartic D g (routeBOrientedTaylorRun D 1 g 0 V₀ hfinT)
  have hGuardT (j : ℕ) : 1 + routeBReferenceIncoming T.native g j ≠ 0 := by
    rw [hNative]
    exact hGuard j
  have hCertAt := hCert D (by
    rw [hA]
    exact packet8RouteB_unitJetSum_le_of_member S.P i.1 i.2)
  obtain ⟨_, hFinite, hPred⟩ := hCertAt
  obtain ⟨hd, hEndpoint⟩ := hEndpoints hbase β hβ hbβ x y hx
  have hRefEndpoint := hRefEnd i g hgEnd V₀ 1 0 hfin hPinned hw
  have hXAt (j : ℕ) : X.withoutSources.Admissible k (2*b) 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j := by
    exact shortLag_restoredChart_transport hA g 1 0 V₀ hfinT hfin
      (fun _ X => X.withoutSources.Admissible k (2*b) 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j)
      (hXAd j)
  have hOrdinal : wickJoinedNormAt (X.ordinary.add ((packet8NativeRunYLinearPairing T).ordinary.smul (-1)))
      k (2*b) (infraredScale (physicalKernelChart D false).shell 0) ≤ ENNReal.ofReal (Bnd * d) := by
    have hRefOrd : wickJoinedNormAt X.ordinary k (2*b)
        (infraredScale (physicalKernelChart D false).shell 0) ≤ ENNReal.ofReal (L * ‖g‖) := by
      exact shortLag_restoredChart_transport hA g 1 0 V₀ hfinT hfin
        (fun A X => wickJoinedNormAt X.ordinary k (2*b) (infraredScale (physicalKernelChart A false).shell 0)
          ≤ ENNReal.ofReal (L * ‖g‖)) hRefEndpoint
    have h := wickJoinedNormAt_add_le X.ordinary ((packet8NativeRunYLinearPairing T).ordinary.smul (-1))
      k (2*b) (infraredScale (physicalKernelChart D false).shell 0)
    rw [wickJoinedNormAt_neg] at h
    refine h.trans ((add_le_add hRefOrd ((hEndpoint 0).1.1 (Set.mem_univ none))).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hL (norm_nonneg _)) (mul_nonneg hQ.le hd)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ L * (G*d) + Q*d := add_le_add (mul_le_mul_of_nonneg_left hGd hL) le_rfl
      _ = (L*G+Q)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) hd
  have hBirth : Packet8RouteBShortLagBirthColumnAt tr J 1 0 V₀ hfinT := by
    apply packet8_shortLagBirthColumnAt_of_diagonalTrack tr J 1 0 V₀ _
      (fun f m hf χ α ω hα => hPinned.eq_zero_of_chiralityCharge f m hf χ α ω hα) hGuardT
    intro e v t ht n u
    exact shortLag_restoredChart_transport hA g 1 0 V₀ hfinT hfin
      (fun A X =>
        let Dc := physicalNativeShellChart A
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor Dc v)
        Tendsto (fun l : ℝ => if u = v then nativeBirthColumn Dc g w l (t+n) t else 0)
          atTop (𝓝 (X.toPrimitive.unitMatrix (t+n) t (0,e) (u,u) (v,v))))
      (hBirthAt i g hgBirth 1 0 V₀ hfin hPinned hGuard e v t ht n u)
  refine ⟨hd, 1, 0, V₀, hfinT, hBirth, ?_⟩
  intro e j t ht hLag v slot
  have ht₀ : 0 < t := by omega
  let Z' := packet8NativeRunYLinearPairing T
  have hZAt : Z'.withoutSources.Admissible k (2*b) 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j := by
    have hTwice₁ : 2 * (p.1.val / 2) = p.1.val := by ring
    have hTwiceΓ : 2 * (p.2.1.val / 2) = p.2.1.val := by ring
    simpa only [hTwice₁, hTwiceΓ] using (hAd hbase β hβ hbβ x y hx j).2
  let price (j : ℕ) := Bnd*d*decay (1/8)^j
  have hPrice (j : ℕ) : 0 ≤ price j := mul_nonneg (mul_nonneg hBnd hd) (pow_nonneg (decay_pos _).le _)
  have hPrices (j : ℕ) : X.RelativePairing Z' j k p.1.val p.2.1.val 1 (price j) := by
    obtain ⟨a, _, hRel, ha⟩ := (hPairing hbase β hβ hbβ x y hx).2.2 1 0 V₀ hfinT j
    exact routeB_relativePairing_mono X Z' j p.1.property.le p.2.1.property.le zero_le_one
      (ha.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hd)
        (pow_nonneg (decay_pos _).le _))) (Item5PrescribedExpansion.RelativePairing.lowerRate hkPrice hRel)
  have hHistoryAt (t : ℕ) : ‖(X.history t).1 - (Z'.history t).1‖ + ‖(X.history t).2 - (Z'.history t).2‖ +
      ‖X.outgoing t - Z'.outgoing t‖ ≤ price t := by
    exact ((hHist hbase β hβ hbβ x y hx).2 1 0 V₀ hfinT t).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hd)
        (pow_nonneg (decay_pos _).le _))
  have hFinite' : Item5FiniteUnitBound (physicalKernelChart D false) k 1 1 1 1
      p.1.val p.2.1.val 1 κ τ b (2*b) ε W := by rw [← hdeg]; exact hFinite
  have hLimit (U : Item5PrescribedExpansion (physicalKernelChart D false))
      (hU : U.withoutSources.Admissible k (2*b) 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j) :=
    physical_tendsto_unit_of_commonPredecessors_at_pos_birth D U hκ hκCap hτ hWide hLine
      hb hB₀ p.1.property p.2.1.property zero_le_one one_pos hδ.le hδε hGap hU hPred
      j le_rfl t ht₀ (0,e) slot.1 slot.2 v v
  have hSampler (j : ℕ) : (physicalKernelChart D false).sampler.Valid (physicalKernelChart D false).shell (j+1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart D) (j+1)
  refine ⟨?_, hCurvature hbase β hβ hbβ x y hx j t ht ht₀ (0,e) slot.1 slot.2 v v⟩
  exact Item5PrescribedExpansion.norm_unitMatrix_sub_le_of_fixedPriceOrdinary X Z'
    hFinite' hSampler hτ hWide hLine (by linarith only [hb]) hδ.le hδε (mul_nonneg hBnd hd)
    ht (0,e) slot.1 slot.2 v v (hXAt j) hZAt hOrdinal
    (fun t _ => ⟨hPrice t, hHistoryAt t⟩) (fun t _ => hPrices t)
    (hLimit X (hXAt j)) (hLimit Z' hZAt)

/-- The strengthened short-lag choice satisfies the signed primitive comparison
with the original inputs. -/
theorem packet8_shortLagPrimitiveComparison_on_strengthenedSelection
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    Packet8ShortLagPrimitiveComparisonOn
      (packet8_shortLagSelected_of_approvedInputs_withUnitDegreeAndOrdinaryUV
        hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall).choose := by
  let pick := packet8_shortLagSelected_of_approvedInputs_withUnitDegreeAndOrdinaryUV
    hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
  let P := pick.choose
  obtain ⟨hWeights, _, hRemerge, _, hQuartic, _, _, _, _, _, hMark, _, _, _, _, _, hShort, _, _, _,
    C, _, hEnvelope, _, _, hCausal, hDegree, hUV⟩ := pick.choose_spec
  obtain ⟨B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hFlow⟩ := hCausal
  have hNonempty : Nonempty P.weights.weights := by
    rw [hWeights, s8PreparedWeightSet_exactChart_weights]
    have hD : (s8ExactChartDensitySet F hF).Nonempty := by
      unfold s8ExactChartDensitySet
      exact Set.insert_nonempty _ _
    obtain ⟨ρ, hρ⟩ := hD
    have hr := fixedZeroExactChartRadius_pos _ (s8ExactChartDensitySet_compact F hF)
    exact ⟨⟨_, ⟨(⟨ρ, hρ⟩, ⟨0, Metric.mem_closedBall_self hr.le⟩), rfl⟩⟩⟩
  exact packet8_shortLagPrimitiveComparison_of_retainedUnitDegreeAndOrdinaryUV P hPrinted hQuartic
    hMark hNonempty hRemerge hShort hEnvelope hB hM hK hPlanar hCp hGram hFlow hDegree hUV

/-- The canonical short-lag choice satisfies the signed primitive comparison. -/
theorem packet8_shortLagPrimitiveComparison_on_canonicalSelection
    {F : Family} (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    Packet8ShortLagPrimitiveComparisonOn
      (packet8_shortLagSelected_of_approvedInputs
        hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall).choose := by
  let pick := packet8_shortLagSelected_of_approvedInputs
    hF hL hP hBulk hBrouwer hksw hPrinted ε hε hsmall
  let P := pick.choose
  obtain ⟨hWeights, _, hRemerge, _, hQuartic, _, _, _, _, _, hMark, _, _, _, _, _, hShort, _, _, _,
    C, _, hEnvelope, _, _, hCausal, hDegree, hUV, _⟩ := pick.choose_spec
  obtain ⟨B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hFlow⟩ := hCausal
  have hNonempty : Nonempty P.weights.weights := by
    rw [hWeights, s8PreparedWeightSet_exactChart_weights]
    have hD : (s8ExactChartDensitySet F hF).Nonempty := by
      unfold s8ExactChartDensitySet
      exact Set.insert_nonempty _ _
    obtain ⟨ρ, hρ⟩ := hD
    have hr := fixedZeroExactChartRadius_pos _ (s8ExactChartDensitySet_compact F hF)
    exact ⟨⟨_, ⟨(⟨ρ, hρ⟩, ⟨0, Metric.mem_closedBall_self hr.le⟩), rfl⟩⟩⟩
  exact packet8_shortLagPrimitiveComparison_of_retainedUnitDegreeAndOrdinaryUV P hPrinted hQuartic
    hMark hNonempty hRemerge hShort hEnvelope hB hM hK hPlanar hCp hGram hFlow hDegree hUV

end TiltedIsing.Impl.RG.Weak51
