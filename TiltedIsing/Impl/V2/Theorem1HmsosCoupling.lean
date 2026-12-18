-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.Theorem1HmsosReduction
import all TiltedIsing.Impl.Transfer.HmsosLeafLocalTransfer
import all TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointEstimates
import all TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitLimitingMoments
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCutoffIdentification
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointConditional
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelIdentification
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowRealization
import TiltedIsing.Impl.Hmsos.ConditionalLocalityProposition
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Uniform physical HMSOS coupling and limiting displacement bounds -/

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal

namespace TiltedIsing.Impl.Transfer

noncomputable section

-- Fix the slope set before choosing the witness threshold in the v1 joint estimates.
private theorem hmsosJointEstimates_on_compact (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (hlocality : HmsosConditionalLocalityStatement)
    (hkernel : HmsosPlanarKernelIdentificationStatement)
    (htail : HmsosPhysicalReferenceWitnessTail) :
    ∃ β₀ : ℝ, ∃ h₀ : 0 < β₀, ∀ (θ₁ θ₂ : ℝ), (θ₁, θ₂) ∈ interior K →
      ∀ (β : ℝ) (hb : β₀ ≤ β),
      (∀ L : StationaryErgodicLozengeLaw, HmsosDiagonalReferenceLimit β θ₁ θ₂ L →
        ∀ n a b : ℕ → ℕ+, HmsosWindingsConverge n a b θ₁ θ₂ →
          ∃ D : JointLimitHypotheses (HexVertex × HexVertex) (Finset HexVertex) Bool HmsosCommonMarkedList,
            (D.P = fun k => (sourceJointSwappedLaw β (h₀.trans_le hb) (n k) (a k) (b k) : Measure _)) ∧
            D.baseLimit = (((hmsosLozengeProbabilityLaw L).map
              (hmsosDiagonalMatchingObservation : _ → PhysicalPalmDiagonalData PUnit.{1})).map
                Prod.fst : Measure ((HexVertex × HexVertex) → Bool))) ∧
      ∀ (n a b : ℕ → ℕ+), HmsosWindingsConverge n a b θ₁ θ₂ →
        ∀ (U V : Finset (Finset HexVertex)) (M N : ℝ) (ε : ℝ),
          0 ≤ M → 0 ≤ N → 0 < ε →
          ∀ᶠ z : HexCoord in cofinite, ∀ᶠ k in atTop,
            let Vz := V.image (fun A => A.image (translateHex z))
            let ν := sourceJointSwappedLaw β (h₀.trans_le hb) (n k) (a k) (b k)
            ∀ (f : (U → HmsosCommonMarkedList) → ℝ) (g : (Vz → HmsosCommonMarkedList) → ℝ),
              (∀ X, |f X| ≤ M) → (∀ X, |g X| ≤ N) →
              (∫ p : HmsosCommonDecoration × ((HexVertex × HexVertex) → Bool),
                |jointLimitCovariance (jointLimitSurfaceConditional (ν : Measure _) p.2)
                  (fun X => f (U.restrict X)) (fun X => g (Vz.restrict X))| ∂(ν : Measure _)) ≤ ε := by
  obtain ⟨C, c, βl, hC, hc, hβl, hs, h⟩ := hlocality
  obtain ⟨d, hd, hl⟩ := h K hK
  obtain ⟨βp, hβp, _, hp⟩ := hkernel
  obtain ⟨Cw, cw, hCw, hcw, htw⟩ := hmsosPhysicalWitnessAlpha_of_referenceWitnessTail htail K hK
  obtain ⟨βw, hβw⟩ := eventually_atTop.1 htw
  have hcut (n Θ₁ Θ₂ : ℕ → ℕ+) (r : ℕ) (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
      (hslope : ∀ᶠ k in atTop,
        (((Θ₁ k : ℕ) : ℝ) / (n k : ℕ), ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ)) ∈ K) :
      ∀ (W : Finset (Finset HexVertex)) (B : Finset HexVertex) (o : HexVertex),
        (∀ A ∈ W, A ⊆ B) →
        (∀ v ∈ B, v ∈ honeycomb.ball o ((r / 2 : ℕ) : ℕ∞)) →
        ∀ᶠ k in atTop, ∀ (β : ℝ) (hβ : βp ≤ β)
          (M : RootingVolumeTorusTiling (n k) (Θ₁ k) (Θ₂ k)),
          let ψ := physicalHmsosMatchingReference M
          let x := hmsosPhysicalReferenceEdgeField M
          hmsosRawFiniteTilingJointKernel β W o r ((hmsosRawRadiusPatchEdges o r).restrict x) =
            ((hmsosRadiusTruncatedStatePMF_of_summable β ψ
              (hmsosPlanarTriangleProjection (n k) (Θ₁ k) (Θ₂ k) o) r
              ⟨β, le_rfl,
                hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ (hβp.trans hβ)⟩).map
            (fun s (A : W) => hmsosFaithfulObservation ψ s.val A.val)).toMeasure := by
    intro W B o hWB hB
    obtain ⟨n₀, h₀⟩ := hp K hK r
    filter_upwards [hn.eventually_ge_atTop (max n₀ (2 * r + 1)), hslope] with k hk hs
    intro β hb M
    let ψ := physicalHmsosMatchingReference M
    have identify (A : Finset HexVertex)
        (hA : ∀ v ∈ A, v ∈ honeycomb.ball o ((r / 2 : ℕ) : ℕ∞)) :
        ∃ S : Finset Square,
          IsProbabilityMeasure
            (hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r) ∧
          hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
            hmsosPulledBackPeriodicRadiusKernel β ψ A o r S (hβp.trans hb) ∧
          ∀ s : HmsosRadiusTruncatedStateSpace ψ
              (hmsosPlanarTriangleProjection (n k) (Θ₁ k) (Θ₂ k) o) r,
            HmsosObservationSheet ψ s.val A S := by
      obtain ⟨S, hinj, hlift, hprob, heq⟩ :=
        h₀ (n k) (Θ₁ k) (Θ₂ k) ((le_max_left _ _).trans hk) hs β hb ψ o A hA
      have hn' : 2 * (r : ℤ) < (n k : ℕ) := by
        have hlarge := (le_max_right n₀ (2 * r + 1)).trans hk
        omega
      exact ⟨S, hprob, heq, fun s =>
        hmsosObservationSheet_of_planarKernel_eq β ψ A o r S (hβp.trans hb)
          (fun v hv => honeycomb.ball_mono (by exact_mod_cast Nat.div_le_self r 2) (hA v hv))
          (hmsosPlanarTriangleProjection_injOn_ball (n k) (Θ₁ k) (Θ₂ k) o r hn')
          hinj heq s (hlift s)⟩
    obtain ⟨S, hprob, he, hS⟩ := identify B hB
    refine hmsosRawFiniteTilingJointKernel_periodic_eq β ψ W B o r S (hβp.trans hb)
      hWB hprob he hS (fun s A hA => ?_) _ (hmsosPhysicalReferenceEdgeField_eq_sorted M)
    obtain ⟨T, _, _, hT⟩ := identify A (fun v hv => hB v (hWB A hA hv))
    exact ⟨T, hT s⟩
  let β₀ := max (max βl βp) (max βw hmsosCompleteFiberNormalizationThreshold)
  have h₀ : 0 < β₀ := hβl.trans_le ((le_max_left βl βp).trans (le_max_left _ _))
  refine ⟨β₀, h₀, fun θ₁ θ₂ hθ β hb => ?_⟩
  have hsl (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂) :=
    (hw.2.1.prodMk_nhds hw.2.2).eventually (mem_interior_iff_mem_nhds.mp hθ)
  have hβ := h₀.trans_le hb
  have hbl : βl ≤ β := ((le_max_left βl βp).trans (le_max_left _ _)).trans hb
  have hbp : βp ≤ β := ((le_max_right βl βp).trans (le_max_left _ _)).trans hb
  have hbw : βw ≤ β := ((le_max_left βw _).trans (le_max_right (max βl βp) _)).trans hb
  have hbn : hmsosCompleteFiberNormalizationThreshold ≤ β :=
    ((le_max_right βw _).trans (le_max_right (max βl βp) _)).trans hb
  obtain ⟨hR,Nw,hw⟩ := hβw β hbw
  obtain ⟨Nl,hl⟩ := hl β hbl
  let D (r : ℕ) := Real.exp (-c * β * r / historyBudget β) +
    Cw * Real.exp (-cw * (c * historyRadius β * r))
  have hD : Tendsto D atTop (𝓝 0) := exponentialEnvelope_tendsto β c Cw cw hβ hc hcw hR
  have hD₀ (r : ℕ) : 0 ≤ D r :=
    add_nonneg (Real.exp_nonneg _) (mul_nonneg hCw.le (Real.exp_nonneg _))
  have hcwR : 0 < c * historyRadius β := by positivity
  let margin := ⌈2 / (c * historyRadius β)⌉₊
  have hmargin {r : ℕ} (hr : margin ≤ r) : 2 ≤ c * historyRadius β * r := by
    have hh := (Nat.le_ceil (2 / (c * historyRadius β))).trans
      (show (margin : ℝ) ≤ r by exact_mod_cast hr)
    simpa only [mul_comm] using (div_le_iff₀ hcwR).mp hh
  have halpha (n a b : ℕ+) (hn : Nw ≤ (n : ℕ))
      (hK' : (((a : ℕ) : ℝ) / (n : ℕ), ((b : ℕ) : ℝ) / (n : ℕ)) ∈ K)
      (r : ℕ) (hr : margin ≤ r) :
      hmsosTilingWitnessAlpha β hR (hmsosPhysicalTilingClassMeasure β n a b)
        (c * historyRadius β * r) ≤ Cw * Real.exp (-cw * (c * historyRadius β * r)) := by
    rw [hmsosPhysicalTilingWitnessAlpha_eq]
    exact hw n a b hn hK' _ (hmargin hr)
  constructor
  · intro L hL
    let δ (W : Finset (Finset HexVertex)) (r : ℕ) :=
      4 * C * ((hmsosJointWindowUnion W).card : ℝ) * D (hmsosJointWindowRadius W (r + margin))
    apply hmsosSourceJointLimitHypotheses_of_tilingAnnealed hβ L hL margin δ
    · intro W
      have hrad : Tendsto (fun r => hmsosJointWindowRadius W (r + margin)) atTop atTop := by
        apply tendsto_atTop.2
        intro j
        filter_upwards [eventually_ge_atTop j] with r hr
        exact hr.trans (by unfold hmsosJointWindowRadius; omega)
      simpa only [δ, Function.comp_apply, mul_zero] using (hD.comp hrad).const_mul
        (4 * C * ((hmsosJointWindowUnion W).card : ℝ))
    · intro n a b hwinds W r ε hε
      let R := hmsosJointWindowRadius W (r + margin)
      let o := blackVertex 0
      let A := hmsosJointWindowUnion W
      have hA : ∀ v ∈ A, v ∈ honeycomb.ball o ((R / 2 : ℕ) : ℕ∞) :=
        hmsosJointWindowUnion_mem_halfBall W (r + margin)
      have hc' := hcut n a b R (hwinds.1) (hsl n a b hwinds) W A o
        (fun W' hW' => hmsosJointWindow_subset_union W ⟨W', hW'⟩) hA
      filter_upwards [hsl n a b hwinds, hwinds.1.eventually_ge_atTop Nw,
        hwinds.1.eventually_ge_atTop Nl, eventual_radius_bound d hd R n hwinds.1, hc']
        with k hk hkw hkl hkr hkc
      let π := hmsosPlanarTriangleProjection (n k) (a k) (b k)
      have hl' := hl (n k) (a k) (b k) hkl hk R hkr (A.image π)
      have hball : (↑(A.image π) : Set _) ⊆ hmsosReferenceBall (π o) (R / 2) := by
        intro v hv
        have hv' : v ∈ A.image π := hv
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hv'
        rw [← he]
        exact hmsosPlanarTriangleProjection_maps_ball _ _ _ _ (hA u hu)
      let μ := hmsosPhysicalTilingClassMeasure β (n k) (a k) (b k)
      have hbound := hmsosJointLimitConditional_annealed_of_sourceBounds β hβ hbn
        (hs β hbl).1 hR W o R C c hC.le (hkc β hbp)
        (fun T => hl'.1 (physicalHmsosMatchingReference T) (π o) hball)
        (hl'.2.2.1 μ (hmsosPhysicalTilingClassMeasure_probability β hβ _ _ _)
          (hmsosPhysicalTilingClassMeasure_shiftInvariant β hβ _ _ _))
      have hα := halpha (n k) (a k) (b k) hkw hk R (by unfold R hmsosJointWindowRadius; omega)
      let m : ℝ := 4 * C * ((A.image π).card : ℝ)
      have hm : 0 ≤ m := by dsimp [m]; positivity
      refine hbound.trans ((mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (Real.exp (-c * β * R / historyBudget β))) hα) hm).trans ?_)
      have hcard : ((A.image π).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_image_le
      have hle := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard (show 0 ≤ 4 * C by positivity)) (hD₀ R)
      exact hle.trans (le_add_of_nonneg_right hε.le)
  · intro n a b hwinds U V M N ε hM hN hε
    let A := hmsosJointWindowUnion U
    let B := hmsosJointWindowUnion V
    have hlim : Tendsto (fun r : ℕ => (2 * C * M * N * (A.card : ℝ)) * D r)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hD.const_mul (2 * C * M * N * (A.card : ℝ))
    obtain ⟨r, hr, hre⟩ := ((eventually_ge_atTop margin).and
      ((tendsto_order.1 hlim).2 ε hε)).exists
    filter_upwards [hmsosWindows_eventually_separated A B r] with z hz
    let Vz := V.image (fun T => T.image (translateHex z))
    have hV : hmsosJointWindowUnion Vz = B.image (translateHex z) := by
      ext v
      constructor
      · intro hv
        obtain ⟨T, hT, hvT⟩ := Finset.mem_biUnion.mp hv
        have hT' : T ∈ V.image (fun T => T.image (translateHex z)) := hT
        obtain ⟨S, hS, he⟩ := Finset.mem_image.mp hT'
        have hvS : v ∈ S.image (translateHex z) := he.symm ▸ hvT
        obtain ⟨u, hu, he'⟩ := Finset.mem_image.mp hvS
        exact Finset.mem_image.mpr ⟨u, Finset.mem_biUnion.mpr ⟨S,hS,hu⟩, he'⟩
      · intro hv
        obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hv
        obtain ⟨S, hS, huS⟩ := Finset.mem_biUnion.mp hu
        exact Finset.mem_biUnion.mpr ⟨S.image (translateHex z),
          Finset.mem_image.mpr ⟨S,hS,rfl⟩, Finset.mem_image.mpr ⟨u,huS,he⟩⟩
    have hsep := hmsosProjectedWindows_eventually_separated A (B.image (translateHex z)) r
      n a b hwinds.1 hz
    filter_upwards [hsl n a b hwinds, hwinds.1.eventually_ge_atTop Nw,
      hwinds.1.eventually_ge_atTop Nl, eventual_radius_bound d hd r n hwinds.1, hsep]
      with k hk hkw hkl hkr hsep'
    dsimp only
    intro f g hf hg
    let π := hmsosPlanarTriangleProjection (n k) (a k) (b k)
    let μ := hmsosPhysicalTilingClassMeasure β (n k) (a k) (b k)
    have hl' := hl (n k) (a k) (b k) hkl hk r hkr (A.image π)
    have hbound := hmsosJointLimitConditional_covariance_of_sourceBounds β hβ hbn
      (hs β hbl).1 hR U Vz r C c M N (by positivity) f g hf hg
      (fun T F G hF hG hbF hbG =>
        hl'.2.1 (physicalHmsosMatchingReference T) ((hmsosJointWindowUnion Vz).image π)
          (by rw [hV]; exact hsep') F G hF hG M N hM hN hbF hbG)
      (hl'.2.2.1 μ (hmsosPhysicalTilingClassMeasure_probability β hβ _ _ _)
        (hmsosPhysicalTilingClassMeasure_shiftInvariant β hβ _ _ _))
    have hα := halpha (n k) (a k) (b k) hkw hk r hr
    have hcard : ((A.image π).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_image_le
    let m : ℝ := 2 * C * M * N * ((A.image π).card : ℝ)
    have hm : 0 ≤ m := by dsimp [m]; positivity
    refine hbound.trans ((mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (Real.exp (-c * β * r / historyBudget β))) hα) hm).trans ?_)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (show 0 ≤ 2 * C * M * N by positivity))
      (hD₀ r)).trans hre.le

-- The limiting tail and moments use the same compact set for all winding sequences.
private theorem hmsosLimitingDisplacementBounds_on_compact
    (htail : HmsosPhysicalReferenceWitnessTail) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ β₀ C c c' : ℝ, ∃ Cp : ℝ → ℝ,
      0 < β₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧ (∀ p : ℝ, 0 < p → 0 < Cp p) ∧
      ∀ θ₁ θ₂ : ℝ, (θ₁, θ₂) ∈ interior K → 0 < θ₁ →
      ∀ β : ℝ, β₀ ≤ β → ∀ n Θ₁ Θ₂ : ℕ → ℕ+,
        HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
        ∀ ν : ProbabilityMeasure ℤ,
          HmsosDisplacementSubsequentialLimit
            (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)) ν →
          HmsosLimitingDisplacementBounds β ν C c c' Cp := by
  obtain ⟨C,c,hC,hc,ht⟩ :=
    hmsosAnnealedDisplacementTail_of_referenceWitnessTail htail K hK
  obtain ⟨β₀,hβ₀⟩ := eventually_atTop.mp ht
  have hm (p : {p : ℝ // 0 < p}) :=
    hmsosDisplacement_moments_of_limit_tail C c p.1 hC hc p.2
  choose Cp hCp hmoment using hm
  let Cp' (p : ℝ) := if hp : 0 < p then Cp ⟨p,hp⟩ else 1
  refine ⟨max β₀ 1,C,c,c/4,Cp', by positivity, hC,hc, by positivity,
    fun p hp => by simpa only [Cp', dite_eq_left hp] using hCp ⟨p,hp⟩, ?_⟩
  intro θ₁ θ₂ hθ hθ₁ β hβ n Θ₁ Θ₂ hw
  have hβone := (le_max_right β₀ 1).trans hβ
  have hβpos := zero_lt_one.trans_le hβone
  obtain ⟨hnorm,N,hN⟩ := hβ₀ β ((le_max_left _ _).trans hβ)
  let μ (k : ℕ) := hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)
  let b (r : ℕ) := C * Real.exp (-c * β * r) +
    C * Real.exp (-c * witnessBudget β * r)
  have hslope : ∀ᶠ k in atTop,
      (((Θ₁ k : ℕ) : ℝ) / (n k : ℕ), ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ)) ∈ K :=
    (hw.2.1.prodMk_nhds hw.2.2).eventually (mem_interior_iff_mem_nhds.mp hθ)
  have heventual (r : ℕ) (hr : 1 ≤ r) :
      ∀ᶠ k in atTop, μ k {x | (r : ℤ) ≤ |x|} ≤ ENNReal.ofReal (b r) := by
    filter_upwards [hw.1.eventually_ge_atTop N, hslope,
      windingOne_eventually_ge hθ₁ hw r] with k hk hsk hrk
    have htail := hN (n k) (Θ₁ k) (Θ₂ k) hk hsk r hr hrk
    rw [hmsosAnnealedDisplacementMass_eq_rootMeasure β hβpos] at htail
    letI := hmsosPhysicalRootDisplacementMeasure_probability β hβpos (n k) (Θ₁ k) (Θ₂ k)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ k) _)]
    exact ENNReal.ofReal_le_ofReal htail
  intro ν hν
  have hlim (r : ℕ) (hr : 1 ≤ r) :=
    hmsosDisplacementSubsequentialLimit_event_le μ ν hν {x | (r : ℤ) ≤ |x|}
      (b r) (heventual r hr)
  refine ⟨fun r hr => ?_, fun p hp => ?_⟩
  · have hd : 0 ≤ b r := by dsimp [b]; positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlim r hr)).trans_eq
      (ENNReal.toReal_ofReal hd)
  · simpa only [Cp', dite_eq_left hp] using hmoment ⟨p,hp⟩ β hβone ν hlim

end

end TiltedIsing.Impl.Transfer

public section

namespace TiltedIsing.V2

open TiltedIsing.Impl TiltedIsing.Impl.Transfer TiltedIsing.Impl.Transfer.PhysicalRg
open scoped TiltedIsing.Impl.Transfer

local notation "ShiftGroup" => Multiplicative HexCoord

/-- The physical coupling and its displacement moments have a common cold threshold on
each compact positive slope box. -/
theorem hmsosUniformPhysicalCoupling : HmsosUniformPhysicalCouplingStatement := by
  intro htail δ hδ _
  let K := Set.Icc (δ / 2) (δ⁻¹ + 1) ×ˢ Set.Icc (δ / 2) (δ⁻¹ + 1)
  have hK : CompactPositiveSlopes K :=
    ⟨isCompact_Icc.prod isCompact_Icc,
      fun _ hp => ⟨(half_pos hδ).trans_le hp.1.1, (half_pos hδ).trans_le hp.2.1⟩⟩
  obtain ⟨βa, _, ha⟩ := hmsosJointEstimates_on_compact K hK
    hmsosConditionalLocality hmsosPlanarKernelIdentification htail
  obtain ⟨βm, C, c, c', Cp, _, hC, hc, hc', hCp, hm⟩ :=
    hmsosLimitingDisplacementBounds_on_compact htail K hK
  refine ⟨max βa βm, ?_⟩
  intro θ₁ θ₂ hx hy
  have hθ₁ := hδ.trans_le hx.1
  have hθ₂ := hδ.trans_le hy.1
  have hθ : (θ₁, θ₂) ∈ interior K := by
    unfold K
    rw [interior_prod_eq, interior_Icc]
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  refine ⟨C, c, c', Cp, hC, hc, hc', hCp, ?_⟩
  intro β hβ hβthreshold L hL hmix
  obtain ⟨hex, hcov⟩ := ha θ₁ θ₂ hθ β ((le_max_left _ _).trans hβthreshold)
  have hD := hex L hL
  obtain ⟨n, a, b, hw⟩ := hmsosWindingsConverge_exists θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨Q, hQ, _⟩ := hmsosCommonDiagonalConverges_of_jointLimitHypotheses
    hβ hθ₁ hθ₂ hmsosReferenceFiberObservationSystem (by
      intro n a b h
      obtain ⟨D, hD, _⟩ := hD n a b h
      refine ⟨D, hD.trans ?_⟩
      funext k
      exact ProbabilityMeasure.toMeasure_map _)
  have hmixQ : HmsosStationaryMixingDiagonalLaw Q := by
    have hQ' : HmsosCommonDiagonalConverges β θ₁ θ₂ hmsosFaithfulObservationSystem Q :=
      referenceFiber_eq_faithful ▸ hQ
    apply hmsosStationaryMixingDiagonalLaw_of_faithfulConvergence_and_siteMixing hβ hθ₁ hθ₂ Q hQ'
    obtain ⟨D,hP,hbase⟩ := hD n a b hw
    let Ds := hmsosJointSiteHypotheses D
    let R := (Q : Measure HmsosCommonDiagonalData).map hmsosJointLimitSiteRecord
    letI referenceProbability : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff
      hmsosJointLimitSiteRecord_measurable.aemeasurable).2 inferInstance
    let P (k : ℕ) :=
      sourceJointLaw (n := n k) (Θ₁ := a k) (Θ₂ := b k) β hβ
    have hDs (k : ℕ) : Ds.P k = (P k : Measure _).map hmsosJointLimitSiteRecord := by
      rw [hmsosJointSiteHypotheses_map, congrFun hP k]
      change (((P k : Measure _).map Prod.swap).map
        (hmsosJointLimitSiteRecord ∘ Prod.swap)) = _
      rw [Measure.map_map (hmsosJointLimitSiteRecord_measurable.comp measurable_swap) measurable_swap]
      rfl
    have hlocal : jointLimitLocally Ds.P R := by
      rw [show Ds.P = fun k => (P k : Measure _).map hmsosJointLimitSiteRecord from funext hDs]
      exact hmsosJointSite_locally_of_tendsto P Q (hQ.2 hβ n a b hw).1
    have hstat (k : ℕ) (z : ShiftGroup) :
        (Ds.P k).map (jointLimitTranslation z) = Ds.P k := by
      rw [hDs k]
      exact sourceSiteLaw_stationary β hβ z
    have hb' : JointLimitBaseMixing (G := ShiftGroup) Ds.baseLimit := by
      change JointLimitBaseMixing (G := ShiftGroup) D.baseLimit
      rw [hbase]
      exact hmsosJointReferenceBaseMixing L hmix
    have hc : JointLimitConditionalMixing (G := ShiftGroup) Ds := by
      apply hmsosJointSiteConditionalMixing_of_estimate D
      intro U V M N ε hM hN hε
      filter_upwards [hcov n a b hw U V M N ε hM hN hε] with z hz
      filter_upwards [hz] with k hk
      have hP' := congrFun hP k
      dsimp only
      intro f g hf hg
      simpa only [hP'] using hk f g hf hg
    letI shiftGroupCountable : Countable ShiftGroup :=
      Multiplicative.toAdd.injective.countable (α := ShiftGroup) (β := ℤ × ℤ)
    letI shiftGroupInfinite : Infinite ShiftGroup :=
      Infinite.of_injective (fun x : ℤ => Multiplicative.ofAdd (x, (0 : ℤ)))
        (fun _ _ h => congrArg Prod.fst (Multiplicative.ofAdd.injective h))
    exact jointLimit_mixingTransfer Ds R hlocal hstat hb' hc
  let observe := hmsosReferenceFiberObservationSystem
  have ho : HmsosCommonObservationSystemFaithful observe := hmsosReferenceFiberObservationSystem_faithful
  let M₀ : PlaneHoneycombMatching := ⟨fun _ => 2,fun _ _ _ => rfl,fun _ => rfl⟩
  have hconv := hQ.2 hβ n a b hw
  have hmarg := hmsosPhysicalLocalLimit_referenceMarginal β θ₁ θ₂ hβ n a b hw
    (fun k => observe (n k) (a k) (b k)) Q hconv.1 L hL
  have hvalid := hmsosValidPlanarDiagonalData_ae_of_window_realization
    hmsosJointWindowRealization_node β θ₁ θ₂ hβ hθ₁ hθ₂ n a b hw observe ho Q hmixQ hQ M₀ L hmarg
  have hpos := hmsosCommonDiagonalConverges_palm_pos β θ₁ θ₂ observe Q hQ
  have hlocal : HmsosPhysicalJointLocalLimit β θ₁ θ₂ (hmsosDecodedPhysicalCoupling Q) := by
    intro hβ' n' a' b' hw' F
    exact hmsosPhysicalLocalLimit_couplingWindowConvergence observe ho β hβ' n' a' b' θ₁ θ₂
      hθ₁ hw' M₀ Q hvalid L hmarg hpos (hQ.2 hβ' n' a' b' hw').2 F
  have hb' := hm θ₁ θ₂ hθ hθ₁ β ((le_max_right _ _).trans hβthreshold) n a b hw
    (hmsosPhysicalCouplingDisplacementLaw (hmsosDecodedPhysicalCoupling Q))
    (hmsosPhysicalCouplingDisplacementLaw_subsequentialLimit β hβ n a b _
      (hlocal hβ n a b hw {0}))
  exact ⟨hmsosDecodedPhysicalCoupling Q, hlocal,
    hmsosPhysicalLocalLimit_stationary_of_windowConvergence β hβ n a b _
      (hlocal hβ n a b hw),
    hmsosDecodedPhysicalCoupling_ergodic M₀ Q hmixQ hvalid L hmarg hpos,
    hmsosDecodedPhysicalCoupling_reference_zero_ae M₀ Q hvalid L hmarg hpos,
    hmsosDecodedPhysicalCoupling_referenceLaw M₀ Q hvalid L hmarg hpos, hb'⟩

end TiltedIsing.V2

end
