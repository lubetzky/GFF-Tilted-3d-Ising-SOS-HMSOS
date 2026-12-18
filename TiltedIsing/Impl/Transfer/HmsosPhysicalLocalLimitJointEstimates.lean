-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnnealedJoint

/-! # The winding and separation limits of the class-averaged estimates

§6.3.1 [`sec:hmsos-reconstruction`]. The radius is fixed before sending the windings to
infinity, while the temperature threshold is independent of radius.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal Topology
noncomputable section

private theorem eventual_radius_bound (d : ℝ) (hd : 0 < d) (r : ℕ)
    (n : ℕ → ℕ+) (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop) :
    ∀ᶠ k in atTop, (r : ℝ) ≤ d * (n k : ℕ) :=
  ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop hd).eventually_ge_atTop _

private theorem exponentialEnvelope_tendsto (β c Cw cw : ℝ)
    (hβ : 0 < β) (hc : 0 < c) (hcw : 0 < cw) (hR : 2 ≤ historyRadius β) :
    Tendsto (fun r : ℕ => Real.exp (-c * β * r / historyBudget β) +
      Cw * Real.exp (-cw * (c * historyRadius β * r))) atTop (𝓝 0) := by
  have hthin : 0 < c * β / historyBudget β :=
    div_pos (mul_pos hc hβ) (historyBudget_pos hβ)
  have hw : 0 < cw * (c * historyRadius β) := by positivity
  have hexp (d : ℝ) (hd : 0 < d) :
      Tendsto (fun r : ℕ => Real.exp (-(d * r))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hd))
  have h₁ := hexp (c * β / historyBudget β) hthin
  have h₂ := (hexp (cw * (c * historyRadius β)) hw).const_mul Cw
  have h := h₁.add h₂
  rw [mul_zero, add_zero] at h
  apply h.congr
  intro r
  have e₁ : -(c * β / historyBudget β * r) = -c * β * r / historyBudget β := by ring
  have e₂ : -(cw * (c * historyRadius β) * r) = -cw * (c * historyRadius β * r) := by ring
  simp only [e₁, e₂]

/-- The source estimates on tiling classes give the countable-window
convergence hypotheses at large temperature, and decay of the actual expected
conditional covariance for all bounded finite-list observables. -/
theorem hmsosJointEstimates_of_source_statements
    (hlocality : HmsosConditionalLocalityStatement)
    (hkernel : HmsosPlanarKernelIdentificationStatement)
    (htail : HmsosPhysicalReferenceWitnessTail)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, ∃ h₀ : 0 < β₀, ∀ (β : ℝ) (hb : β₀ ≤ β),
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
  obtain ⟨K, hK, _, hsl⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨C,c,βl,hC,hc,hβl,hs,h⟩ := hlocality
  obtain ⟨d,hd,hl⟩ := h K hK
  obtain ⟨βp,hβp,hp,hcut⟩ := hmsosJointPlanarCutoff_of_windings hkernel hθ₁ hθ₂
  obtain ⟨Cw,cw,hCw,hcw,htw⟩ := hmsosPhysicalWitnessAlpha_of_referenceWitnessTail htail K hK
  obtain ⟨βw,hβw⟩ := eventually_atTop.1 htw
  let β₀ := max (max βl βp) (max βw hmsosCompleteFiberNormalizationThreshold)
  have h₀ : 0 < β₀ := hβl.trans_le ((le_max_left βl βp).trans (le_max_left _ _))
  refine ⟨β₀, h₀, fun β hb => ?_⟩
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
      have hc' := hcut n a b hwinds W A o R
        (fun W' hW' => hmsosJointWindow_subset_union W ⟨W',hW'⟩) hA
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

end
end TiltedIsing.Impl.Transfer
end
