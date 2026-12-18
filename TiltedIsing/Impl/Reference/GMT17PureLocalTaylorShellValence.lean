-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCommonGridShell
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorVacuumDefectSeries
import Mathlib.Tactic

/-! # Choosing the spatial reserve before the output valence weight

The contracted response fixes its valence threshold after the spatial
exponent. The common-grid shell comparison must allow that choice.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

private theorem planarLog_diameterActivity_le_uniform_valence (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {κ H : ℝ} (hκ : 0 < κ) (hH : 0 ≤ H) :
    ∃ b : ℝ, 0 < b ∧ b ≤ κ ∧ ∀ ρ : ℝ, 1 ≤ ρ →
      ∃ R ε K : ℝ, 1 ≤ R ∧ 0 < ε ∧ 0 < K ∧
      ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ, ∀ {z : ℂ},
        ‖z‖ ≤ 1/2 → 1 ≤ L / (2 : ℝ)^k → (L / (2 : ℝ)^k) / N ≤ H →
        ∀ (Y : Algebra (taylorJetDim N)),
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card) →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
        TaylorJetWeightedRootedBound L N k R (taylorJetDiameterWeight L N k κ) Y δ →
        ∀ (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) →
          Fin (r+1) → ℝ × ℝ),
        (∀ r U i, (U i).Nonempty → anchor r U i ∈ (U i).image (fun g =>
          (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position)) →
        let ℓ := L / (2 : ℝ)^k
        let m := monomialBasis (taylorJetDim N)
        let C := P.normalizedTaylorJetCov c0 L N k z
        let Q := fun r => P.taylorSupportPlanarOrder c0 L N k z r Y (anchor r)
        (∀ S, Summable fun r => ‖m.coord S (siteLogCoefficient C Y r)‖) →
        (∀ S, Summable fun r => ‖m.coord S (Q r)‖) ∧
          ∀ g, pinnedWeightedActivity ρ (taylorJetDiameterWeight L N k b)
            (siteLogSum C Y - basisTsum m Q) g ≤ ENNReal.ofReal (K * δ / ℓ^2 * (ℓ/N)^2) := by
  classical
  have hcap : 0 < κ/3 := by positivity
  obtain ⟨b,K,D,hb,hbc,hK,hD,hpin⟩ :=
    P.taylorSupportDefectSeries_pinned_le_of_activity c0 hc hcap hH
  obtain ⟨bV,KV,DV,hbV,hbcV,hKV,hDV,hvac⟩ :=
    P.summable_empty_taylorSupportDefectOrder_of_activity c0 hc hcap hH
  refine ⟨b/2,half_pos hb,by linarith,?_⟩
  intro ρ hρ
  let Γ := 2 * max 1 ((taylorLiftGramBound P c0)^2)
  let R := max 1 ((2*ρ * Γ) * Real.exp (1+1))
  let ε := min (1/(8*D)) (1/(8*DV))
  refine ⟨R,ε,8*K,le_max_left _ _,by dsimp [ε]; positivity,
    by positivity,?_⟩
  intro L hL N hN k z hz hℓ hm Y hY δ hδ hδε hmass anchor hanchor ℓ m C Q htorus
  let X := fun g : Fin (2*taylorJetDim N) =>
    (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position
  let diam (S : Finset (Fin (2*taylorJetDim N))) :=
    Real.sqrt (Metric.diam (↑(S.image (taylorTorusPoint ℓ ∘ X)) : Set (AddCircle ℓ × AddCircle ℓ)))
  let v := m.repr Y
  have hbase : 2*ρ * Γ * Real.exp (1+1) ≤ R := le_max_right _ _
  have hpinMass := P.taylorDefectMass_le_of_diameterBound c0 L N k Y
    (b := b) (η := 1) (zero_le_one.trans hρ) (by linarith) hbase hmass
  have hbaseV : 2*(1/2 : ℝ) * Γ * Real.exp (1+1) ≤ R := by
    refine le_trans ?_ hbase
    have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hΓ) (Real.exp_nonneg _)
  have hvacMass := P.taylorDefectMass_le_of_diameterBound c0 L N k Y
    (b := 4*bV/5) (ρ := 1/2) (η := 1) (by norm_num) (by linarith) hbaseV hmass
  have hratio (D' : ℝ) (hD' : 0 < D') (h : δ ≤ 1/(8*D')) :
      4 * (ENNReal.ofReal (D'*δ) / ENNReal.ofReal 1) ≤ ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_one, div_one, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    have hh := (le_div_iff₀ (by positivity : 0 < 8*D')).mp h
    linarith
  have hpinRatio := hratio D hD (hδε.trans (min_le_left _ _))
  have hvacRatio := (hratio DV hDV (hδε.trans (min_le_right _ _))).trans_lt
    (show ENNReal.ofReal (1/2 : ℝ) < 1 by norm_num)
  have hspatial : 2*(4*bV/5)+4*bV/5/2 = 2*bV := by ring
  have hEmpty :=
    hvac hL hN k hz hℓ hm v (a := 1) (η := 1) zero_lt_one zero_lt_one hδ
      (by simpa only [hspatial, show 2*(1/2 : ℝ) = 1 by norm_num, one_mul] using hvacMass)
      hvacRatio anchor
  have hPin g := (hpin hL hN k hz hℓ hm v (a := 1) (η := 1) hρ zero_lt_one zero_lt_one hδ
    hpinMass hpinRatio g anchor).1
  let weight := taylorJetDiameterWeight L N k (b/2)
  have hweight S : 1 ≤ weight S := by
    unfold weight
    rw [taylorJetDiameterWeight_eq_liftSite, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
      (mul_nonneg (half_pos hb).le (Real.sqrt_nonneg _)))
  have hℓp : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hEq : 2 * ((ENNReal.ofReal (1 + (1 : ℝ)⁻¹ + 2/1^2) *
      (ENNReal.ofReal K / ENNReal.ofReal ℓ ^ 2)) * ENNReal.ofReal (δ*(ℓ/N)^2)) =
      ENNReal.ofReal ((8*K) * δ / ℓ^2 * (ℓ/N)^2) := by
    rw [← ENNReal.ofReal_pow hℓp.le, ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hℓp),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ 1 + (1 : ℝ)⁻¹ + 2/1^2),
      ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  refine P.planarLog_activity_le_of_defectSeries c0 L N k z Y hY anchor hanchor hρ weight hweight
    ENNReal.ofReal_ne_top htorus hEmpty fun g => ?_
  rw [← hEq]
  have hw : weight = fun S => ENNReal.ofReal (Real.exp ((b/2) * diam S)) :=
    funext fun S => taylorJetDiameterWeight_eq_liftSite L N k (b/2) S
  rw [hw]
  exact hPin g

private theorem taylorJetDiameterPhysicalActivity_planarRestart_le_uniform_valence
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {H : ℝ} (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ b : ℝ, 0 < b ∧ b ≤ κ ∧ ∀ ρ : ℝ, 1 ≤ 7*ρ/8 →
      ∃ R ε B : ℝ, 1 ≤ R ∧ 0 < ε ∧ 0 < B ∧
        ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ, ∀ {z ζ : ℂ},
          ‖z‖ ≤ 1/2 → ‖ζ-1‖ ≤ 1/96 → (2 : ℝ)^k ≤ L → (L / (2 : ℝ)^k) / N ≤ H →
          ∀ (Y : Algebra (taylorJetDim N)),
          (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card) →
          ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ R Y g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          ∀ (anchor : (r : ℕ) → (Fin (r+1) → Finset (Fin (2*taylorJetDim N))) →
            Fin (r+1) → ℝ × ℝ),
          (∀ r U i, (U i).Nonempty → anchor r U i ∈ (U i).image (fun g =>
            (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position)) →
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          let m := monomialBasis (taylorJetDim N)
          let f := taylorJetGeneratorScale N k
          let Q := fun r => P.taylorSupportPlanarOrder c0 L N k z r (siteScaleBy f Y) (anchor r)
          let U := siteLogSum C Y - siteScaleBy (fun i => (f i)⁻¹) (basisTsum m Q)
          (∀ S, Summable fun r => ‖m.coord S (siteLogCoefficient C Y r)‖) →
          (∀ S, Summable fun r => ‖m.coord S (Q r)‖) ∧
            ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) b ρ
              (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
                (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false U))) g ≤
              ENNReal.ofReal (B * δ / (L / (2 : ℝ)^k)^2 * (L/N)^2) := by
  obtain ⟨κmax,hκmax,htrim⟩ := taylorJetDiameterPhysicalActivity_trimPlanarDefect_le_of_pinned c0 hc H hH
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  obtain ⟨b,hb,hbκ,hcmp⟩ := planarLog_diameterActivity_le_uniform_valence P c0 hc hκ.1 hH
  obtain ⟨A,hA,htrim⟩ := htrim b ⟨hb,hbκ.trans hκ.2⟩
  refine ⟨b,hb,hbκ,?_⟩
  intro ρ hρ
  obtain ⟨R,ε,K,hR,hε,hK,hcmp⟩ := hcmp (7*ρ/8) hρ
  refine ⟨R,ε,A*K,hR,hε,mul_pos hA hK,?_⟩
  intro L hL N hN k z ζ hz hζ hsize hm Y hY δ hδ hδε hact anchor hanchor C m f Q U hsum
  have hw S (hne : m.repr (siteScaleBy f Y) S ≠ 0) : S.Nonempty ∧ Even S.card := by
    apply hY
    intro hzero
    apply hne
    rw [← Module.Basis.coord_apply, show m = monomialBasis (taylorJetDim N) from rfl,
      coord_siteScaleBy, Module.Basis.coord_apply]
    change (∏ i ∈ S, f i) * m.repr Y S = 0
    rw [hzero, mul_zero]
  have hnormalized S : Summable fun r =>
      ‖m.coord S (siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z) (siteScaleBy f Y) r)‖ := by
    have hs := (hsum S).mul_left ‖∏ i ∈ S, f i‖
    change Summable fun r => ‖(monomialBasis (taylorJetDim N)).coord S
      (siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z)
        (siteScaleBy (taylorJetGeneratorScale N k) Y) r)‖
    simp only [P.siteLogCoefficient_normalizedTaylorJet c0 L N k z Y, coord_siteScaleBy, norm_mul]
    exact hs
  have hℓ : 1 ≤ L / (2 : ℝ)^k := (le_div_iff₀ (by positivity)).mpr (by simpa using hsize)
  have hnext : (L / (2 : ℝ)^(k+1)) / N ≤ H := by
    rw [pow_succ]
    have hd : (2 : ℝ)^k ≤ (2 : ℝ)^k * 2 :=
      le_mul_of_one_le_right (by positivity) (by norm_num)
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hL.le (by positivity) hd)
      (Nat.cast_nonneg N)).trans hm
  have hmAct := (taylorJetWeightedRootedBound_iff_diameterActivity L N k κ R Y δ).mpr hact
  obtain ⟨hQ,hpin⟩ := hcmp hL hN k hz hℓ hm (siteScaleBy f Y) hw hδ hδε hmAct
    anchor hanchor hnormalized
  refine ⟨hQ,?_⟩
  have hρ₀ : 0 ≤ ρ := by linarith
  have hpin' (g : Fin (2*taylorJetDim N)) :
      pinnedWeightedActivity (7*ρ/8) (taylorJetDiameterWeight L N k b)
        (siteScaleBy f (siteLogSum C Y) - basisTsum m Q) g ≤
        ENNReal.ofReal (K * δ / (L / (2 : ℝ)^k)^2 * (L / (2 : ℝ)^k / N)^2) := by
    dsimp only [f, C]
    rw [← P.siteLogSum_normalizedTaylorJet c0 L N k z Y]
    exact hpin g
  intro g
  simpa only [mul_assoc] using
    htrim k hsize hN hnext hρ₀ ζ hζ (siteLogSum C Y) (basisTsum m Q)
      (mul_nonneg hK.le hδ) hpin' g

/-- The spatial reserve for the inverse-square shell estimate is independent
of the output valence weight. Its bound is linear in the complete input
activity. -/
theorem taylorCommonGridShell_le_uniform_valence
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {H : ℝ} (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ b : ℝ, 0 < b ∧ b ≤ κ ∧ ∀ ρ : ℝ, 1 ≤ 7*ρ/8 →
      ∃ R ε B : ℝ, 1 ≤ R ∧ 0 < ε ∧ 0 < B ∧
        ∀ {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N → ∀ k : ℕ, ∀ {z ζ : ℂ},
          ‖z‖ ≤ 1/2 → ‖ζ-1‖ ≤ 1/96 → (2 : ℝ)^k ≤ L → (L / (2 : ℝ)^k) / N ≤ H →
          ∀ (Y : Algebra (taylorJetDim N)),
          (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → S.Nonempty ∧ Even S.card) →
          ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ R Y g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          (∀ S, Summable fun r => ‖(monomialBasis (taylorJetDim N)).coord S
            (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
              (P.shellCovariance c0 L k z)) Y r)‖) →
          ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) b ρ
            (P.taylorOrderedSignedRestart c0 L N k z ζ Y -
              P.taylorOrderedPlanarRestart c0 L N k z ζ Y) g ≤
              ENNReal.ofReal ((B * δ * ((2 : ℝ)^(k+1) / L)^2) * (L/N)^2) := by
  obtain ⟨κmax,hκmax,hstep⟩ := taylorJetDiameterPhysicalActivity_planarRestart_le_uniform_valence P c0 hc hH
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  obtain ⟨b,hb,hbκ,hstep⟩ := hstep κ hκ
  refine ⟨b,hb,hbκ,?_⟩
  intro ρ hρ
  obtain ⟨R,ε,B,hR,hε,hB,hstep⟩ := hstep ρ hρ
  refine ⟨R,ε,B,hR,hε,hB,?_⟩
  intro L hL N hN k z ζ hz hζ hsize hm Y hY δ hδ hδε hact hsum g
  have hanchor r U i (hi : (U i).Nonempty) :
      taylorCommonGridAnchor L N k r U i ∈ (U i).image (fun g =>
        (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position) := by
    rw [taylorCommonGridAnchor, dite_eq_left hi]
    exact Finset.mem_image_of_mem _ (Finset.min'_mem _ _)
  have h := (hstep hL hN k hz hζ hsize hm Y hY hδ hδε hact
    (taylorCommonGridAnchor L N k) hanchor hsum).2 g
  have hdiff :
      P.taylorOrderedSignedRestart c0 L N k z ζ Y - P.taylorOrderedPlanarRestart c0 L N k z ζ Y =
        taylorJetGridAverage N (siteRescaleEven ζ⁻¹
          (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
            (siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
              (P.shellCovariance c0 L k z)) Y -
              siteScaleBy (fun i => (taylorJetGeneratorScale N k i)⁻¹)
                (basisTsum (monomialBasis (taylorJetDim N))
                  (fun r => P.taylorSupportPlanarOrder c0 L N k z r
                    (siteScaleBy (taylorJetGeneratorScale N k) Y) (taylorCommonGridAnchor L N k r)))))) := by
    simp only [taylorOrderedSignedRestart, taylorOrderedPlanarRestart, map_sub]
  rw [hdiff]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show B*δ / (L / (2 : ℝ)^k)^2 = (B*δ) * ((2 : ℝ)^k/L)^2 by
    field_simp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB.le hδ)
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ hL.le
  rw [pow_succ]
  exact le_mul_of_one_le_right (by positivity) (by norm_num)

end TiltedIsing.Impl.Reference.GMT20Parameters
