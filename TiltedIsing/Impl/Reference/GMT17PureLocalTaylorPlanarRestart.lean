-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarTrim
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import Mathlib.Tactic

/-! # Absolute common-grid comparison of one ordered restart -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- The shell comparison on physical generator coefficients preserves
the inverse-square factor after ordered subtraction and the next
field rescaling. The planar shell uses the same sampled input and
the same Taylor subtraction on the grid. -/
theorem taylorJetDiameterPhysicalActivity_planarRestart_le_of_small
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {H : ℝ} (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ : ℝ, 1 ≤ 7*ρ/8 →
      ∃ b R ε B : ℝ, 0 < b ∧ b ≤ κ ∧ 1 ≤ R ∧ 0 < ε ∧ 0 < B ∧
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
  intro κ hκ ρ hρ
  obtain ⟨b,R,ε,K,hb,hbκ,hR,hε,hK,hcmp⟩ :=
    P.planarLog_diameterActivity_le_of_small c0 hc hκ.1 hρ hH
  obtain ⟨A,hA,htrim⟩ := htrim b ⟨hb,hbκ.trans hκ.2⟩
  refine ⟨b,R,ε,A*K,hb,hbκ,hR,hε,mul_pos hA hK,?_⟩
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

end TiltedIsing.Impl.Reference.GMT20Parameters
