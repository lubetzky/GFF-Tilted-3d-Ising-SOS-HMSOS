-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedStepBound
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPhysicalResponse
import Mathlib.Tactic

/-! # Response of an ordered restart to changing its incoming activities

For a common shell and normalization, the omitted local inputs cancel
in the linear trimmed difference. A marked incoming endpoint bounds
the nonlinear difference. The preceding scale's irrelevant error and
the change of the complete input have separate coefficients.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Strict carry plus marked nonlinear response for the actual ordered
Taylor restart. The two inputs are compared on the same sample grid. -/
theorem taylorJetDiameterPhysicalActivity_orderedRestart_sub_le_of_small
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin, ∃ ε q B : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧ 0 < B ∧
        ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi/c0) → ∀ {z ζ : ℂ}, ‖z‖ ≤ 1/2 → ‖ζ-1‖ ≤ 1/96 →
        ∀ (f f' : ℂ) (V V' W W' : Algebra (taylorJetDim N)),
        let b := monomialBasis (taylorJetDim N)
        let Y := (V+W) + f • taylorJetQuartic N
        let Y' := (V'+W') + f' • taylorJetQuartic N
        let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
          (P.shellCovariance c0 L k z)
        let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
        (∀ S, b.repr (V-V') S ≠ 0 →
          Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
            ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
        (∀ S, b.repr Y S ≠ 0 → Even S.card) →
        (∀ S, b.repr Y' S ≠ 0 → Even S.card) →
        R (siteLogCoefficient C W 1) = 0 →
        R (siteLogCoefficient C W' 1) = 0 →
        (∀ S, Summable fun n => ‖b.coord S (siteLogCoefficient C Y n)‖) →
        (∀ S, Summable fun n => ‖b.coord S (siteLogCoefficient C Y' n)‖) →
        ∀ {δ eI eY : ℝ}, 0 < δ → δ ≤ ε → 0 ≤ eI → 0 < eY →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y' g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ (V-V') g ≤ ENNReal.ofReal (eI*(L/N)^2)) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ (Y-Y') g ≤ ENNReal.ofReal (eY*(L/N)^2)) →
        ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
          (taylorJetGridAverage N (siteRescaleEven ζ⁻¹ (R (siteLogSum C Y - siteLogSum C Y')))) g ≤
          ENNReal.ofReal ((q*eI + B*δ*eY)*(L/N)^2) := by
  let H := Real.pi / c0
  have hH : 0 ≤ H := (div_pos Real.pi_pos hc).le
  obtain ⟨κ₁,hκ₁,hstep⟩ := P.taylorJetDiameterPhysicalActivity_orderedStep_le_of_tail c0 hc H hH
  obtain ⟨κ₂,ρ₂,hκ₂,hρ₂,htail⟩ := P.taylorJetDiameterPhysicalActivity_tail_sub_le_of_small c0 hc
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro κ hκ
  obtain ⟨q,A,R₀,hq,hq1,hA,hR₀,hstep⟩ := hstep κ ⟨hκ.1,hκ.2.trans (min_le_left _ _)⟩
  refine ⟨max R₀ ρ₂, hR₀.trans (le_max_left _ _), ?_⟩
  intro ρ hρ
  have hρ₀ : R₀ ≤ ρ := (le_max_left _ _).trans hρ
  obtain ⟨ε,K,hε,hK,htail⟩ := htail κ ⟨hκ.1,hκ.2.trans (min_le_right _ _)⟩ ρ
    ((le_max_right _ _).trans hρ)
  refine ⟨ε,(1+q)/2,A*K,hε,by linarith,by linarith,mul_pos hA hK, ?_⟩
  intro k L hL N hN hm z ζ hz hζ f f' V V' W W' b Y Y' C R hI hY hY' hW hW' hs hs'
    δ eI eY hδ hsmall heI heY hYm hYm' hIm hDm g
  have hLp : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hmesh : (L / (2 : ℝ)^(k+1)) / N ≤ H := by
    have hg := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [mul_comm] using hm)
    exact (div_le_div_of_nonneg_right (div_le_self hLp.le (one_le_pow₀ (by norm_num)))
      (Nat.cast_nonneg _)).trans hg
  let T := basisTsum b (fun n => siteLogCoefficient C Y (n+2)) -
    basisTsum b (fun n => siteLogCoefficient C Y' (n+2))
  have hn (U : Algebra (taylorJetDim N))
      (hU : ∀ S, Summable fun n => ‖b.coord S (siteLogCoefficient C U n)‖) (S) :
      Summable fun n => b.coord S
        (siteLogCoefficient (P.normalizedTaylorJetCov c0 L N k z)
          (siteScaleBy (taylorJetGeneratorScale N k) U) (n+2)) := by
    simp only [P.siteLogCoefficient_normalizedTaylorJet c0, b, coord_siteScaleBy]
    exact ((summable_nat_add_iff 2).mpr (hU S).of_norm).mul_left _
  have ht := htail z hz k hLp hN hm Y Y' hY hY' hδ hsmall heY hYm hYm' hDm (hn Y hs) (hn Y' hs')
  have hl := P.taylorTrimLinearOrdered_siteLogSum_eq_carry_add_tail_of_localTerm
    c0 hc hLp hN k z f V W hW (fun S => (hs S).of_norm)
  have hl' := P.taylorTrimLinearOrdered_siteLogSum_eq_carry_add_tail_of_localTerm
    c0 hc hLp hN k z f' V' W' hW' (fun S => (hs' S).of_norm)
  have hfirst : siteLogCoefficient C (V-V') 1 =
      siteLogCoefficient C V 1 - siteLogCoefficient C V' 1 := by
    simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
  have he : R (siteLogSum C Y - siteLogSum C Y') =
      R ((V-V') + (siteLogCoefficient C (V-V') 1 - (V-V') + T)) := by
    rw [map_sub, hl, hl', hfirst, ← map_sub]
    apply congrArg R
    dsimp only [T]
    abel
  rw [he]
  apply taylorJetDiameterPhysicalActivity_gridAverage_le L hN
  intro i
  have hb := hstep ρ hρ₀ k hL hN hmesh z hz ζ hζ (V-V') (V-V') T hI
    (fun S hS => (hI S hS).1) (eI*(L/N)^2) (eI*(L/N)^2) (K*δ*eY*(L/N)^2)
    (by positivity) (by positivity) (by positivity) hIm hIm ht i
  refine hb.trans_eq ?_
  apply congrArg ENNReal.ofReal
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
