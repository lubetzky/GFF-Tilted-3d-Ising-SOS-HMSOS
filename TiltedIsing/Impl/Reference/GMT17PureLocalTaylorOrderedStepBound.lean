-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedSummation
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedOnsite
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterVacuum
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import Mathlib.Tactic

/-! # The uniform norm estimate for the ordered Taylor restart

This uses the original Gram dilation, weighted shell rows, and
short-memory carry. The sorted head affects only the Taylor patch
sum, for which the constants are uniform in the ordering.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- The spatially ordered one-shell bound separates the strict carry,
the contracted linear term and the nonlinear tail. -/
theorem taylorJetDiameterPhysicalActivity_orderedStep_le_of_tail (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ q B ρmin : ℝ, 0 < q ∧ q < 1 ∧ 0 < B ∧ 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
        (L / (2 : ℝ)^(k+1)) / N ≤ H → ∀ z : ℂ, ‖z‖ ≤ 1/2 →
        ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/96 → ∀ (V Y T : Algebra (taylorJetDim N)),
        (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 →
          Even S.card ∧ 2 ≤ S.card ∧ TiltedIsing.Impl.RG.shortMemoryLocalizationGain S.card ≤
            ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
        (∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 → Even S.card) →
        ∀ δ α β : ℝ, 0 ≤ δ → 0 ≤ α → 0 ≤ β →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal δ) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal α) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) T g ≤ ENNReal.ofReal β) →
        ∀ g,
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
            (siteRescaleEven ζ⁻¹ (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (V + (siteLogCoefficient C Y 1 - Y + T)))) g ≤
            ENNReal.ofReal (q * δ + (1 - q) / 2 * α + B * β) := by
  obtain ⟨κmax, hκmax, htrim⟩ := taylorJetDiameterPhysicalActivity_trimOrdered_le c0 hc H hH
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨B, hB, htrim⟩ := htrim κ hκ
  let q : ℝ := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let σ := max 1 (Real.sqrt (2 * B / (1 - q)))
  have hσ : 1 ≤ σ := le_max_left _ _
  have hbound : B * (σ^2)⁻¹ ≤ (1 - q) / 2 := by
    have hsq : 2 * B / (1 - q) ≤ σ^2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 2 * B / (1-q))]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
    have h := (div_le_iff₀ (by linarith : 0 < 1-q)).mp hsq
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < σ^2)]
    nlinarith only [h]
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ρmin := 16 * max 1 (σ * γ)
  have hρmin : 1 ≤ ρmin := by dsimp [ρmin]; linarith [le_max_left 1 (σ * γ)]
  refine ⟨q, B, ρmin, hq, hq1, hB, hρmin, ?_⟩
  intro ρ hρ k L hL N hN hm z hz ζ hζ V Y T hV hYe δ α β hδ hα hβ hVm hYm hTm g
  dsimp only
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  let U := siteLogCoefficient C Y 1 - Y
  have hL' : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hρ' : 0 ≤ ρ := zero_le_one.trans (hρmin.trans hρ)
  have h7 : 1 ≤ 7 * ρ / 8 := by dsimp [ρmin] at hρ; linarith [le_max_left 1 (σ*γ)]
  have hR : 7 * ρ / 8 + max 1 (σ * γ) ≤ ρ := by dsimp [ρmin] at hρ; linarith [le_max_left 1 (σ*γ)]
  have hUm (p : Fin (2 * taylorJetDim N)) :
      taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) U p ≤ ENNReal.ofReal ((σ^2)⁻¹ * α) := by
    have hh := taylorJetDiameterPhysicalActivity_contraction_le P c0 hc hL' N k hz hκ.1.le hσ h7 hR Y hYe p
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hh.trans (mul_le_mul' le_rfl (hYm p))
  have hCU : taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
      (siteRescaleEven ζ⁻¹ (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false U)) g ≤
        ENNReal.ofReal ((1-q)/2 * α) := by
    refine (htrim k hL taylorTrimLegLexRank hN hm hρ' ζ hζ U _ (by positivity) hUm g).trans ?_
    exact ENNReal.ofReal_le_ofReal (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbound hα)
  have hCV := taylorJetDiameterPhysicalActivity_carry_le_of_support (ρ := ρ) hL' N k hκ.1.le ζ hζ V hV g
  have hCT := htrim k hL taylorTrimLegLexRank hN hm hρ' ζ hζ T β hβ hTm g
  change taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
    (siteRescaleEven ζ⁻¹ (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (V + (U + T)))) g ≤ _
  simp only [map_add, taylorTrimLinearOrdered_eq_self_of_irrelevant taylorTrimLegLexRank c0 L k V hV]
  apply (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
  refine (add_le_add (hCV.trans (mul_le_mul' le_rfl (hVm g)))
    ((taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans (add_le_add hCU hCT))).trans ?_
  rw [← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_assoc]

/-- The local correction and prescribed quartic disappear from the
linear ordered remainder. Their higher-order contributions remain in
the same connected tail. -/
theorem taylorTrimLinearOrdered_siteLogSum_eq_carry_add_tail_of_localTerm
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : ℕ) (z f : ℂ)
    (V W : Algebra (taylorJetDim N)) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    let Y := (V+W) + f • taylorJetQuartic N
    let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
    R (siteLogCoefficient C W 1) = 0 →
    (∀ S, Summable fun n => (monomialBasis (taylorJetDim N)).coord S
      (siteLogCoefficient C Y n)) →
    R (siteLogSum C Y) = R (V + (siteLogCoefficient C V 1 - V +
      basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2)))) := by
  dsimp only
  intro hW hsum
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  let Y := (V+W) + f • taylorJetQuartic N
  let T := basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2))
  let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
  have hlin : siteLogCoefficient C Y 1 =
      siteLogCoefficient C V 1 + siteLogCoefficient C W 1 + f • taylorJetQuartic N := by
    have h := P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN k z
    change siteLogCoefficient C (taylorJetQuartic N) 1 = _ at h
    have he : siteLogCoefficient C Y 1 = siteLogCoefficient C V 1 +
        siteLogCoefficient C W 1 + f • siteLogCoefficient C (taylorJetQuartic N) 1 := by
      simp [Y, siteLogCoefficient, gaussianCovarianceJointCumulant,
        gaussianJointCumulant_singleton, externalCovarianceFunctional_doubled]
    rw [he, h]
  change R (siteLogCoefficient C W 1) = 0 at hW
  change ∀ S, Summable fun n => (monomialBasis (taylorJetDim N)).coord S
    (siteLogCoefficient C Y n) at hsum
  have hQ : R (taylorJetQuartic N) = 0 :=
    taylorTrimLinearOrdered_taylorJetQuartic_eq_zero taylorTrimLegLexRank c0 L k
  change R (siteLogSum C Y) = R (V + (siteLogCoefficient C V 1 - V + T))
  rw [show siteLogSum C Y = siteLogCoefficient C Y 1 + T from siteLogSum_eq_first_add_tail C Y hsum, hlin]
  simp only [map_add, map_sub, map_smul, hW, hQ, smul_zero, add_zero]
  abel

/-- The normalized averaged restart has a strict linear contraction
on the irrelevant activity. The local correction only affects the
bound on the connected tail. -/
theorem taylorJetDiameterPhysicalActivity_orderedRestart_le_of_tail (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) (H : ℝ) (hH : 0 ≤ H) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ q B ρmin : ℝ, 0 < q ∧ q < 1 ∧ 0 < B ∧ 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
        (L / (2 : ℝ)^(k+1)) / N ≤ H → ∀ z : ℂ, ‖z‖ ≤ 1/2 →
        ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/96 →
        ∀ (f : ℂ) (V W : Algebra (taylorJetDim N)),
        (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 →
          Even S.card ∧ 2 ≤ S.card ∧ TiltedIsing.Impl.RG.shortMemoryLocalizationGain S.card ≤
            ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
        let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
          (P.shellCovariance c0 L k z)
        let Y := (V + W) + f • taylorJetQuartic N
        let T := basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2))
        taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogCoefficient C W 1) = 0 →
        (∀ S, Summable fun n => (monomialBasis (taylorJetDim N)).coord S
          (siteLogCoefficient C Y n)) →
        ∀ δ β : ℝ, 0 ≤ δ → 0 ≤ β →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal δ) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) T g ≤ ENNReal.ofReal β) →
        ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
          (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
            (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogSum C Y)))) g ≤
          ENNReal.ofReal (q * δ + B * β) := by
  obtain ⟨κmax, hκmax, hstep⟩ := taylorJetDiameterPhysicalActivity_orderedStep_le_of_tail P c0 hc H hH
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨q, B, ρmin, hq, hq1, hB, hρmin, h⟩ := hstep κ hκ
  refine ⟨(1+q)/2, B, ρmin, by linarith, by linarith, hB, hρmin, ?_⟩
  intro ρ hρ k L hL N hN hm z hz ζ hζ f V W hV
  dsimp only
  intro hW hsum δ β hδ hβ hVm hTm g
  have hL' : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  apply taylorJetDiameterPhysicalActivity_gridAverage_le L hN
  intro i
  rw [P.taylorTrimLinearOrdered_siteLogSum_eq_carry_add_tail_of_localTerm c0 hc hL' hN k z f V W hW hsum]
  refine (h ρ hρ k hL hN hm z hz ζ hζ V V _ hV (fun S hS => (hV S hS).1)
    δ δ β hδ hδ hβ hVm hVm hTm i).trans ?_
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

/-- The exact Taylor restart, including a small local correction
whose contracted linear term is removed by localization, has a strict
linear carry and a quadratic bound on all nonlinear terms. -/
theorem taylorJetDiameterPhysicalActivity_orderedRestart_le_of_small
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∃ ε q B : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧ 0 < B ∧
          ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
          L ≤ N * (Real.pi / c0) → ∀ z : ℂ, ‖z‖ ≤ 1/2 →
          ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1/96 →
          ∀ (t : ℝ) (V W : Algebra (taylorJetDim N)),
          (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 →
            Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
              ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
          (∀ S, (monomialBasis (taylorJetDim N)).repr W S ≠ 0 → Even S.card ∧ 2 ≤ S.card) →
          ∀ δ e : ℝ, 0 ≤ δ → 0 ≤ e → δ + |t| * ρ^4 + e ≤ ε →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ W g ≤ ENNReal.ofReal (e*(L/N)^2)) →
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          let Y := (V + W) + ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
          taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogCoefficient C W 1) = 0 →
          (∀ S, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord S
              (siteLogCoefficient C Y n)‖) ∧
          ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
            (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
              (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogSum C Y)))) g ≤
            ENNReal.ofReal ((q*δ + B*(δ + |t| * ρ^4 + e)^2)*(L/N)^2) := by
  let H := Real.pi / c0
  have hH : 0 ≤ H := (div_pos Real.pi_pos hc).le
  obtain ⟨κ₁,hκ₁,hstep⟩ := taylorJetDiameterPhysicalActivity_orderedRestart_le_of_tail P c0 hc H hH
  obtain ⟨κ₂,ρ₂,hκ₂,_,htail⟩ := taylorJetDiameterPhysicalActivity_tail_le_of_small P c0 hc
  obtain ⟨ρ₃,ε₃,hρ₃,hε₃,hsum⟩ := summable_taylorJet_log_of_diameterActivity P c0 hc
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, ?_⟩
  intro κ hκ
  obtain ⟨q,B,ρ₁,hq,hq1,hB,hρ₁,hstep⟩ := hstep κ ⟨hκ.1,hκ.2.trans (min_le_left _ _)⟩
  let R := max ρ₁ (max ρ₂ ρ₃)
  refine ⟨R, hρ₁.trans (le_max_left _ _), ?_⟩
  intro ρ hρ
  have hρ₂ : ρ₂ ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
  have hρ₃ : ρ₃ ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
  have hρ₀ : 1 ≤ ρ := hρ₁.trans ((le_max_left _ _).trans hρ)
  obtain ⟨ε,K,hε,hK,htail⟩ := htail κ ⟨hκ.1,hκ.2.trans (min_le_right _ _)⟩ ρ hρ₂
  refine ⟨min ε ε₃,q,B*K,lt_min hε hε₃,hq,hq1,mul_pos hB hK,?_⟩
  intro k L hL N hN hm z hz ζ hζ t V W hV hW δ e hδ he hsmall hVm hWm C Y hWtrim
  let Q := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
  let u := δ + |t| * ρ^4 + e
  let cell := (L/N)^2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hLp : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  have hmesh : (L / (2 : ℝ)^(k+1)) / N ≤ H := by
    have hg := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [mul_comm] using hm)
    exact (div_le_div_of_nonneg_right
      (div_le_self hLp.le (one_le_pow₀ (by norm_num))) (Nat.cast_nonneg _)).trans hg
  have hYsupp S (hn : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) :
      Even S.card ∧ 2 ≤ S.card := by
    by_contra h
    have hV₀ : (monomialBasis (taylorJetDim N)).repr V S = 0 := by
      by_contra hv
      exact h ⟨(hV S hv).1,(hV S hv).2.1⟩
    have hW₀ : (monomialBasis (taylorJetDim N)).repr W S = 0 := by
      by_contra hw
      exact h (hW S hw)
    have hQ₀ : (monomialBasis (taylorJetDim N)).repr (taylorJetQuartic N) S = 0 := by
      by_contra hq
      apply h
      rw [taylorJetQuartic_card_of_repr_ne_zero N S hq]
      decide
    exact hn (by simp [Y, hV₀, hW₀, hQ₀])
  have hY₀ : (monomialBasis (taylorJetDim N)).repr Y ∅ = 0 := by
    by_contra h
    have := (hYsupp ∅ h).2
    simp at this
  have hYm g : taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (u*cell) := by
    have hQ := taylorJetDiameterPhysicalActivity_quartic_le L N k t hκ.1.le (zero_le_one.trans hρ₀) g
    refine (taylorJetDiameterPhysicalActivity_add_le L N k κ ρ (V+W) Q g).trans ?_
    refine (add_le_add ((taylorJetDiameterPhysicalActivity_add_le L N k κ ρ V W g).trans
      (add_le_add (hVm g) (hWm g))) hQ).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply congrArg ENNReal.ofReal
    dsimp [u,cell]
    ring
  have hYeven S (h : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) := (hYsupp S h).1
  have hs := hsum ρ hρ₃ κ hκ.1.le z hz k hLp hN hm Y hY₀ hYeven fun g =>
    (hYm g).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (hsmall.trans (min_le_right _ _)) (sq_nonneg _)))
  have ht := htail z hz k hLp hN hm Y hYeven u hu (hsmall.trans (min_le_left _ _)) hYm
  refine ⟨hs, fun g => ?_⟩
  have hb := hstep ρ ((le_max_left _ _).trans hρ) k hL hN hmesh z hz ζ hζ
    ((t : ℂ) * ((L : ℂ)/N)^2) V W hV hWtrim (fun S => (hs S).of_norm)
    (δ*cell) (K*u^2*cell) (by dsimp [cell]; positivity) (by dsimp [cell]; positivity) hVm ht g
  refine hb.trans_eq ?_
  apply congrArg ENNReal.ofReal
  dsimp [u,cell]
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
