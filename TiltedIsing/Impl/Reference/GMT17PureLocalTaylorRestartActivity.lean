-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorProjectedAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityStep
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalCorrection
import Mathlib.Tactic

/-! # Averaged restart bound with the finite local correction

The first-order local cancellation leaves only the previous irrelevant
interaction in the linear activity bound. Both local inputs enter the
quadratic connected tail. Translation averaging preserves the uniform
bound at the next scale. This is an induction step with
the Taylor localization of GMT20 Appendix B.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- The normalized averaged restart has a strict linear contraction
on the irrelevant activity. The local correction only affects the
bound on the connected tail. -/
theorem taylorJetDiameterPhysicalActivity_restart_le_of_tail (P : GMT20Parameters)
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
        taylorTrimLinear c0 L k false (siteLogCoefficient C W 1) = 0 →
        (∀ S, Summable fun n => (monomialBasis (taylorJetDim N)).coord S
          (siteLogCoefficient C Y n)) →
        ∀ δ β : ℝ, 0 ≤ δ → 0 ≤ β →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal δ) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8) T g ≤ ENNReal.ofReal β) →
        ∀ g, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
          (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
            (taylorTrimLinear c0 L k false (siteLogSum C Y)))) g ≤
          ENNReal.ofReal (q * δ + B * β) := by
  obtain ⟨κmax, hκmax, hstep⟩ := taylorJetDiameterPhysicalActivity_step_le_of_tail P c0 hc H hH
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨q, B, ρmin, hq, hq1, hB, hρmin, h⟩ := hstep κ hκ
  refine ⟨(1+q)/2, B, ρmin, by linarith, by linarith, hB, hρmin, ?_⟩
  intro ρ hρ k L hL N hN hm z hz ζ hζ f V W hV
  dsimp only
  intro hW hsum δ β hδ hβ hVm hTm g
  have hL' : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hL
  apply taylorJetDiameterPhysicalActivity_gridAverage_le L hN
  intro i
  rw [taylorTrimLinear_siteLogSum_eq_carry_add_tail_of_localTerm c0 L k P hc hL' hN z f V W hW hsum]
  refine (h ρ hρ k hL hN hm z hz ζ hζ V V _ hV (fun S hS => (hV S hS).1)
    δ δ β hδ hδ hβ hVm hVm hTm i).trans ?_
  apply ENNReal.ofReal_le_ofReal
  ring_nf
  rfl

end TiltedIsing.Impl.Reference.GMT20Parameters
