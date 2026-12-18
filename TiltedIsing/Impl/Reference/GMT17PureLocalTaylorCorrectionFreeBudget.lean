-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionRemoval
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionRemoval
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedStepBound
import Mathlib.Tactic

/-! # Uniform bounds for the correction-free signed prefix

The signed ordered restart closes on the quadratic activity ball when
the only local input is the prescribed quartic. The same induction
gives absolute coordinate summability of the outgoing logarithm at
each scale in the volume window, as needed in GMT20 Appendix B.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG SiteCluster TwoBlock

/-- The correction-free ordered restart has a quadratic activity bound
and an absolutely summable shell log on a coupling interval independent
of the number of shells. The outgoing log only requires ratios through
its own shell. -/
theorem taylorCorrectionFreePrefix_activity_and_summable_of_smallRatios
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin, ∃ a D : ℝ, 0 < a ∧ 0 < D ∧
        ∀ (t : ℝ), |t| ≤ a → ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
        ∀ {N : ℕ}, 0 < N → L ≤ N * (Real.pi / c0) →
        (∀ j ≤ k, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        let V := P.taylorCorrectionFreePrefix c0 t L N k
        let Y := V + ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
        let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
          (P.shellCovariance c0 L k (P.pureLocalScalarRatio c0 t k))
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤
          ENNReal.ofReal ((D*|t|^2)*(L/N)^2)) ∧
        ∀ S, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord S
          (siteLogCoefficient C Y n)‖ := by
  obtain ⟨κmax,hκmax,hstep⟩ := P.taylorJetDiameterPhysicalActivity_orderedRestart_le_of_small c0 hc
  refine ⟨κmax,hκmax,fun κ hκ => ?_⟩
  obtain ⟨ρmin,hρmin,hstep⟩ := hstep κ hκ
  refine ⟨ρmin,hρmin,fun ρ hρ => ?_⟩
  obtain ⟨ε,q,B,hε,hq,hq1,hB,hstep⟩ := hstep ρ hρ
  have hρ1 : 1 ≤ ρ := hρmin.trans hρ
  let D := 4*B*ρ^8/(1-q)
  have hD : 0 < D := div_pos (by positivity) (sub_pos.mpr hq1)
  let a := min (ρ^4/D) (ε/(2*ρ^4))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  refine ⟨a,D,ha,hD,?_⟩
  intro t ht k L hL N hN hm hz
  let δ := D*|t|^2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have htD : |t| *D ≤ ρ^4 :=
    (le_div_iff₀ hD).mp (ht.trans (min_le_left _ _))
  have htε : |t| *(2*ρ^4) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (ht.trans (min_le_right _ _))
  have hload : δ+|t| *ρ^4 ≤ 2*ρ^4*|t| := by
    dsimp only [δ]
    nlinarith only [mul_le_mul_of_nonneg_right htD (abs_nonneg t)]
  have hload0 : 0 ≤ δ+|t| *ρ^4 := by positivity
  have hsmall : δ + |t| *ρ^4 + 0 ≤ ε := by
    linarith only [hload, htε, show |t| *(2*ρ^4) = 2*ρ^4*|t| by ring]
  have hrec : q*δ + B*(δ+|t| *ρ^4+0)^2 ≤ δ := by
    have hs := pow_le_pow_left₀ hload0 hload 2
    have hD' : (1-q)*D = 4*B*ρ^8 := by
      rw [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr hq1.ne')]
    rw [add_zero]
    calc
      _ ≤ q*δ + B*(2*ρ^4*|t|)^2 := add_le_add_right (mul_le_mul_of_nonneg_left hs hB.le) _
      _ = δ := by calc
        _ = q*δ + (4*B*ρ^8)*|t|^2 := by ring
        _ = δ := by rw [← hD']; dsimp [δ]; ring
  let z := P.pureLocalScalarRatio c0 t
  let V (j : ℕ) := P.taylorCorrectionFreePrefix c0 t L N j
  let C (j : ℕ) := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L j (z j))
  have hnext (j : ℕ) (hj : j ≤ k) (ζ : ℂ) (hζ : ‖ζ-1‖ ≤ 1/96)
      (hV : ∀ g, taylorJetDiameterPhysicalActivity L N j κ ρ (V j) g ≤
        ENNReal.ofReal (δ*(L/N)^2)) :=
    hstep j ((pow_le_pow_right₀ (by norm_num) hj).trans hL) hN hm (z j)
      ((hz j hj).trans (by norm_num)) ζ hζ t (V j) 0
      (P.correctionFreePrefix_support c0 t L N j) (by simp) δ 0 hδ le_rfl hsmall hV
      (by simp [taylorJetDiameterPhysicalActivity,rootedJetActivity])
      (by simp [siteLogCoefficient,gaussianCovarianceJointCumulant,gaussianJointCumulant_singleton])
  have hV (j : ℕ) (hj : j ≤ k) : ∀ g,
      taylorJetDiameterPhysicalActivity L N j κ ρ (V j) g ≤ ENNReal.ofReal (δ*(L/N)^2) := by
    induction j with
    | zero => simp [V,taylorCorrectionFreePrefix,taylorJetDiameterPhysicalActivity,rootedJetActivity]
    | succ j ih =>
      have hζ : ‖(1+z (j+1))-1‖ ≤ 1/96 := by
        simpa only [add_sub_cancel_left] using hz (j+1) hj
      have hs := (hnext j (Nat.le_of_succ_le hj) (1+z (j+1)) hζ
        (ih (Nat.le_of_succ_le hj))).2
      intro g
      have h := (hs g).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hrec (sq_nonneg _)))
      simpa only [V,taylorCorrectionFreePrefix,taylorOrderedSignedRestart,z,add_zero] using h
  refine ⟨hV k le_rfl,?_⟩
  simpa only [add_zero] using (hnext k le_rfl 1 (by norm_num) (hV k le_rfl)).1

end TiltedIsing.Impl.Reference.GMT20Parameters
