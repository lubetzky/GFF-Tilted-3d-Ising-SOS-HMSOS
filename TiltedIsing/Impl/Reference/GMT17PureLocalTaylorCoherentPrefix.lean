-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedPrefix
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualHistory
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedPrefix
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPrefixBudget
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredReadout
import Mathlib.Tactic

/-! # The actual signed restart on a coherent refining-grid prefix

The four retained corners determine the local correction from the actual
potential and its ordered remainder. The same recursive remainder is used
at successive scales. This is an internal step of the construction.
-/

public section
noncomputable section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The raw remainder used in every step of the actual finite-torus prefix.
Extract the finite local correction by subtracting the readout of the
incoming remainder from the actual finite jet. -/
@[expose] def taylorActualRawPrefix (P : GMT20Parameters) (c0 t L : ℝ) (N : ℕ) :
    ℕ → Algebra (taylorJetDim N)
  | 0 => 0
  | k+1 =>
    let I := P.taylorActualRawPrefix c0 t L N k
    let r := localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t k L))
      (finiteLocalValues c0 L (taylorJetReadout c0 L N I))
    P.taylorRawRestartHistory c0 L N (P.pureLocalScalarRatio c0 t)
      (P.taylorActualCompleteInput c0 t L N (fun _ => I) (fun _ => r)) (k+1)

/-- The complete signed input of the recursive actual prefix. -/
@[expose] def taylorActualPrefixInput (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) :
    Algebra (taylorJetDim N) :=
  let raw := P.taylorActualRawPrefix c0 t L N
  let r j := localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t j L))
    (finiteLocalValues c0 L (taylorJetReadout c0 L N (raw j)))
  P.taylorActualCompleteInput c0 t L N raw r k

/-- The normalized actual prefix has the restart required by the physical
recurrence. The incoming ratio belongs to scale `k`; the output ratio
belongs to scale `k+1`. -/
theorem taylorActualRawPrefix_normalized_succ
    (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) :
    siteRescaleEven (1 + P.pureLocalScalarRatio c0 t (k+1))⁻¹
        (P.taylorActualRawPrefix c0 t L N (k+1)) =
      P.taylorOrderedSignedRestart c0 L N k (P.pureLocalScalarRatio c0 t k)
        (1 + P.pureLocalScalarRatio c0 t (k+1)) (P.taylorActualPrefixInput c0 t L N k) := by
  rw [P.taylorOrderedSignedRestart_eq_normalized_raw]
  rfl

/-- At a fixed terminal scale, the recursively defined signed prefix
represents the actual potential at every preceding scale, with a single
coupling radius and activity budget. Earlier local convergence and the
bound on earlier scalar ratios remain proof obligations. -/
theorem taylorActualRawPrefix_represents_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ a ∈ Set.Ioo 0 ε, ∀ t : ℝ, |t| ≤ a →
          ∀ J : ℕ,
            (∀ j < J, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
              ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
            ∀ᶠ L : ℝ in atTop,
              (∀ j < J, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0) ∧
              ∀ k ≤ J,
                let N := limitGridSize c0 L
                let I := P.taylorActualRawPrefix c0 t L N k
                let V := P.pureLocalPotential c0 t k L
                let r := localValuesDifference (finiteLocalValues c0 L V)
                  (finiteLocalValues c0 L (taylorJetReadout c0 L N I))
                scalarPart V = 0 ∧
                projectPureLocalModes (lowShellModes c0 L k) V =
                  projectPureLocalModes (lowShellModes c0 L k)
                    (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) ∧
                (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
                  Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
                    ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) ∧
                (∀ b, taylorJetTranslate b I = I) ∧
                (∀ u, siteScaleBy (taylorJetChiralWeight u) I = I) ∧
                ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 → ∀ g,
                  taylorJetDiameterPhysicalActivity L N k κ ρ (siteRescaleEven ζ⁻¹ I) g ≤
                    ENNReal.ofReal ((D*a^2)*(L/N)^2) := by
  obtain ⟨κmax,hκmax,hstep⟩ := P.pureLocalPotential_succ_orderedTaylorSplit_of_restartBounds c0 hc
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  obtain ⟨ρmin,hρmin,hstep⟩ := hstep κ hκ
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  obtain ⟨s,q,B,hs,hq,hq1,hB,hstep⟩ := hstep ρ hρ
  have hρ₁ : 1 ≤ ρ := hρmin.trans hρ
  have hA : 0 < ρ^4 := pow_pos (zero_lt_one.trans_le hρ₁) _
  obtain ⟨ε,D,hε,hD,hbudget⟩ := taylorRestart_quadratic_budget_of_tail hq.le hq1 hA hB zero_le_one hs
  refine ⟨ε,D,hε,hD,?_⟩
  intro a ha t ht J hlim
  let δ := D*a^2
  have hδ : 0 ≤ δ := mul_nonneg hD.le (sq_nonneg a)
  obtain ⟨hsmall,hnext⟩ := hbudget a (by simpa only [abs_of_pos ha.1] using ha.2) δ hδ le_rfl
  rw [abs_of_pos ha.1, one_mul] at hsmall hnext
  have hinput : δ + |t| * ρ^4 + a^2 ≤ δ + ρ^4*a + a^2 := by
    rw [mul_comm (|t|)]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hA.le)) le_rfl
  have hstepNorm : q*δ + B*(δ + |t| * ρ^4 + a^2)^2 ≤ δ := by
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hinput 2) hB.le)).trans hnext
  induction J with
  | zero =>
    refine Eventually.of_forall fun L => ⟨fun j hj => (Nat.not_lt_zero j hj).elim, ?_⟩
    intro k hk
    have hk0 := Nat.eq_zero_of_le_zero hk
    subst k
    have hz : finiteLocalValues c0 L (0 : Alg (irDim c0 L)) = ⟨0,0,0⟩ := finiteLocalValues_zero' c0 L
    have hpot : P.pureLocalPotential c0 t 0 L = 0 := rfl
    simp only [taylorActualRawPrefix, hpot, map_zero, hz, localValuesDifference, sub_self]
    refine ⟨by simp, ?_, by simp, by simp, by simp, ?_⟩
    · simp [localValuesPolynomial, localQuadratic]
    · intro ζ hζ g
      simp [taylorJetDiameterPhysicalActivity, rootedJetActivity]
  | succ J ih =>
    have hk := hlim J (Nat.lt_succ_self J)
    have hcorr := anchoredCorrection_small_of_taylorActivity c0 hc J _ hk.1 hκ.1.le
      hρ₁ hδ (ε := a^2/4) (div_pos (pow_pos ha.1 2) (by norm_num))
    filter_upwards [ih (fun j hj => hlim j (Nat.lt_succ_of_lt hj)), hcorr,
      eventually_limitGridSize_admissible hc J,
      eventually_ge_atTop ((2 * Real.pi / c0) * 2^(J+1))] with L hin hcorr hgrid hcorner
    obtain ⟨hL,hsize,hN,hm,hgrid,-⟩ := hgrid
    let N := limitGridSize c0 L
    let I := P.taylorActualRawPrefix c0 t L N J
    let r := localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t J L))
      (finiteLocalValues c0 L (taylorJetReadout c0 L N I))
    obtain ⟨hscalar,hsplit,hI,htI,hchI,hInorm⟩ := hin.2 J le_rfl
    let d := localValuesDifference r (limitLocalValues c0 (P.pureLocalPotential c0 t J))
    let z := P.pureLocalScalarRatio c0 t J
    have hz : ‖z‖ ≤ 1/2 := hk.2.trans (by norm_num)
    have hraw := orderedTaylorPrefixAtVolume_activity
      (κ := κ) (ρ := ρ) (δ := δ) (k := J) I hInorm
    have hW g : taylorJetDiameterPhysicalActivity L N J κ ρ
        (siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N d)) g ≤
          ENNReal.ofReal (a^2*(L/N)^2) := by
      refine (localCorrection_rescale_le_four κ ρ _ (norm_one_add_inv_le_two hz) d g).trans ?_
      refine (mul_le_mul' le_rfl (hcorr hN I r hsplit hraw (fun S h => (hI S h).2.2) g)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring
    have hnorm := hInorm (1+z) (by simpa only [add_sub_cancel_left] using hk.2)
    obtain ⟨hv,hs',_,r',hsplit',hI',htI',hchI',hbound⟩ :=
      hstep J hsize hN hm hgrid t I r hscalar hsplit hz htI hchI hI δ (a^2)
        hδ (sq_nonneg a) (hinput.trans hsmall) hnorm hW
    refine ⟨fun j hj => ?_, fun k hk => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hin.1 j h
      · exact hv
    · rcases Nat.lt_or_eq_of_le hk with h | rfl
      · exact hin.2 k (Nat.le_of_lt_succ h)
      · let I' := P.taylorActualRawPrefix c0 t L N (J+1)
        have hrestart : I' =
            taylorJetGridAverage N (taylorTrimLinearOrdered c0 L J taylorTrimLegLexRank false
              (siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
                (P.shellCovariance c0 L J z))
                (siteRescaleEven (1+z)⁻¹ I + siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N d) +
                  ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N))) := by
          simp only [I', taylorActualRawPrefix, taylorRawRestartHistory, taylorActualCompleteInput,
            map_add, add_comm (((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N)]
          rfl
        rw [← hrestart] at hsplit' hI' htI' hchI' hbound
        have hr := finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hL (J+1)
          hcorner _ _ r' hsplit'
        have hr' : localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t (J+1) L))
            (finiteLocalValues c0 L (taylorJetReadout c0 L N I')) = r' := by
          rw [← hr]
          cases r'
          simp [localValuesDifference, sub_sub_cancel]
        refine ⟨hs', ?_, hI', htI', hchI', fun ζ hζ g => ?_⟩
        · change projectPureLocalModes (lowShellModes c0 L (J+1))
              (P.pureLocalPotential c0 t (J+1) L) =
            projectPureLocalModes (lowShellModes c0 L (J+1))
              (taylorJetReadout c0 L N I' +
                localValuesPolynomial c0 L (localValuesDifference
                  (finiteLocalValues c0 L (P.pureLocalPotential c0 t (J+1) L))
                  (finiteLocalValues c0 L (taylorJetReadout c0 L N I'))))
          rw [hr']
          exact hsplit'
        · exact (hbound ζ hζ g).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hstepNorm (sq_nonneg _)))

end TiltedIsing.Impl.Reference.GMT20Parameters
end
