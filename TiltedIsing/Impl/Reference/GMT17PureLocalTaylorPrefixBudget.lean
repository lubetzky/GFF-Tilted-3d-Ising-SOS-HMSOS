-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualRestart
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorVacuumRestart
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartMajorant
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalInputBound
import Mathlib.Tactic

/-! # The eventual finite-volume prefix under local convergence

At a fixed scale, convergence of the local values makes the finite
quadratic and quartic correction arbitrarily small. One coupling
radius holds the irrelevant activity in a fixed ball at every scale.
The volume threshold may depend on the scale, as.
-/

public section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem localCorrection_rescale_le_four {L : ℝ} {N k : ℕ} (κ ρ : ℝ)
    (c : ℂ) (hc : ‖c‖ ≤ 2) (r : LocalValues) (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k κ ρ (siteRescaleEven c (taylorJetLocalPolynomial L N r)) g ≤
      ENNReal.ofReal 4 * taylorJetDiameterPhysicalActivity L N k κ ρ (taylorJetLocalPolynomial L N r) g := by
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  dsimp only
  rw [repr_siteRescaleEven, norm_mul, norm_pow]
  by_cases hS : (monomialBasis (taylorJetDim N)).repr (taylorJetLocalPolynomial L N r) S = 0
  · simp only [hS,norm_zero,mul_zero,zero_mul,ENNReal.ofReal_zero,zero_le]
  obtain h|h := taylorJetLocalPolynomial_card_of_repr_ne_zero L N r S hS
  all_goals
    have hb : ‖c‖ ^ (S.card/2) ≤ 4 := by
      apply (pow_le_pow_left₀ (norm_nonneg _) hc _).trans
      rw [h]
      norm_num
    rw [mul_assoc (‖c‖ ^ (S.card/2)), ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
    simp only [mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hb) le_rfl

private theorem norm_one_add_inv_le_two {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖(1+z)⁻¹‖ ≤ 2 := by
  have h := norm_sub_norm_le (1 : ℂ) (-z)
  rw [norm_one, norm_neg, sub_neg_eq_add] at h
  have hlower : (1/2 : ℝ) ≤ ‖1+z‖ := by linarith
  rw [norm_inv]
  exact (inv_anti₀ (by norm_num) hlower).trans_eq (by norm_num)

private def TaylorPrefixAtVolume (P : GMT20Parameters) (c0 κ ρ δ t : ℝ) (k : ℕ) (L : ℝ) :
    Prop :=
  scalarPart (P.pureLocalPotential c0 t k L) = 0 ∧
  ∃ N : ℕ, 0 < N ∧ L ≤ N * (Real.pi / c0) ∧
    (∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) ∧
    ∃ (I : Algebra (taylorJetDim N)) (r : LocalValues),
      projectPureLocalModes (lowShellModes c0 L k) (P.pureLocalPotential c0 t k L) =
        projectPureLocalModes (lowShellModes c0 L k)
          (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) ∧
      (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
        Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
          ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) ∧
      (∀ a, taylorJetTranslate a I = I) ∧
      (∀ u, siteScaleBy (taylorJetChiralWeight u) I = I) ∧
      (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ I g ≤ ENNReal.ofReal (δ*(L/N)^2)) ∧
      (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ
        (siteRescaleEven (1 + P.pureLocalScalarRatio c0 t k)⁻¹ I) g ≤ ENNReal.ofReal (δ*(L/N)^2))

private theorem taylorPrefixAtVolume_zero (P : GMT20Parameters) (c0 κ ρ δ t : ℝ)
    (hc : 0 < c0) {L : ℝ} (hL : 0 < L) :
    TaylorPrefixAtVolume P c0 κ ρ δ t 0 L := by
  obtain ⟨N,hN,hgrid,hm⟩ := exists_sampleSize_spacing c0 hc hL
  have hpoly : localValuesPolynomial c0 L ⟨0,0,0⟩ = 0 := by
    simp [localValuesPolynomial,localQuadratic]
  refine ⟨map_zero _,N,hN,hm,hgrid,0,⟨0,0,0⟩,?_,?_,?_,?_,?_,?_⟩
  · have hzero : P.pureLocalPotential c0 t 0 L = 0 := by rfl
    simp only [hzero,map_zero,hpoly,zero_add]
  · simp
  · simp
  · simp
  · intro g
    unfold taylorJetDiameterPhysicalActivity rootedJetActivity
    simp
  · intro g
    rw [map_zero]
    unfold taylorJetDiameterPhysicalActivity rootedJetActivity
    simp

/-- On a sufficiently small common interval, existence of the local
limits and a uniform small bound on their ratios imply the eventual
vacuum clause. The irrelevant representatives are constructed by
induction, with a uniform bound on their normalized activities. -/
theorem pureLocalConstruction_of_localLimits_and_smallRatios
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hlim : ∀ t : ℝ, |t| < ε₀ → ∀ k : ℕ,
      LocalValuesConverge c0 (P.pureLocalPotential c0 t k) ∧
      ‖P.pureLocalScalarRatio c0 t k‖ ≤ 1/96) :
    P.PureLocalConstruction c0 := by
  obtain ⟨κmax,hκmax,hstep⟩ := P.pureLocalPotential_succ_taylorSplit_of_restartBounds c0 hc
  let κ := κmax/2
  have hκ : κ ∈ Set.Ioc 0 κmax := ⟨half_pos hκmax, by dsimp [κ]; linarith⟩
  obtain ⟨ρ,hρ,hstep⟩ := hstep κ hκ
  obtain ⟨ε,q,B,hε,hq,hq1,hB,hstep⟩ := hstep ρ le_rfl
  have hA : 0 < ρ^4 := pow_pos (zero_lt_one.trans_le hρ) _
  obtain ⟨e₀,D,he₀,hD,hbudget⟩ :=
    taylorRestart_quadratic_budget_of_tail hq.le hq1 hA hB zero_le_one hε
  let e := min ε₀ (e₀/2)
  have he : 0 < e := lt_min hε₀ (half_pos he₀)
  let δ := D*e^2
  have hδ : 0 ≤ δ := mul_nonneg hD.le (sq_nonneg e)
  have heb : |e| < e₀ := by
    rw [abs_of_pos he]
    exact (min_le_right ε₀ (e₀/2)).trans_lt (by linarith)
  obtain ⟨hsmall, hnext⟩ := hbudget e heb δ hδ le_rfl
  rw [abs_of_pos he, one_mul] at hsmall hnext
  refine ⟨e,he,?_⟩
  intro t ht
  have ht₀ : |t| < ε₀ := ht.trans_le (min_le_left _ _)
  have hinput : δ + |t| * ρ^4 + e^2 ≤ δ + ρ^4*e + e^2 := by
    rw [mul_comm (|t|) (ρ^4)]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht.le hA.le)) le_rfl
  have hstepNorm : q*δ + B*(δ + |t| * ρ^4 + e^2)^2 ≤ δ := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ hinput 2) hB.le)).trans hnext
    positivity
  have hstepAt (k : ℕ) (H : ∀ᶠ L : ℝ in atTop, TaylorPrefixAtVolume P c0 κ ρ δ t k L) :
      ∀ᶠ L : ℝ in atTop, scalarPart (P.pureLocalStepArgument c0 t k L) ≠ 0 ∧
        TaylorPrefixAtVolume P c0 κ ρ δ t (k+1) L := by
    have hlimk := hlim t ht₀ k
    have hz : ‖P.pureLocalScalarRatio c0 t k‖ ≤ 1/2 := hlimk.2.trans (by norm_num)
    have hlim' := hlim t ht₀ (k+1)
    have hcorr := anchoredCorrection_small_of_taylorActivity c0 hc k _ hlimk.1 hκ.1.le
      hρ hδ (ε := e^2/4) (by positivity)
    filter_upwards [H, hcorr, eventually_ge_atTop ((2 : ℝ)^k)] with L hL hcorr hsize
    obtain ⟨hs,N,hN,hm,hgrid,I,r,hsplit,hI,htI,hchI,hIraw,hInorm⟩ := hL
    let d := localValuesDifference r (limitLocalValues c0 (P.pureLocalPotential c0 t k))
    let z := P.pureLocalScalarRatio c0 t k
    have hW g : taylorJetDiameterPhysicalActivity L N k κ ρ
        (siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N d)) g ≤
        ENNReal.ofReal (e^2*(L/N)^2) := by
      refine (localCorrection_rescale_le_four κ ρ _ (norm_one_add_inv_le_two hz) d g).trans ?_
      refine (mul_le_mul' le_rfl (hcorr hN I r hsplit hIraw (fun S h => (hI S h).2.2) g)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring
    obtain ⟨hv,hs',I',r',hsplit',hI',htI',hchI',hbound⟩ :=
      hstep k hsize hN hm hgrid t I r hs hsplit hz htI hchI hI δ (e^2) hδ (sq_nonneg e)
        (hinput.trans hsmall) hInorm hW
    have hnorm (ζ : ℂ) (hζ : ‖ζ-1‖ ≤ 1/96) g :=
      (hbound ζ hζ g).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hstepNorm (sq_nonneg _)))
    refine ⟨hv,hs',N,hN,hm,hgrid,I',r',hsplit',hI',htI',hchI',?_,?_⟩
    · intro g
      have hone : siteRescaleEven (1 : ℂ) I' = I' := by
        apply (monomialBasis (taylorJetDim N)).ext_elem
        intro S
        rw [repr_siteRescaleEven, one_pow, one_mul]
      simpa only [inv_one, hone] using hnorm 1 (by norm_num) g
    · intro g
      exact hnorm (1 + P.pureLocalScalarRatio c0 t (k+1)) (by simpa only [add_sub_cancel_left] using hlim'.2) g
  have H (k : ℕ) : ∀ᶠ L : ℝ in atTop, TaylorPrefixAtVolume P c0 κ ρ δ t k L := by
    induction k with
    | zero =>
      exact (eventually_gt_atTop (0 : ℝ)).mono fun L hL => taylorPrefixAtVolume_zero P c0 κ ρ δ t hc hL
    | succ k ih => exact (hstepAt k ih).mono fun _ h => h.2
  intro k
  exact ⟨(hlim t ht₀ k).1, (hlim t ht₀ k).2.trans_lt (by norm_num),
    (hstepAt k (H k)).mono fun _ h => h.1⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
