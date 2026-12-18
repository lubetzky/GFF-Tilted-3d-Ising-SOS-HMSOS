-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredConvergence
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarPrefix
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedResponse
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedOnsite
import Mathlib.Tactic

/-! # Removing the vanishing local correction at a fixed scale

The comparison keeps the shell and normalization history fixed. Both
prefixes receive the same prescribed quartic, so the marked endpoint
is the difference of the irrelevant interactions and the actual
finite local correction.
-/

public section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The torus ordered prefix at the actual ratios with only the prescribed
quartic in its local input. -/
@[expose] noncomputable def taylorCorrectionFreePrefix
    (P : GMT20Parameters) (c0 t L : ℝ) (N : ℕ) : ℕ → Algebra (taylorJetDim N)
  | 0 => 0
  | k+1 =>
    P.taylorOrderedSignedRestart c0 L N k (P.pureLocalScalarRatio c0 t k)
      (1+P.pureLocalScalarRatio c0 t (k+1))
      (taylorCorrectionFreePrefix P c0 t L N k + ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N)

private theorem correctionFreeInput_nonempty_even (c0 t L : ℝ) (N : ℕ)
    (I : Algebra (taylorJetDim N))
    (hI : ∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 → S.Nonempty ∧ Even S.card)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr
      (I + ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N) S ≠ 0) : S.Nonempty ∧ Even S.card := by
  by_contra h
  have hi := not_not.mp (mt (hI S) h)
  have hq : (monomialBasis (taylorJetDim N)).repr (taylorJetQuartic N) S = 0 := by
    by_contra hn
    have h4 := taylorJetQuartic_card_of_repr_ne_zero N S hn
    exact h ⟨Finset.card_pos.mp (by omega), by rw [h4]; decide⟩
  exact hS (by simp [hi,hq])

private theorem correctionFreePrefix_support (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) :
    ∀ S, (monomialBasis (taylorJetDim N)).repr (P.taylorCorrectionFreePrefix c0 t L N k) S ≠ 0 →
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  induction k with
  | zero => simp [taylorCorrectionFreePrefix]
  | succ k ih =>
    let Y := P.taylorCorrectionFreePrefix c0 t L N k +
      ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
    let z := P.pureLocalScalarRatio c0 t
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
    change ∀ S, (monomialBasis (taylorJetDim N)).repr (taylorJetGridAverage N
      (siteRescaleEven (1+z (k+1))⁻¹ (R (siteLogSum C Y)))) S ≠ 0 → _
    apply taylorJetGridAverage_irrelevant_of_support
    intro S hS
    refine taylorTrimLinearOrdered_irrelevant_of_even c0 L k taylorTrimLegLexRank (siteLogSum C Y) ?_ S ?_
    · intro T hT
      exact siteLogSum_even_of_even C Y (fun U hU =>
        (correctionFreeInput_nonempty_even c0 t L N _ (fun V hV => by
          obtain ⟨he,h2,_⟩ := ih V hV
          exact ⟨Finset.card_pos.mp (by omega),he⟩) U
            (by simpa only [Module.Basis.coord_apply] using hU)).2) T
        (by simpa only [Module.Basis.coord_apply] using hT)
    · intro h
      exact hS (by simp only [repr_siteRescaleEven, show R (siteLogSum C Y) =
        taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogSum C Y) from rfl, h,mul_zero])

/-- At each fixed incoming scale, the normalized actual prefix approaches
the correction-free prefix in rooted activity density. The coupling
interval and norm are independent of the terminal scale or the tolerance. -/
theorem taylorActualPrefix_sub_correctionFree_eventually_small_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {cap : ℝ} (hcap : 0 < cap) (valenceFloor : ℝ → ℝ) :
    ∃ κ ρ a : ℝ, 0 < κ ∧ κ ≤ cap ∧ 1 ≤ ρ ∧ valenceFloor κ ≤ ρ ∧ 0 < a ∧
      ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
        (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
          ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop,
          let N := limitGridSize c0 L
          ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ
            (P.taylorActualNormalizedPrefix c0 t L N k - P.taylorCorrectionFreePrefix c0 t L N k) g ≤
              ENNReal.ofReal (η*(L/N)^2) := by
  obtain ⟨κA,hκA,hAb⟩ := P.taylorActualInputActivity_of_earlierLocalLimits c0 hc
  obtain ⟨κR,hκR,hRb⟩ := P.taylorJetDiameterPhysicalActivity_orderedRestart_sub_le_of_small c0 hc
  obtain ⟨ρS,εS,hρS,hεS,hSb⟩ := P.summable_taylorJet_log_of_diameterActivity c0 hc
  let κ := min cap (min κA κR)
  have hκ : 0 < κ := lt_min hcap (lt_min hκA hκR)
  obtain ⟨ρA,hρA,hAb⟩ := hAb κ ⟨hκ,(min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨ρR,hρR,hRb⟩ := hRb κ ⟨hκ,(min_le_right _ _).trans (min_le_right _ _)⟩
  let ρ := max (max ρS (max ρA ρR)) (valenceFloor κ)
  have hρS' : ρS ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hρ : 1 ≤ ρ := hρS.trans hρS'
  obtain ⟨εA,D,hεA,hD,hAb⟩ := hAb ρ
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨εR,q,B,hεR,hq,hq1,hB,hRb⟩ := hRb ρ
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  let u := min εR εS
  have hu : 0 < u := lt_min hεR hεS
  let a := min (εA/2) (min 1 (u/(4*(D+ρ^4))))
  have ha : 0 < a := lt_min (half_pos hεA) (lt_min zero_lt_one (by positivity))
  have haε : a < εA := (min_le_left _ _).trans_lt (half_lt_self hεA)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haB : a*(4*(D+ρ^4)) ≤ u :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ,ρ,a,hκ,min_le_left _ _,hρ,le_max_right _ _,ha,?_⟩
  intro t ht k hl η hη
  have htA : D*a^2+ρ^4*|t| ≤ u/4 := by
    have ha2 : a^2 ≤ a := by simpa only [← pow_two] using mul_le_of_le_one_right ha.le ha1
    nlinarith only [haB,mul_le_mul_of_nonneg_left ha2 hD.le,
      mul_le_mul_of_nonneg_left ht (pow_nonneg (zero_le_one.trans hρ) 4)]
  induction k generalizing η with
  | zero =>
    exact Eventually.of_forall fun L g => by
      simp [taylorActualNormalizedPrefix,taylorActualRawPrefix,taylorCorrectionFreePrefix,
        taylorJetDiameterPhysicalActivity,rootedJetActivity]
  | succ k ih =>
    let v := min (u/4) (η/(1+q+2*B*u))
    have hv : 0 < v := lt_min (by positivity) (by positivity)
    have hvu : v ≤ u/4 := min_le_left _ _
    have hvη : q*v+B*u*(2*v) ≤ η := by
      have h := (le_div_iff₀ (by positivity : 0 < 1+q+2*B*u)).mp
        (min_le_right (u/4) (η/(1+q+2*B*u)))
      nlinarith only [h,hv.le]
    have hk (j : ℕ) (hj : j ≤ k) := hl j (hj.trans (Nat.le_succ k))
    filter_upwards [ih hk v hv, hAb a ⟨ha,haε⟩ t ht k hk v hv,
      eventually_limitGridSize_admissible hc k] with L hI hA hgrid
    obtain ⟨hL,hsize,hN,hm,_,_⟩ := hgrid
    let N := limitGridSize c0 L
    let I := P.taylorActualNormalizedPrefix c0 t L N k
    let A := P.taylorCorrectionFreePrefix c0 t L N k
    let z := P.pureLocalScalarRatio c0 t
    let ζ := 1+z (k+1)
    let W := siteRescaleEven (1+z k)⁻¹
      (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N k))
    let f := (t : ℂ)*((L : ℂ)/N)^2
    let Y := (I+W)+f • taylorJetQuartic N
    let Y' := (A+0)+f • taylorJetQuartic N
    let b := monomialBasis (taylorJetDim N)
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
    let cell := (L/N)^2
    have hz : ‖z k‖ ≤ 1/2 := ((hk k le_rfl).2).trans (by norm_num)
    have hζ : ‖ζ-1‖ ≤ 1/96 := by simpa only [ζ,add_sub_cancel_left] using (hl (k+1) le_rfl).2
    have hy : Y = P.taylorActualPrefixInput c0 t L N k := P.taylorPrefixInputWith_actual c0 t L N k
    have hIS S (hS : b.repr I S ≠ 0) := actualPlanarPrefix_irrelevant P c0 t L N k I (Or.inl rfl) S hS
    have hAS S (hS : b.repr A S ≠ 0) := P.correctionFreePrefix_support c0 t L N k S hS
    have hD S (hS : b.repr (I-A) S ≠ 0) :
        Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
          ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
      by_cases h : b.repr I S = 0
      · exact hAS S (by intro h'; exact hS (by simp only [map_sub,Finsupp.sub_apply,h,h',sub_zero]))
      · exact hIS S h
    have hYS S (hS : b.repr Y S ≠ 0) : S.Nonempty ∧ Even S.card :=
      prefixInput_nonempty_even P c0 t L N k I (fun U hU => by
        obtain ⟨he,h2,_⟩ := hIS U hU
        exact ⟨Finset.card_pos.mp (by omega),he⟩) S hS
    have hYS' S (hS : b.repr Y' S ≠ 0) : S.Nonempty ∧ Even S.card := by
      refine correctionFreeInput_nonempty_even c0 t L N A (fun U hU => ?_) S ?_
      · obtain ⟨he,h2,_⟩ := hAS U hU
        exact ⟨Finset.card_pos.mp (by omega),he⟩
      · simpa only [Y',add_zero] using hS
    have hyD : Y-Y' = (I-A)+W := by dsimp only [Y,Y']; abel
    have hyB g : taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal ((u/2)*cell) := by
      rw [hy]
      exact (hA g).2.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (by linarith only [htA,hvu]) (sq_nonneg _)))
    have hDB g : taylorJetDiameterPhysicalActivity L N k κ ρ (Y-Y') g ≤
        ENNReal.ofReal ((2*v)*cell) := by
      rw [hyD]
      refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
        ((add_le_add (hI g) (hA g).1).trans_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have hyB' g : taylorJetDiameterPhysicalActivity L N k κ ρ Y' g ≤ ENNReal.ofReal (u*cell) := by
      rw [show Y' = Y + -(Y-Y') by abel]
      apply (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      have hneg : taylorJetDiameterPhysicalActivity L N k κ ρ (-(Y-Y')) g =
          taylorJetDiameterPhysicalActivity L N k κ ρ (Y-Y') g := by
        simp only [taylorJetDiameterPhysicalActivity,rootedJetActivity,map_neg,Finsupp.neg_apply,norm_neg]
      rw [hneg]
      refine (add_le_add (hyB g) (hDB g)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_right hvu (sq_nonneg (L/N))])
    have hyBu g : taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (u*cell) :=
      (hyB g).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)))
    have hsum (X : Algebra (taylorJetDim N))
        (hs : ∀ S, b.repr X S ≠ 0 → S.Nonempty ∧ Even S.card)
        (ha : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ X g ≤ ENNReal.ofReal (u*cell)) :
        ∀ S, Summable fun j => ‖b.coord S (siteLogCoefficient C X j)‖ :=
      hSb ρ hρS' κ hκ.le _ hz k hL hN hm X
        (by by_contra h; exact Finset.not_nonempty_empty (hs ∅ h).1)
        (fun S h => (hs S h).2) (fun g => (ha g).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))))
    have hW : R (siteLogCoefficient C W 1) = 0 :=
      P.taylorTrimLinearOrdered_one_rescaled_localPolynomial_eq_zero taylorTrimLegLexRank c0 hc hL hN k
        (z k) (1+z k)⁻¹ (P.taylorActualLocalCorrection c0 t L N k)
    have hW' : R (siteLogCoefficient C 0 1) = 0 := by
      simp [siteLogCoefficient,gaussianCovarianceJointCumulant,gaussianJointCumulant_singleton]
    dsimp only
    intro g
    change taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
      (siteRescaleEven ζ⁻¹ (P.taylorActualRawPrefix c0 t L N (k+1)) -
        P.taylorOrderedSignedRestart c0 L N k (z k) ζ (A+f • taylorJetQuartic N)) g ≤ _
    rw [P.taylorActualRawPrefix_normalized_succ, ← hy, ← show Y' = A+f • taylorJetQuartic N by simp [Y']]
    have h := hRb k hsize hN hm hz hζ f f I A W 0 hD (fun S hS => (hYS S hS).2)
      (fun S hS => (hYS' S hS).2) hW hW' (hsum Y hYS hyBu) (hsum Y' hYS' hyB')
      hu (min_le_left _ _) hv.le (by positivity : 0 < 2*v) hyBu hyB' hI hDB g
    refine (show _ ≤ ENNReal.ofReal ((q*v+B*u*(2*v))*cell) by
      simpa only [taylorOrderedSignedRestart,map_sub] using h).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hvη (sq_nonneg _))

end TiltedIsing.Impl.Reference.GMT20Parameters
