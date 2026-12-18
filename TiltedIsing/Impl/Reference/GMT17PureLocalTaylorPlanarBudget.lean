-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredConvergence
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarStep
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarPrefix
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestartStepBound
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedOnsite
import Mathlib.Tactic

/-! # Fixed-weight induction on the signed planar prefix

The planar comparison uses the actual finite-volume local correction.
The correction and the prescribed quartic are bounded together in the
linear estimate, while the exact carry contains only the irrelevant
prefix.
-/

public section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem trim_rescaled_localPolynomial (c0 L : ℝ) (N k : ℕ)
    (a : ℂ) (r : LocalValues) :
    taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
      (siteRescaleEven a (taylorJetLocalPolynomial L N r)) = 0 := by
  simp only [taylorJetLocalPolynomial, map_smul, map_add]
  rw [siteRescaleEven_eq_smul_of_card (s := 2) a _ (localQuadratic_repr_card N r),
    siteRescaleEven_eq_smul_of_card (s := 4) a _ (taylorJetQuartic_card_of_repr_ne_zero N)]
  simp only [map_smul, taylorTrimLinearOrdered_localQuadratic_eq_zero,
    taylorTrimLinearOrdered_taylorJetQuartic_eq_zero, smul_zero, add_zero]

/-- A bound on the complete local input and an invariant numerical
budget suffice for the strong planar prefix bound at every scale
below the specified volume threshold. -/
theorem taylorNormalizedPlanarPrefix_activity_of_localBudget
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin, ∃ ε q K : ℝ,
        0 < ε ∧ 0 < q ∧ q < 1 ∧ 0 < K ∧
        ∀ {δ e : ℝ}, 0 ≤ δ → 0 ≤ e → δ+e ≤ ε →
          q*δ + (1-q)*e + K*(δ+e)^2 ≤ δ →
          ∀ (t L : ℝ) (N J : ℕ), 0 < N → (2 : ℝ)^J ≤ L → L ≤ N*(Real.pi/c0) →
            (∀ k ≤ J, ‖P.pureLocalScalarRatio c0 t k‖ ≤ 1/96) →
          let I := P.taylorNormalizedPlanarPrefix c0 t L N
          let Z k := siteRescaleEven (1 + P.pureLocalScalarRatio c0 t k)⁻¹
            (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N k)) +
            ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
          (∀ k < J, ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ (Z k) g ≤
            ENNReal.ofReal (e*(L/N)^2)) →
          (∀ j ≤ J, ∀ g, taylorJetDiameterPhysicalActivity L N j κ ρ (I j) g ≤
            ENNReal.ofReal (δ*(L/N)^2)) ∧
          (∀ k < J, ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ
            (P.taylorPrefixInputWith c0 t L N k (I k)) g ≤
            ENNReal.ofReal ((δ+e)*(L/N)^2)) := by
  let H := Real.pi/c0
  have hH := (div_pos Real.pi_pos hc).le
  obtain ⟨κmax,hκmax,hstep⟩ := P.taylorOrderedPlanarRestart_le_of_activity c0 hc H hH
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  obtain ⟨q,ρmin,hq,hq1,hρmin,hstep⟩ := hstep κ hκ
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  obtain ⟨ε,K,hε,hK,hstep⟩ := hstep ρ hρ
  refine ⟨ε,q,K,hε,hq,hq1,hK,?_⟩
  intro δ e hδ he hsmall hinv t L N J hN hsize hm hz I Z hZ
  let z := P.pureLocalScalarRatio c0 t
  let cell := (L/N)^2
  have hL : 0 < L := (by positivity : 0 < (2 : ℝ)^J).trans_le hsize
  have hinput k : P.taylorPrefixInputWith c0 t L N k (I k) = I k + Z k := by
    simp only [taylorPrefixInputWith, Z, add_assoc]
  have hI k S (hS : (monomialBasis (taylorJetDim N)).repr (I k) S ≠ 0) :
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 :=
    actualPlanarPrefix_irrelevant P c0 t L N k (I k) (Or.inr rfl) S hS
  have hsupport k S (hS : (monomialBasis (taylorJetDim N)).repr (I k + Z k) S ≠ 0) :
      S.Nonempty ∧ Even S.card := by
    rw [← hinput k] at hS
    exact prefixInput_nonempty_even P c0 t L N k (I k) (fun V hV => by
      obtain ⟨he',h2,_⟩ := hI k V hV
      exact ⟨Finset.card_pos.mp (by omega),he'⟩) S hS
  have htrim k : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (Z k) = 0 := by
    simp only [Z,map_add,map_smul,trim_rescaled_localPolynomial,
      taylorTrimLinearOrdered_taylorJetQuartic_eq_zero,smul_zero,add_zero]
  have hmesh k : (L/(2:ℝ)^k)/N ≤ H := by
    have hh : L / N ≤ H := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [H,mul_comm] using hm)
    exact (div_le_div_of_nonneg_right (div_le_self hL.le (one_le_pow₀ (by norm_num)))
      (Nat.cast_nonneg _)).trans hh
  have hbudget : ∀ j ≤ J, ∀ g, taylorJetDiameterPhysicalActivity L N j κ ρ (I j) g ≤
      ENNReal.ofReal (δ*cell) := by
    intro j hj
    induction j with
    | zero =>
      intro g
      simp [I,taylorNormalizedPlanarPrefix,taylorJetDiameterPhysicalActivity,rootedJetActivity]
    | succ k ih =>
      have hk : k < J := Nat.lt_of_succ_le hj
      have hs : (2:ℝ)^k ≤ L := (pow_le_pow_right₀ (by norm_num) hk.le).trans hsize
      have hz₀ : ‖z k‖ ≤ 1/2 := (hz k hk.le).trans (by norm_num)
      have hz₁ : ‖1+z (k+1)-1‖ ≤ 1/96 := by simpa only [add_sub_cancel_left] using hz (k+1) hj
      intro g
      change taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
        (P.taylorOrderedPlanarRestart c0 L N k (z k) (1+z (k+1))
          (P.taylorPrefixInputWith c0 t L N k (I k))) g ≤ _
      rw [hinput k]
      exact (hstep hL hN k hz₀ hz₁ hs (hmesh k) (I k) (Z k) (hI k) (htrim k) (hsupport k)
        hδ he hsmall (ih hk.le) (hZ k hk) g).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv (sq_nonneg _)))
  refine ⟨hbudget,?_⟩
  intro k hk g
  rw [hinput k]
  refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
    ((add_le_add (hbudget k hk.le g) (hZ k hk g)).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- On a single coupling interval, the signed planar and actual prefixes
satisfy the inverse-square comparison at every fixed terminal scale for
all sufficiently large volumes. The two input activity budgets follow
from the previous local limits and small normalization ratios. -/
theorem taylorActualPlanarDefect_eventually_le_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ b ρ D a : ℝ, 0 < b ∧ 1 ≤ ρ ∧ 0 ≤ D ∧ 0 < a ∧
      ∀ t : ℝ, |t| ≤ a → ∀ J : ℕ,
        (∀ j ≤ J, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
          ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        ∀ᶠ L : ℝ in atTop,
          let N := limitGridSize c0 L
          let I := P.taylorActualNormalizedPrefix c0 t L N
          let A := P.taylorNormalizedPlanarPrefix c0 t L N
          ∀ j ≤ J, ∀ {M : ℝ}, 0 < M → M*(2 : ℝ)^J ≤ L → ∀ g,
            taylorJetDiameterPhysicalActivity L N j b ρ (I j-A j) g ≤
              ENNReal.ofReal ((D/M^2)*(L/N)^2) := by
  classical
  obtain ⟨κA,hκA,hactual⟩ := P.taylorActualInputActivity_of_earlierLocalLimits c0 hc
  obtain ⟨κP,hκP,hplanar⟩ := P.taylorNormalizedPlanarPrefix_activity_of_localBudget c0 hc
  let cap := min κA κP
  let floor (κ : ℝ) := if h : κ ∈ Set.Ioc 0 cap then
    max (hactual κ ⟨h.1,h.2.trans (min_le_left _ _)⟩).choose
      (hplanar κ ⟨h.1,h.2.trans (min_le_right _ _)⟩).choose else 1
  obtain ⟨κ,b,R,δ,D,hκ,hcap,hb,hR,hfloor,hδ,hD,ρ,hρ,hρR,hdef⟩ :=
    P.taylorActualPlanarDefect_finiteSize_le_of_activity c0 hc (lt_min hκA hκP) floor
  have haκ : κ ∈ Set.Ioc 0 κA := ⟨hκ,hcap.trans (min_le_left _ _)⟩
  have hpκ : κ ∈ Set.Ioc 0 κP := ⟨hκ,hcap.trans (min_le_right _ _)⟩
  have hfloor' : max (hactual κ haκ).choose (hplanar κ hpκ).choose ≤ R := by
    simpa only [floor,dite_eq_left (show κ ∈ Set.Ioc 0 cap from ⟨hκ,hcap⟩)] using hfloor
  obtain ⟨εA,C,hεA,hC,hAb⟩ := (hactual κ haκ).choose_spec.2 R ((le_max_left _ _).trans hfloor')
  obtain ⟨ε,q,K,hε,hq,hq1,hK,hPb⟩ := (hplanar κ hpκ).choose_spec.2 R ((le_max_right _ _).trans hfloor')
  let u := min (min δ ε/2) ((1-q)/(8*K))
  have hu : 0 < u := lt_min (half_pos (lt_min hδ hε)) (by positivity)
  have hs : u+u/2 ≤ min δ ε := by linarith [min_le_left (min δ ε/2) ((1-q)/(8*K))]
  have huK : K*u ≤ (1-q)/8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*K)).mp (min_le_right (min δ ε/2) ((1-q)/(8*K)))
    change u*(8*K) ≤ 1-q at h
    nlinarith only [h]
  have hstable : q*u+(1-q)*(u/2)+K*(u+u/2)^2 ≤ u := by
    have hh := mul_le_mul_of_nonneg_right huK hu.le
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hq1.le) hu.le]
  let a := min (εA/2) (min 1 (u/(4*(C+R^4))))
  have ha : 0 < a := lt_min (half_pos hεA) (lt_min zero_lt_one (by positivity))
  have haε : a < εA := (min_le_left _ _).trans_lt (half_lt_self hεA)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haB : a*(4*(C+R^4)) ≤ u :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨b,ρ,D,a,hb,hρ,hD,ha,?_⟩
  intro t ht J hl
  have hsmall : C*a^2 + R^4*|t| ≤ u/4 := by
    have ha2 : a^2 ≤ a := by simpa only [← pow_two] using mul_le_of_le_one_right ha.le ha1
    nlinarith only [haB,mul_le_mul_of_nonneg_left ha2 hC.le,
      mul_le_mul_of_nonneg_left ht (pow_nonneg (zero_le_one.trans hR) 4)]
  have hlocSmall : u/4 + |t| * R^4 ≤ u/2 := by
    nlinarith only [hsmall, mul_nonneg hC.le (sq_nonneg a)]
  have hactSmall : C*a^2 + u/4 + R^4*|t| ≤ δ := by
    linarith only [hsmall,hs.trans (min_le_left δ ε), hu.le]
  have hbgt : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range J,
      let N := limitGridSize c0 L
      ∀ g, taylorJetDiameterPhysicalActivity L N k κ R
        (siteRescaleEven (1+P.pureLocalScalarRatio c0 t k)⁻¹
          (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N k))) g ≤
            ENNReal.ofReal ((u/4)*(L/N)^2) ∧
        taylorJetDiameterPhysicalActivity L N k κ R (P.taylorActualPrefixInput c0 t L N k) g ≤
            ENNReal.ofReal (δ*(L/N)^2) := by
    rw [eventually_all_finset]
    intro k hk
    exact (hAb a ⟨ha,haε⟩ t ht k (fun j hj => hl j (hj.trans (Finset.mem_range.mp hk).le))
      (u/4) (by positivity)).mono fun L h g =>
        ⟨(h g).1,(h g).2.2.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hactSmall (sq_nonneg _)))⟩
  filter_upwards [hbgt,eventually_limitGridSize_admissible hc J] with L hL hvolume
  obtain ⟨_,hsize,hN,hm,_,_⟩ := hvolume
  let N := limitGridSize c0 L
  let Z k := siteRescaleEven (1 + P.pureLocalScalarRatio c0 t k)⁻¹
    (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N k)) +
      ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
  have hZ k (hk : k < J) g : taylorJetDiameterPhysicalActivity L N k κ R (Z k) g ≤
      ENNReal.ofReal ((u/2)*(L/N)^2) := by
    have hQ := taylorJetDiameterPhysicalActivity_quartic_le L N k t hκ.le (zero_le_one.trans hR) g
    refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      ((add_le_add (hL k (Finset.mem_range.mpr hk) g).1 hQ).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hlocSmall (sq_nonneg _)
  have hz k (hk : k ≤ J) := (hl k hk).2
  have hplanar := (hPb hu.le (half_pos hu).le (hs.trans (min_le_right _ _)) hstable
    t L N J hN hsize hm hz hZ).2
  exact hdef t L N J hN hsize hm hz fun k hk g =>
    ⟨by simpa only [P.taylorPrefixInputWith_actual] using (hL k (Finset.mem_range.mpr hk) g).2,
      (hplanar k hk g).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hs.trans (min_le_left _ _)) (sq_nonneg _)))⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
