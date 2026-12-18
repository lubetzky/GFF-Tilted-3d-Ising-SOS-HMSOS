-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActualLimit
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPlanarPrefix
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPrefixBudget
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedPrefix
import all TiltedIsing.Impl.Reference.GMT17PureLocalBeta
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerResidual
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import TiltedIsing.Impl.Reference.GMT17PureLocalGradBound
import Mathlib.Tactic

/-! # Fixed-scale local correction and the initial anchored limit

These are internal steps. The estimates use the centered
finite-volume readouts of GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- At a fixed incoming scale the normalized local correction has
arbitrarily small activity density. The actual normalized remainder has a
quadratic activity budget, on the same interval for every scale. The
coupling interval is chosen before the tolerance for the correction. -/
theorem taylorActualInputActivity_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin, ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
        ∀ a ∈ Set.Ioo 0 ε, ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
          (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
            ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
          ∀ η : ℝ, 0 < η → ∀ᶠ L : ℝ in atTop,
            let N := limitGridSize c0 L
            let z := P.pureLocalScalarRatio c0 t k
            let I := P.taylorActualNormalizedPrefix c0 t L N k
            let W := siteRescaleEven (1+z)⁻¹
              (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N k))
            ∀ g,
              taylorJetDiameterPhysicalActivity L N k κ ρ W g ≤
                ENNReal.ofReal (η*(L/N)^2) ∧
              taylorJetDiameterPhysicalActivity L N k κ ρ I g ≤
                ENNReal.ofReal ((D*a^2)*(L/N)^2) ∧
              taylorJetDiameterPhysicalActivity L N k κ ρ (P.taylorActualPrefixInput c0 t L N k) g ≤
                ENNReal.ofReal ((D*a^2 + η + ρ^4*|t|)*(L/N)^2) := by
  obtain ⟨κmax,hκmax,hpref⟩ := P.taylorActualRawPrefix_represents_of_earlierLocalLimits c0 hc
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  obtain ⟨ρmin,hρmin,hpref⟩ := hpref κ hκ
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  obtain ⟨ε,D,hε,hD,hpref⟩ := hpref ρ hρ
  have hρ1 : 1 ≤ ρ := hρmin.trans hρ
  refine ⟨ε,D,hε,hD,?_⟩
  intro a ha t ht k hlim η hη
  have hrep := hpref a ha t ht k (fun j hj => hlim j hj.le)
  have hcorr := anchoredCorrection_small_of_taylorActivity c0 hc k _ (hlim k le_rfl).1
    hκ.1.le hρ1 (δ := D*a^2) (by positivity) (ε := η/4) (by positivity)
  filter_upwards [hrep,hcorr] with L hrep hcorr
  dsimp only
  let N := limitGridSize c0 L
  let raw := P.taylorActualRawPrefix c0 t L N k
  let r := localValuesDifference (finiteLocalValues c0 L (P.pureLocalPotential c0 t k L))
    (finiteLocalValues c0 L (taylorJetReadout c0 L N raw))
  let z := P.pureLocalScalarRatio c0 t k
  obtain ⟨_,hsplit,hI,_,_,hnorm⟩ := hrep.2 k le_rfl
  have hζ : ‖(1+z)-1‖ ≤ 1/96 := by simpa only [add_sub_cancel_left] using (hlim k le_rfl).2
  have hz : ‖z‖ ≤ 1/2 := (hlim k le_rfl).2.trans (by norm_num)
  let d := P.taylorActualLocalCorrection c0 t L N k
  have hraw := orderedTaylorPrefixAtVolume_activity
    (κ := κ) (ρ := ρ) (δ := D*a^2) (k := k) raw hnorm
  have hW g : taylorJetDiameterPhysicalActivity L N k κ ρ
      (siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N d)) g ≤
      ENNReal.ofReal (η*(L/N)^2) := by
    refine (localCorrection_rescale_le_four κ ρ _ (norm_one_add_inv_le_two hz) d g).trans ?_
    refine (mul_le_mul' le_rfl
      (hcorr (limitGridSize_pos c0 L) raw r hsplit hraw (fun S h => (hI S h).2.2) g)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  intro g
  refine ⟨hW g, hnorm (1+z) hζ g, ?_⟩
  rw [← P.taylorPrefixInputWith_actual c0 t L N k]
  unfold taylorPrefixInputWith
  have hQ := taylorJetDiameterPhysicalActivity_quartic_le L N k t hκ.1.le (zero_le_one.trans hρ1) g
  refine (taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
    ((add_le_add ((taylorJetDiameterPhysicalActivity_add_le _ _ _ _ _ _ _ _).trans
      (add_le_add (hnorm (1+z) hζ g) (hW g))) hQ).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- When the next finite-volume jets are known to converge, the actual
anchored shell readout converges to exactly those jets. This applies
at scale zero using the separately constructed first-shell limits. -/
theorem taylorActualAnchoredLimits_of_nextLocalValues
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      LocalValuesConverge c0 (P.pureLocalPotential c0 t (k+1)) →
      let F L := P.taylorActualAnchoredShellReadout c0 t L (limitGridSize c0 L) k
      let r := limitLocalValues c0 (P.pureLocalPotential c0 t (k+1))
      (∀ w, Tendsto (fun L => (F L).nu w) atTop (𝓝 (r.nu w))) ∧
      (∀ w, Tendsto (fun L => (F L).grad w) atTop (𝓝 (r.grad w))) ∧
      Tendsto (fun L => (F L).quartic) atTop (𝓝 r.quartic) := by
  obtain ⟨_,_,aS,_,_,haS,hS⟩ := P.taylorActualPrefix_shell_le_of_earlierLocalLimits c0 hc
  obtain ⟨κmax,hκmax,hrep⟩ := P.taylorActualRawPrefix_represents_of_earlierLocalLimits c0 hc
  let κ := κmax/2
  have hκ : κ ∈ Set.Ioc 0 κmax := ⟨half_pos hκmax,by dsimp [κ]; linarith⟩
  obtain ⟨ρ,hρ,hrep⟩ := hrep κ hκ
  obtain ⟨ε,D,hε,hD,hrep⟩ := hrep ρ le_rfl
  let a := min aS (ε/2)
  have ha : 0 < a := lt_min haS (half_pos hε)
  have haε : a < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨a,ha,?_⟩
  intro t ht k hlim hnext F r
  let V := P.pureLocalPotential c0 t (k+1)
  let Fv L := finiteLocalValues c0 L (V L)
  let E L := localValuesDifference (Fv L) (F L)
  let B (L : ℝ) := 24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) *
    (D*a^2) * (2 * Real.pi * (2 : ℝ)^(k+1) / L)
  have hsmall : Tendsto B atTop (𝓝 0) := by
    simpa only [B, div_eq_mul_inv, mul_zero] using
      ((tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).const_mul
        (2 * Real.pi * (2 : ℝ)^(k+1))).const_mul
        (24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * (D*a^2))
  have hE : ∀ᶠ L : ℝ in atTop,
      (∀ w, ‖(E L).nu w‖ ≤ B L) ∧ (∀ w, ‖(E L).grad w‖ ≤ B L) ∧ ‖(E L).quartic‖ ≤ B L := by
    filter_upwards [hS t (ht.trans (min_le_left _ _)) k hlim,
      hrep a ⟨ha,haε⟩ t ht (k+1) (fun j hj => hlim j (Nat.le_of_lt_succ hj)),
      eventually_ge_atTop ((2*Real.pi/c0)*(2 : ℝ)^(k+1)),
      eventually_ge_atTop (2*Real.pi*(2 : ℝ)^(k+1))] with L hS hrep hsize hsize'
    let N := limitGridSize c0 L
    let I := P.taylorActualRawPrefix c0 t L N (k+1)
    have hL : 0 < L := (by positivity : 0 < 2*Real.pi*(2 : ℝ)^(k+1)).trans_le hsize'
    obtain ⟨_,_,hI,_,_,hbound⟩ := hrep.2 (k+1) le_rfl
    have he : E L = finiteLocalValues c0 L (taylorJetReadout c0 L N I) :=
      finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hL (k+1) hsize _ _ _ hS.1
    rw [he]
    exact finiteLocalValues_taylorIrrelevant_le_of_activity c0 hL (limitGridSize_pos c0 L)
      (k+1) hsize' hκ.1.le hρ (δ := D*a^2) (by positivity) I
      (orderedTaylorPrefixAtVolume_activity I hbound) (fun S h => (hI S h).2.2)
  have hlimUnder {f : ℝ → ℂ} (hf : ∃ x, Tendsto f atTop (𝓝 x)) :
      Tendsto f atTop (𝓝 (limUnder atTop f)) := by
    obtain ⟨x,hx⟩ := hf
    rwa [hx.limUnder_eq]
  have herror {X : Type} [SeminormedAddGroup X] (x : ℝ → X)
      (hx : ∀ᶠ L in atTop, ‖x L‖ ≤ B L) : Tendsto x atTop (𝓝 0) :=
    squeeze_zero_norm' hx hsmall
  refine ⟨fun w => ?_,fun w => ?_,?_⟩
  · have hv : Tendsto (fun L => (Fv L).nu w) atTop (𝓝 (r.nu w)) := hlimUnder (hnext.1 w)
    have he := herror (fun L => (E L).nu w) (hE.mono (fun L h => h.1 w))
    simpa only [E,localValuesDifference,Pi.sub_apply,sub_sub_cancel,sub_zero] using hv.sub he
  · have hv : Tendsto (fun L => (Fv L).grad w) atTop (𝓝 (r.grad w)) :=
      (hlimUnder (hnext.2.1 w)).prodMk_nhds (hlimUnder (hnext.2.2.1 w))
    have he := herror (fun L => (E L).grad w) (hE.mono (fun L h => h.2.1 w))
    simpa only [E,localValuesDifference,Pi.sub_apply,sub_sub_cancel,sub_zero] using hv.sub he
  · have hv : Tendsto (fun L => (Fv L).quartic) atTop (𝓝 r.quartic) := hlimUnder hnext.2.2.2
    have he := herror (fun L => (E L).quartic) (hE.mono (fun L h => h.2.2))
    simpa only [E,localValuesDifference,sub_sub_cancel,sub_zero] using hv.sub he

/-- The initial anchored readout has the already established first-shell
jets as its thermodynamic limit. This supplies the base case for the
anchored limit induction. -/
theorem taylorActualAnchoredLimits_zero (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| < a →
      let F L := P.taylorActualAnchoredShellReadout c0 t L (limitGridSize c0 L) 0
      let r := limitLocalValues c0 (P.pureLocalPotential c0 t 1)
      (∀ w, Tendsto (fun L => (F L).nu w) atTop (𝓝 (r.nu w))) ∧
      (∀ w, Tendsto (fun L => (F L).grad w) atTop (𝓝 (r.grad w))) ∧
      Tendsto (fun L => (F L).quartic) atTop (𝓝 r.quartic) := by
  obtain ⟨a,ha,h⟩ := P.taylorActualAnchoredLimits_of_nextLocalValues c0 hc
  obtain ⟨b,hb,hb1⟩ := P.localValuesConverge_pureLocalPotential_one c0 hc
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t ht
  apply h t (ht.le.trans (min_le_left _ _)) 0 _ (hb1 t (ht.trans_le (min_le_right _ _)))
  intro j hj
  have hj0 := Nat.eq_zero_of_le_zero hj
  subst j
  obtain ⟨hconv,hzero⟩ := P.pureLocalConstruction_clauses_zero c0 t
  exact ⟨hconv,by rw [hzero,norm_zero]; norm_num⟩

/-- It suffices to construct the anchored continuum readouts for the
scales strictly after the first shell. The existing first-shell limit
supplies the base. The earlier-limit induction then gives the vacuum
clause on the same coupling interval as the small ratios. -/
theorem pureLocalConstruction_of_positiveScale_anchoredLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hanchored : ∀ t : ℝ, |t| < a₀ → ∀ k : ℕ, 0 < k →
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∃ r : LocalValues,
        let F L := P.taylorActualAnchoredShellReadout c0 t L (limitGridSize c0 L) k
        (∀ w, Tendsto (fun L => (F L).nu w) atTop (𝓝 (r.nu w))) ∧
        (∀ w, Tendsto (fun L => (F L).grad w) atTop (𝓝 (r.grad w))) ∧
        Tendsto (fun L => (F L).quartic) atTop (𝓝 r.quartic)) :
    P.PureLocalConstruction c0 := by
  obtain ⟨a,ha,h₀⟩ := P.taylorActualAnchoredLimits_zero c0 hc
  apply P.pureLocalConstruction_of_anchoredLimits c0 hc (lt_min ha₀ ha)
  intro t ht k hk
  cases k with
  | zero =>
    exact ⟨limitLocalValues c0 (P.pureLocalPotential c0 t 1),
      h₀ t (ht.trans_le (min_le_right _ _))⟩
  | succ k =>
    exact hanchored t (ht.trans_le (min_le_left _ _)) (k+1) (Nat.succ_pos _) hk

/-- On one coupling interval the inverse-square comparison requires only
the strong budget for the planar prefix, once the preceding local limits
and small ratios are known. The torus input budget holds at all sufficiently
large volumes for the chosen terminal scale. -/
theorem taylorActualPlanarDefect_eventually_le_of_planarActivity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κ b R ρ δ D a : ℝ, 0 < κ ∧ 0 < b ∧ 1 ≤ ρ ∧ ρ ≤ R ∧ 0 < δ ∧ 0 ≤ D ∧ 0 < a ∧
      ∀ t : ℝ, |t| ≤ a → ∀ J : ℕ,
        (∀ j ≤ J, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
          ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        ∀ᶠ L : ℝ in atTop,
          let N := limitGridSize c0 L
          let A := P.taylorNormalizedPlanarPrefix c0 t L N
          let I := P.taylorActualNormalizedPrefix c0 t L N
          (∀ k < J, ∀ g, taylorJetDiameterPhysicalActivity L N k κ R
            (P.taylorPrefixInputWith c0 t L N k (A k)) g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          ∀ j ≤ J, ∀ {M : ℝ}, 0 < M → M*(2 : ℝ)^J ≤ L → ∀ g,
            taylorJetDiameterPhysicalActivity L N j b ρ (I j-A j) g ≤
              ENNReal.ofReal ((D/M^2)*(L/N)^2) := by
  classical
  obtain ⟨κcap,hκcap,hactual⟩ := P.taylorActualInputActivity_of_earlierLocalLimits c0 hc
  let floor (κ : ℝ) := if h : κ ∈ Set.Ioc 0 κcap then (hactual κ h).choose else 1
  obtain ⟨κ,b,R,δ,D,hκ,hκcap',hb,hR,hfloor,hδ,hD,ρ,hρ,hρR,hcmp⟩ :=
    P.taylorActualPlanarDefect_finiteSize_le_of_activity c0 hc hκcap floor
  have hκi : κ ∈ Set.Ioc 0 κcap := ⟨hκ,hκcap'⟩
  have hRfloor : (hactual κ hκi).choose ≤ R := by
    simpa only [floor,dite_eq_left hκi] using hfloor
  obtain ⟨ε,D',hε,hD',hbudget⟩ := (hactual κ hκi).choose_spec.2 R hRfloor
  let a := min (ε/2) (min 1 (δ/(2*(D'+R^4))))
  have ha : 0 < a := lt_min (half_pos hε) (lt_min zero_lt_one (by positivity))
  have haε : a < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have haB : a*(2*(D'+R^4)) ≤ δ := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ,b,R,ρ,δ,D,a,hκ,hb,hρ,hρR,hδ,hD,ha,?_⟩
  intro t ht J hlim
  have hsmall : D'*a^2 + δ/2 + R^4*|t| ≤ δ := by
    have ha2 : a^2 ≤ a := by
      simpa only [← pow_two] using mul_le_of_le_one_right ha.le ha1
    nlinarith only [haB,mul_le_mul_of_nonneg_left ha2 hD'.le,
      mul_le_mul_of_nonneg_left ht (pow_nonneg (zero_le_one.trans hR) 4)]
  have hactual' : ∀ᶠ L : ℝ in atTop, ∀ k ∈ Finset.range J,
      ∀ g, taylorJetDiameterPhysicalActivity L (limitGridSize c0 L) k κ R
        (P.taylorActualPrefixInput c0 t L (limitGridSize c0 L) k) g ≤
          ENNReal.ofReal (δ*(L/limitGridSize c0 L)^2) := by
    rw [Filter.eventually_all_finset]
    intro k hk
    exact (hbudget a ⟨ha,haε⟩ t ht k
      (fun j hj => hlim j (hj.trans (Finset.mem_range.mp hk).le)) (δ/2) (half_pos hδ)).mono
      (fun L h g => (h g).2.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _))))
  filter_upwards [hactual',eventually_limitGridSize_admissible hc J] with L hactual' hvolume
  obtain ⟨_,hsize,hN,hm,_,_⟩ := hvolume
  intro N A I hplanar
  apply hcmp t L N J hN hsize hm (fun j hj => (hlim j hj).2)
  intro k hk g
  refine ⟨?_,hplanar k hk g⟩
  simpa only [P.taylorPrefixInputWith_actual] using hactual' k (Finset.mem_range.mpr hk) g

/-- Both input activity budgets hold for the first integration. Its signed
finite-size bound therefore holds at every admissible mesh and volume on
a single coupling interval. -/
theorem taylorActualPlanarDefect_finiteSize_one
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ b ρ D a : ℝ, 0 < b ∧ 1 ≤ ρ ∧ 0 ≤ D ∧ 0 < a ∧ ∀ t : ℝ, |t| < a →
      ∀ (L : ℝ) (N : ℕ), 0 < N → 2 ≤ L → L ≤ N*(Real.pi/c0) →
      ∀ {M : ℝ}, 0 < M → 2*M ≤ L → ∀ g,
        taylorJetDiameterPhysicalActivity L N 1 b ρ
          (P.taylorActualNormalizedPrefix c0 t L N 1 - P.taylorNormalizedPlanarPrefix c0 t L N 1) g ≤
          ENNReal.ofReal ((D/M^2)*(L/N)^2) := by
  obtain ⟨κ,b,R,δ,D,hκ,_,hb,hR,_,hδ,hD,ρ,hρ,_,hcmp⟩ :=
    P.taylorActualPlanarDefect_finiteSize_le_of_activity c0 hc zero_lt_one (fun _ => 1)
  obtain ⟨a₀,ha₀,hanchored⟩ := P.taylorActualAnchoredLimits_zero c0 hc
  obtain ⟨a₁,ha₁,htransfer⟩ := P.taylorActualLocalValuesConverge_succ_of_anchoredLimits c0 hc
  let a := min a₀ (min a₁ (δ/R^4))
  have ha : 0 < a := lt_min ha₀ (lt_min ha₁ (by positivity))
  refine ⟨b,ρ,D,a,hb,hρ,hD,ha,?_⟩
  intro t ht L N hN hL hm M hM hML g
  obtain ⟨hconv0,hz0⟩ := P.pureLocalConstruction_clauses_zero c0 t
  have hprior j (hj : j ≤ 0) :
      LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧ ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96 := by
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨hconv0,by rw [hz0,norm_zero]; norm_num⟩
  obtain ⟨hν,hgrad,hq⟩ := hanchored t (ht.trans_le (min_le_left _ _))
  obtain ⟨_,hz1⟩ := htransfer t (ht.le.trans ((min_le_right _ _).trans (min_le_left _ _))) 0 hprior
    (limitLocalValues c0 (P.pureLocalPotential c0 t 1)) hν hgrad hq
  have hratio j (hj : j ≤ 1) : ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96 := by
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact (hprior j (by omega)).2
    · exact hz1
  refine hcmp t L N 1 hN (by simpa only [pow_one] using hL) hm hratio ?_
    1 le_rfl hM (by simpa only [pow_one,mul_comm] using hML) g
  intro k hk g'
  obtain rfl : k = 0 := by omega
  have hV : P.pureLocalPotential c0 t 0 = fun _ => 0 := rfl
  have hlocal : P.taylorActualLocalCorrection c0 t L N 0 = ⟨0,0,0⟩ := by
    rw [taylorActualLocalCorrection]
    simp [taylorActualRawPrefix,hV,finiteLocalValues_zero',limitLocalValues_zero,localValuesDifference]
  have hin :
      P.taylorPrefixInputWith c0 t L N 0 0 =
        ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N := by
    simp [taylorPrefixInputWith,hlocal,taylorJetLocalPolynomial,taylorJetLocalQuadratic]
  have hI : P.taylorActualNormalizedPrefix c0 t L N 0 = 0 := by
    simp [taylorActualNormalizedPrefix,taylorActualRawPrefix]
  have hA : P.taylorNormalizedPlanarPrefix c0 t L N 0 = 0 := rfl
  simp only [hI,hA,hin]
  have hbound : |t| * R^4 ≤ δ := by
    apply (le_div_iff₀ (by positivity)).mp
    exact ht.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hQ := taylorJetDiameterPhysicalActivity_quartic_le L N 0 t hκ.le (zero_le_one.trans hR) g'
  exact ⟨hQ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))),
    hQ.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbound (sq_nonneg _)))⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
