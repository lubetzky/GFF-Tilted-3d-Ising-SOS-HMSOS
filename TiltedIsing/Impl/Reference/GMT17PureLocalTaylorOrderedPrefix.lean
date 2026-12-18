-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedRestart
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderLimit
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPrefixBudget
import Mathlib.Tactic

/-! # The ordered prefix on one deterministic refining grid

The step producing the representation at scale `k+1` needs the
actual local limits only through scale `k`. The outgoing activity
is reserved for every admissible next field ratio.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The actual interaction represented by an irrelevant ordered
Taylor polynomial and its local coefficients on the refining grid. -/
@[expose] def OrderedTaylorPrefixAtVolume (P : GMT20Parameters) (c0 κ ρ δ t : ℝ) (k : ℕ) (L : ℝ) :
    Prop :=
  scalarPart (P.pureLocalPotential c0 t k L) = 0 ∧
  let N := limitGridSize c0 L
  ∃ (I : Algebra (taylorJetDim N)) (r : LocalValues),
      projectPureLocalModes (lowShellModes c0 L k) (P.pureLocalPotential c0 t k L) =
        projectPureLocalModes (lowShellModes c0 L k)
          (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) ∧
      (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
        Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
          ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) ∧
      (∀ a, taylorJetTranslate a I = I) ∧
      (∀ u, siteScaleBy (taylorJetChiralWeight u) I = I) ∧
      ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 → ∀ g,
        taylorJetDiameterPhysicalActivity L N k κ ρ (siteRescaleEven ζ⁻¹ I) g ≤
          ENNReal.ofReal (δ*(L/N)^2)

private theorem orderedTaylorPrefixAtVolume_zero (P : GMT20Parameters) (c0 κ ρ δ t L : ℝ) :
    P.OrderedTaylorPrefixAtVolume c0 κ ρ δ t 0 L := by
  have hpoly : localValuesPolynomial c0 L ⟨0,0,0⟩ = 0 := by
    simp [localValuesPolynomial, localQuadratic]
  refine ⟨map_zero _,0,⟨0,0,0⟩,?_,?_,?_,?_,?_⟩
  · have hzero : P.pureLocalPotential c0 t 0 L = 0 := rfl
    simp only [hzero, map_zero, hpoly, zero_add]
  · simp
  · simp
  · simp
  · intro ζ hζ g
    rw [map_zero]
    unfold taylorJetDiameterPhysicalActivity rootedJetActivity
    simp

private theorem orderedTaylorPrefixAtVolume_activity
    {c0 κ ρ δ L : ℝ} {k : ℕ}
    (I : Algebra (taylorJetDim (limitGridSize c0 L)))
    (h : ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 → ∀ g,
      taylorJetDiameterPhysicalActivity L (limitGridSize c0 L) k κ ρ (siteRescaleEven ζ⁻¹ I) g ≤
        ENNReal.ofReal (δ*(L / limitGridSize c0 L)^2)) :
    ∀ g, taylorJetDiameterPhysicalActivity L (limitGridSize c0 L) k κ ρ I g ≤
      ENNReal.ofReal (δ*(L / limitGridSize c0 L)^2) := by
  have hone : siteRescaleEven (1 : ℂ) I = I := by
    apply (monomialBasis (taylorJetDim (limitGridSize c0 L))).ext_elem
    intro S
    rw [repr_siteRescaleEven, one_pow, one_mul]
  simpa only [inv_one, hone] using h 1 (by norm_num)

/-- A single coupling radius gives the canonical ordered prefix on the
deterministic mesh, provided the limits and small ratios at strictly
earlier scales have already been constructed. Every previous shell
argument has nonzero scalar part for sufficiently large volume. -/
theorem orderedTaylorPrefix_of_earlierLocalLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ a ∈ Set.Ioo 0 ε, ∀ t : ℝ, |t| ≤ a →
          ∀ k : ℕ,
            (∀ j < k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
              ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
            ∀ᶠ L : ℝ in atTop, P.OrderedTaylorPrefixAtVolume c0 κ ρ (D*a^2) t k L ∧
              ∀ j < k, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0 := by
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
  intro a ha t ht k hlim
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
  induction k with
  | zero =>
    exact Eventually.of_forall fun L => ⟨P.orderedTaylorPrefixAtVolume_zero c0 κ ρ δ t L,
      fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    have hk := hlim k (Nat.lt_succ_self k)
    have hcorr := anchoredCorrection_small_of_taylorActivity c0 hc k _ hk.1 hκ.1.le
      hρ₁ hδ (ε := a^2/4) (div_pos (pow_pos ha.1 2) (by norm_num))
    filter_upwards [ih (fun j hj => hlim j (Nat.lt_succ_of_lt hj)), hcorr,
      eventually_limitGridSize_admissible hc k] with L hin hcorr hgrid
    obtain ⟨hL,hsize,hN,hm,hgrid,-⟩ := hgrid
    let N := limitGridSize c0 L
    obtain ⟨⟨hscalar,I,r,hsplit,hI,htI,hchI,hInorm⟩, hvac⟩ := hin
    let d := localValuesDifference r (limitLocalValues c0 (P.pureLocalPotential c0 t k))
    let z := P.pureLocalScalarRatio c0 t k
    have hz : ‖z‖ ≤ 1/2 := hk.2.trans (by norm_num)
    have hraw := orderedTaylorPrefixAtVolume_activity I hInorm
    have hW g : taylorJetDiameterPhysicalActivity L N k κ ρ
        (siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N d)) g ≤
          ENNReal.ofReal (a^2*(L/N)^2) := by
      refine (localCorrection_rescale_le_four κ ρ _ (norm_one_add_inv_le_two hz) d g).trans ?_
      refine (mul_le_mul' le_rfl (hcorr hN I r hsplit hraw (fun S h => (hI S h).2.2) g)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      ring
    have hnorm := hInorm (1+z) (by simpa only [add_sub_cancel_left] using hk.2)
    obtain ⟨hv,hs',_,r',hsplit',hI',htI',hchI',hbound⟩ :=
      hstep k hsize hN hm hgrid t I r hscalar hsplit hz htI hchI hI δ (a^2)
        hδ (sq_nonneg a) (hinput.trans hsmall) hnorm hW
    refine ⟨⟨hs',_,r',hsplit',hI',htI',hchI',fun ζ hζ g => ?_⟩, fun j hj => ?_⟩
    · exact (hbound ζ hζ g).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hstepNorm (sq_nonneg _)))
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact hvac j h
      · exact hv

/-- An eventual bound on the second slope passes to the actual
normalization ratio as soon as that slope has a thermodynamic limit. -/
theorem norm_pureLocalScalarRatio_le_of_secondSlope_bound
    (P : GMT20Parameters) (c0 t : ℝ) (k : ℕ) {B : ℝ}
    (hlim : ∃ x, Tendsto (fun L =>
      ((finiteLocalValues c0 L (P.pureLocalPotential c0 t k L)).grad 1).2) atTop (𝓝 x))
    (hbound : ∀ᶠ L : ℝ in atTop,
      ‖((finiteLocalValues c0 L (P.pureLocalPotential c0 t k L)).grad 1).2‖ ≤ B) :
    ‖P.pureLocalScalarRatio c0 t k‖ ≤ B / P.sqrtDisc := by
  obtain ⟨x,hx⟩ := hlim
  have hb := le_of_tendsto hx.norm hbound
  have hlim' : ((limitLocalValues c0 (P.pureLocalPotential c0 t k)).grad 1).2 = x :=
    hx.limUnder_eq
  change ‖-((limitLocalValues c0 (P.pureLocalPotential c0 t k)).grad 1).2 /
    (P.sqrtDisc : ℂ)‖ ≤ _
  rw [hlim', norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg P.sqrtDisc_pos.le]
  exact div_le_div_of_nonneg_right hb P.sqrtDisc_pos.le

end TiltedIsing.Impl.Reference.GMT20Parameters
