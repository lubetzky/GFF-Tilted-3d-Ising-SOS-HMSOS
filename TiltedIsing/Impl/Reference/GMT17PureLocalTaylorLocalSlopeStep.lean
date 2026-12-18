-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityStep
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivitySeries
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSlopeSectors
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedTrim
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import Mathlib.Tactic

/-! # Quadratic slope budget for a prescribed local quartic

The on-site order-one quartic cannot produce the scalar slope.
The remaining linear input and its contraction have their own
activity bound, while the connected tail costs two activities.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem averagedOrderedSlope_basis_eq_zero {c0 L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (w : ℤˣ)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (S : Finset (Fin (2*taylorJetDim N))) (hS : S.card ≠ 2) :
    averagedSlope c0 L N w (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
      (monomialBasis (taylorJetDim N) S)) = 0 := by
  let word := taylorTrimOrderedBasisWord (N := N) taylorTrimLegLexRank S
  have hlen : word.length ≠ 2 := by simpa [word, taylorTrimOrderedBasisWord] using hS
  have hw : averagedSlope c0 L N w (taylorTrimWord c0 L k word).1 = 0 := by
    match word, hlen with
    | [], _ => exact averagedSlope_one c0 L N w
    | [a,b], hn => exact (hn rfl).elim
    | [a,b,d,e], _ => exact averagedSlope_trimQuartic c0 hL hN hgrid k w a b d e
    | [_], _ | [_,_,_], _ | _::_::_::_::_::_, _ => exact map_zero _
  simp only [taylorTrimLinearOrdered, Module.Basis.constr_basis, ite_true, map_smul]
  change _ • averagedSlope c0 L N w (taylorTrimWord c0 L k word).1 = 0
  rw [hw, smul_zero]

/-- The order-one on-site quartic contributes zero to the ordered
local scalar slope, independently of the shell and normalization. -/
theorem averagedOrderedSlope_siteLogCoefficient_one_quartic
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (k : ℕ) (z : ℂ) (w : ℤˣ)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k z)
    finiteSecondSlope c0 L w (taylorGridAverage c0 L N
      (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
        (siteLogCoefficient C (taylorJetQuartic N) 1)))) = 0 := by
  let p := (averagedSlope c0 L N w).comp
    (taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank true)
  let b := monomialBasis (taylorJetDim N)
  dsimp only
  rw [P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN k z]
  change p (taylorJetQuartic N) = 0
  conv_lhs => rw [← b.sum_repr (taylorJetQuartic N), map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [map_smul]
  by_cases hS : b.repr (taylorJetQuartic N) S = 0
  · rw [hS, zero_smul]
  · have hcard := taylorJetQuartic_card_of_repr_ne_zero N S hS
    have hzero := averagedOrderedSlope_basis_eq_zero hL hN k w hgrid S (by rw [hcard]; decide)
    change _ • averagedSlope c0 L N w (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
      (monomialBasis (taylorJetDim N) S)) = 0
    rw [hzero, smul_zero]

/-- Uniform local slope estimate on a shell. The non-prescribed
activity (d) enters linearly, and the total activity (a) enters
quadratically. A bound (d=O(t^2)), (a=O(|t|)) therefore yields
an (O(t^2)) next-slope bound with constants independent of the scale. -/
theorem norm_orderedTaylorStep_secondSlope_le_of_activity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax ρmin : ℝ, 0 < κmax ∧ 1 ≤ ρmin ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∀ ρ ≥ ρmin, ∃ ε B D : ℝ, 0 < ε ∧ 0 < B ∧ 0 < D ∧
      ∀ (k : ℕ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N),
        L ≤ N * (Real.pi / c0) →
        (∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) →
        (0,0) ∈ irModes c0 L → (-1,0) ∈ irModes c0 L →
        (0,-1) ∈ irModes c0 L → (-1,-1) ∈ irModes c0 L →
        ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ (f : ℂ) (V : Algebra (taylorJetDim N)),
        let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
          (P.shellCovariance c0 L k z)
        let Y := V + f • taylorJetQuartic N
        (∀ S, (monomialBasis (taylorJetDim N)).repr V S ≠ 0 → Even S.card) →
        (∀ S, Summable fun n => (monomialBasis (taylorJetDim N)).coord S (siteLogCoefficient C Y n)) →
        ∀ {d a : ℝ}, 0 ≤ d → 0 ≤ a → a ≤ ε →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal (d*(L/N)^2)) →
        (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ Y g ≤ ENNReal.ofReal (a*(L/N)^2)) →
        ∀ w : ℤˣ, ‖finiteSecondSlope c0 L w (taylorGridAverage c0 L N
          (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true
            (siteLogSum C Y))))‖ ≤ B*d + D*a^2 := by
  obtain ⟨κmax,ρ₀,hκmax,hρ₀,htail⟩ := P.taylorJetDiameterPhysicalActivity_tail_le_of_small c0 hc
  let γ := Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4
  let ρmin := max ρ₀ (8 * max 1 γ)
  refine ⟨κmax,ρmin,hκmax,hρ₀.trans (le_max_left _ _),?_⟩
  intro κ hκ ρ hρ
  obtain ⟨ε,K,hε,hK,htail⟩ := htail κ hκ ρ ((le_max_left _ _).trans hρ)
  obtain ⟨A,hA,hbound⟩ := norm_averagedOrderedLocal_secondSlope_le_of_spatialActivity hκ.1
  refine ⟨ε,2*A,A*K,hε,by positivity,mul_pos hA hK,?_⟩
  intro k L hL N hN hm hgrid h00 h10 h01 h11 z hz f V C Y hV hsum d a hd ha haε hVm hYm w
  let p := (averagedSlope c0 L N w).comp
    (taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank true)
  let W := siteLogCoefficient C V 1 - V
  let T := basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogCoefficient C Y (n+2))
  have hY S (hS : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) : Even S.card := by
    by_contra hn
    have hv : (monomialBasis (taylorJetDim N)).repr V S = 0 := by
      by_contra hne
      exact hn (hV S hne)
    have hq : (monomialBasis (taylorJetDim N)).repr (taylorJetQuartic N) S = 0 := by
      by_contra hne
      rw [taylorJetQuartic_card_of_repr_ne_zero N S hne] at hn
      exact hn (by decide)
    exact hS (by simp [Y,hv,hq])
  have hρlarge : 8 * max 1 γ ≤ ρ := (le_max_right _ _).trans hρ
  have hρ7 : 1 ≤ 7*ρ/8 := by linarith [le_max_left 1 γ]
  have hgap : 7*ρ/8 + max 1 γ ≤ ρ := by linarith
  have hWm g : taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8) W g ≤
      ENNReal.ofReal (d*(L/N)^2) := by
    have hh := taylorJetDiameterPhysicalActivity_contraction_le P c0 hc hL N k hz hκ.1.le
      (σ := 1) le_rfl hρ7 (by simpa only [one_mul] using hgap) V hV g
    simp only [one_pow, inv_one, ENNReal.ofReal_one, one_mul] at hh
    exact hh.trans (hVm g)
  have hTm g : taylorJetDiameterPhysicalActivity L N k κ (7*ρ/8) T g ≤
      ENNReal.ofReal (K*a^2*(L/N)^2) := htail z hz k hL hN hm Y hY a ha haε hYm g
  have hρ1 : 1 ≤ ρ := hρ₀.trans ((le_max_left _ _).trans hρ)
  have hv := hbound c0 hL hN hgrid h00 h10 h01 h11 k w hρ1 hd V hVm
  have hw := hbound c0 hL hN hgrid h00 h10 h01 h11 k w hρ7 hd W hWm
  have ht := hbound c0 hL hN hgrid h00 h10 h01 h11 k w hρ7
    (show 0 ≤ K*a^2 by positivity) T hTm
  have hQ : p (siteLogCoefficient C (taylorJetQuartic N) 1) = 0 :=
    P.averagedOrderedSlope_siteLogCoefficient_one_quartic c0 hc hL hN k z w hgrid
  have hlin : siteLogCoefficient C Y 1 =
      siteLogCoefficient C V 1 + f • siteLogCoefficient C (taylorJetQuartic N) 1 := by
    simp [Y, siteLogCoefficient, gaussianCovarianceJointCumulant,
      gaussianJointCumulant_singleton, externalCovarianceFunctional_doubled]
  change ‖p (siteLogSum C Y)‖ ≤ _
  rw [show siteLogSum C Y = siteLogCoefficient C Y 1 + T from siteLogSum_eq_first_add_tail C Y hsum,
    hlin, show siteLogCoefficient C V 1 = V + W by simp [W], map_add, map_add, map_add,
    map_smul, hQ, smul_zero, add_zero]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hv hw)) ht)).trans_eq
    (by ring)

end TiltedIsing.Impl.Reference.GMT20Parameters
