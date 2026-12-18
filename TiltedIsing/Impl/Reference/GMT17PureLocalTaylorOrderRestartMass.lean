-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorHistoryOrders
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderPhysicalTail
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderPhysicalTail
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEvenLog
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSectorTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorContractionBound
import Mathlib.Tactic

/-! # The linear and nonlinear parts of the actual order-resolved restart -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

private theorem singleIncomingOrder_filter (m : ℕ) :
    (positiveIncomingOrdersOfDegree (m+1)).filter (fun u => u.1 = 0) =
      {⟨0, fun _ => m⟩} := by
  classical
  ext u
  rcases u with ⟨r,v⟩
  simp only [Finset.mem_filter, mem_positiveIncomingOrdersOfDegree, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hr⟩
    change r = 0 at hr
    subst r
    change (∑ i : Fin 1, v i + 1) = m + 1 at h
    rw [Fin.sum_univ_one] at h
    congr 1
    funext i
    rw [Fin.eq_zero i]
    exact Nat.add_right_cancel h
  · intro h
    cases h
    simp [PositiveIncomingOrders.degree]

private theorem siteLogTotalOrder_succ_eq_one_add_tail {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d) (n : ℕ) :
    siteLogTotalOrder C W (n+1) = siteLogCoefficient C (W n) 1 + siteLogTotalOrderTail C W (n+1) := by
  classical
  unfold siteLogTotalOrder siteLogTotalOrderTail
  rw [← Finset.sum_filter_add_sum_filter_not (positiveIncomingOrdersOfDegree (n+1))
    (fun u : PositiveIncomingOrders => u.1 = 0)
    (fun u => siteMixedLogCoefficient C (fun i => W (u.2 i))),
    singleIncomingOrder_filter, Finset.sum_singleton]
  rfl

private theorem siteLogTotalOrder_even_of_even {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d)
    (hW : ∀ n S, (monomialBasis d).coord S (W n) ≠ 0 → Even S.card)
    (n : ℕ) (S : Finset (Fin (2*d)))
    (hS : (monomialBasis d).coord S (siteLogTotalOrder C W n) ≠ 0) : Even S.card := by
  have hscale : ∀ u : PositiveIncomingOrders,
      siteScaleBy (fun _ => (-1 : ℂ)) (siteMixedLogCoefficient C (fun i => W (u.2 i))) =
        siteMixedLogCoefficient C (fun i => W (u.2 i)) := by
    intro u
    have h := siteMixedLogCoefficient_siteScaleBy C (fun _ => (-1 : ℂ)) (fun i => W (u.2 i))
    have hmat : (Matrix.of fun (i j : Fin d) => (-1 : ℂ) * C i j * (-1)) = C := by ext; simp
    simp_rw [(siteScaleBy_neg_one_eq_self_iff _).mpr (hW _), hmat] at h
    exact h.symm
  exact (siteScaleBy_neg_one_eq_self_iff _).mp
    (by simp only [siteLogTotalOrder, map_sum, hscale]) S hS

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Each finite order of the signed recurrence is supported on the
irrelevant even sectors, so its unchanged fields earn the same linear
scale gain as in the summed restart. -/
theorem orderedTaylorHistoryOrder_irrelevant_support (P : GMT20Parameters)
    (c0 L : ℝ) (N : ℕ) (z : ℕ → ℂ) (f : ℂ) (k n : ℕ)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (P.orderedTaylorHistoryOrder c0 L N z f k n) S ≠ 0) :
    Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
      ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  induction k generalizing n S with
  | zero => exact False.elim (hS (by simp [orderedTaylorHistoryOrder]))
  | succ k ih =>
    refine taylorJetGridAverage_irrelevant_of_support _ ?_ S hS
    intro U hU
    let W q := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q) +
      if q = 0 then f • taylorJetQuartic N else 0
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    refine taylorTrimLinearOrdered_irrelevant_of_even c0 L k taylorTrimLegLexRank
      (siteLogTotalOrder C W (n+1)) ?_ U ?_
    swap
    · exact hU
    intro T hT
    refine siteLogTotalOrder_even_of_even C W ?_ (n+1) T
      (by simpa only [Module.Basis.coord_apply] using hT)
    intro q V hv
    by_contra hodd
    apply hv
    have hh : (monomialBasis (taylorJetDim N)).repr
        (P.orderedTaylorHistoryOrder c0 L N z f k q) V = 0 :=
      not_not.mp (fun h => hodd (ih q V h).1)
    have hq : (monomialBasis (taylorJetDim N)).repr (taylorJetQuartic N) V = 0 := by
      by_contra hn
      apply hodd
      rw [taylorJetQuartic_card_of_repr_ne_zero N V hn]
      decide
    have hres : (monomialBasis (taylorJetDim N)).coord V
        (siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q)) = 0 := by
      rw [Module.Basis.coord_apply, repr_siteRescaleEven, hh, mul_zero]
    have hquart : (monomialBasis (taylorJetDim N)).coord V (f • taylorJetQuartic N) = 0 := by
      rw [map_smul, Module.Basis.coord_apply, hq, smul_zero]
    change (monomialBasis (taylorJetDim N)).coord V
      (siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k q) +
        if q = 0 then f • taylorJetQuartic N else 0) = 0
    simp only [map_add, hres, zero_add]
    split_ifs
    · exact hquart
    · exact map_zero _

/-- The actual next normalized order splits into the unchanged irrelevant
coefficient, the contracted part of its one-vertex contribution, and
the higher-arity shell term. The new local quartic has zero trimmed
one-vertex contribution. -/
theorem orderedTaylorHistoryOrder_normalized_succ_split (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (z : ℕ → ℂ) (f : ℂ) (k n : ℕ) :
    let V m := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k m)
    let W m := V m + if m = 0 then f • taylorJetQuartic N else 0
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
    siteRescaleEven (1+z (k+1))⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f (k+1) n) =
      siteRescaleEven (1+z (k+1))⁻¹ (taylorJetGridAverage N
        (V n + R (siteLogCoefficient C (V n) 1 - V n + siteLogTotalOrderTail C W (n+1)))) := by
  intro V W C R
  have hV : R (V n) = V n := by
    apply taylorTrimLinearOrdered_eq_self_of_irrelevant
    intro S hS
    refine P.orderedTaylorHistoryOrder_irrelevant_support c0 L N z f k n S ?_
    intro h
    exact hS (by simp [V, repr_siteRescaleEven, h])
  have hQ : R (siteLogCoefficient C (if n = 0 then f • taylorJetQuartic N else 0) 1) = 0 := by
    by_cases hn : n = 0
    · rw [ite_eq_left hn, siteLogCoefficient_one_linear]
      rw [P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN, map_smul]
      simp only [R, taylorTrimLinearOrdered_taylorJetQuartic_eq_zero, smul_zero]
    · rw [ite_eq_right hn]
      simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton]
  change siteRescaleEven _ (taylorJetGridAverage N (R (siteLogTotalOrder C W (n+1)))) = _
  apply congrArg (fun X => siteRescaleEven (1+z (k+1))⁻¹ (taylorJetGridAverage N X))
  rw [siteLogTotalOrder_succ_eq_one_add_tail]
  change R (siteLogCoefficient C (V n + (if n = 0 then f • taylorJetQuartic N else 0)) 1 +
    siteLogTotalOrderTail C W (n+1)) = _
  have hadd (A B : Algebra (taylorJetDim N)) :
      siteLogCoefficient C (A + B) 1 = siteLogCoefficient C A 1 + siteLogCoefficient C B 1 := by
    simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
      externalCovarianceFunctional_doubled]
  simp only [hadd, map_add, map_sub, hQ, add_zero, hV]
  abel

/-- The unchanged part contracts at the original strict rate after summing
absolute activity over all endpoint orders of the actual signed prefix. -/
theorem orderedTaylorHistoryOrder_carry_mass_le (P : GMT20Parameters)
    (c0 : ℝ) {L : ℝ} (hL : 0 < L) (N k : ℕ) (z : ℕ → ℂ) (f : ℂ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hζ : ‖z (k+1)‖ ≤ 1/96)
    (g : Fin (2*taylorJetDim N)) :
    let V n := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k n)
    (∑' n, taylorJetDiameterPhysicalActivity L N (k+1) κ ρ
        (siteRescaleEven (1+z (k+1))⁻¹ (V n)) g) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) *
        ∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (V n) g := by
  intro V
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  have hV (S : Finset (Fin (2*taylorJetDim N)))
      (hS : (monomialBasis (taylorJetDim N)).repr (V n) S ≠ 0) :
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
    refine P.orderedTaylorHistoryOrder_irrelevant_support c0 L N z f k n S ?_
    intro h
    exact hS (by simp only [V, repr_siteRescaleEven, h, mul_zero])
  exact taylorJetDiameterPhysicalActivity_carry_le_of_support hL N k hκ (1+z (k+1))
    (by simpa only [add_sub_cancel_left] using hζ) (V n) hV g

/-- The small contracted linear contribution also survives absolute
summation with its original inverse-square dilation factor. -/
theorem orderedTaylorHistoryOrder_contraction_mass_le (P : GMT20Parameters)
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (N k : ℕ)
    (z : ℕ → ℂ) (f : ℂ) (hz : ‖z k‖ ≤ 1/2)
    {κ σ ρ : ℝ} (hκ : 0 ≤ κ) (hσ : 1 ≤ σ) (hρ : 1 ≤ 7 * ρ / 8)
    (hR : 7 * ρ / 8 + max 1 (σ *
      (Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4)) ≤ ρ)
    (g : Fin (2*taylorJetDim N)) :
    let V n := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k n)
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    (∑' n, taylorJetDiameterPhysicalActivity L N k κ (7 * ρ / 8)
        (siteLogCoefficient C (V n) 1 - V n) g) ≤
      ENNReal.ofReal (σ^2)⁻¹ * ∑' n, taylorJetDiameterPhysicalActivity L N k κ ρ (V n) g := by
  intro V C
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  refine P.taylorJetDiameterPhysicalActivity_contraction_le c0 hc hL N k hz
    hκ hσ hρ hR (V n) ?_ g
  intro S hS
  refine (P.orderedTaylorHistoryOrder_irrelevant_support c0 L N z f k n S ?_).1
  intro h
  exact hS (by simp only [V, repr_siteRescaleEven, h, mul_zero])

end TiltedIsing.Impl.Reference.GMT20Parameters
