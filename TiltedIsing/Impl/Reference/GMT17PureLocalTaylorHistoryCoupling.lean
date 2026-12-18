-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorHistoryOrders
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEndpointResponse

/-! # Coupling weights and total endpoint order on a fixed ratio history -/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

/-- Reweighting every incoming coefficient by its order reweights the
complete shell coefficient by exactly the total order. -/
theorem siteLogTotalOrder_smul_degree {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d) (a : ℂ) (m : ℕ) :
    siteLogTotalOrder C (fun n => a^(n+1) • W n) m =
      a^m • siteLogTotalOrder C W m := by
  unfold siteLogTotalOrder
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hm := (mem_positiveIncomingOrdersOfDegree m u).mp hu
  have he : (∏ i, a^(u.2 i+1)) = a^m := by
    rw [Finset.prod_pow_eq_pow_sum, ← hm]
    rfl
  simp only [← siteMixedLogMap_apply, (siteMixedLogMap C u.1).map_smul_univ, he]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster

/-- With the normalization ratios held fixed, the ordered restart
carries an exact power of the prescribed coupling at each finite
total endpoint order. -/
theorem orderedTaylorHistoryOrder_smul_coupling (P : GMT20Parameters)
    (c0 L : ℝ) (N : ℕ) (z : ℕ → ℂ) (a f : ℂ) (k n : ℕ) :
    P.orderedTaylorHistoryOrder c0 L N z (a*f) k n =
      a^(n+1) • P.orderedTaylorHistoryOrder c0 L N z f k n := by
  induction k generalizing n with
  | zero => simp only [orderedTaylorHistoryOrder, smul_zero]
  | succ k ih =>
    let W (m : ℕ) := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k m) +
      if m = 0 then f • taylorJetQuartic N else 0
    let W' (m : ℕ) := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z (a*f) k m) +
      if m = 0 then (a*f) • taylorJetQuartic N else 0
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    let R := (taylorJetGridAverage N).comp (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false)
    have hw : W' = fun m => a^(m+1) • W m := by
      funext m
      simp only [W,W',ih,map_smul,smul_add]
      by_cases h : m = 0
      · simp only [h,ite_true,zero_add,pow_one,mul_smul]
      · simp only [h,ite_false,smul_zero]
    change R (siteLogTotalOrder C W' (n+1)) = a^(n+1) • R (siteLogTotalOrder C W (n+1))
    rw [hw,siteLogTotalOrder_smul_degree,map_smul]

end TiltedIsing.Impl.Reference.GMT20Parameters
