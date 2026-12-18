-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTotalOrder
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedStepBound
import Mathlib.Tactic

/-! # Finite total-degree coefficients for ordered Taylor restarts

The field ratios are fixed when counting the prescribed quartic
endpoints. A coefficient at any fixed degree involves finitely many
incoming order assignments even when the full shell sum is infinite.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

/-- The coefficient at the given total order of a shell log with prescribed
incoming coefficients indexed by their positive orders minus one. -/
@[expose] noncomputable def siteLogTotalOrder {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d) (n : ℕ) : Algebra d :=
  ∑ u ∈ positiveIncomingOrdersOfDegree n,
    siteMixedLogCoefficient C (fun i => W (u.2 i))

/-- A linear projection of the full logarithm can be performed at
each total degree before its coordinatewise series is assembled. -/
theorem map_siteLogSum_eq_basisTsum_totalOrder_of_summable {d e : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (W : ℕ → Algebra d)
    (p : Algebra d →ₗ[ℂ] Algebra e)
    (hW : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (W n)‖)
    (hlog : ∀ S, Summable fun n => ‖(monomialBasis d).coord S
      (siteLogCoefficient C (basisTsum (monomialBasis d) W) n)‖)
    (houter : ∀ S, Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
      ‖(monomialBasis e).coord S (p (siteMixedLogCoefficient C (fun i => W (u i))))‖) :
    p (siteLogSum C (basisTsum (monomialBasis d) W)) =
      basisTsum (monomialBasis e) (fun n => p (siteLogTotalOrder C W n)) := by
  let b := monomialBasis e
  apply b.ext_elem
  intro S
  change b.coord S _ = b.coord S _
  rw [coord_basisTsum]
  have h := siteLogSum_readout_tsum_degree_of_summable C W ((b.coord S).comp p) hW hlog (houter S)
  simp only [LinearMap.comp_apply] at h
  rw [h]
  simp only [siteLogTotalOrder, map_sum]

private theorem positiveIncomingOrdersOfDegree_one :
    positiveIncomingOrdersOfDegree 1 = {⟨0, fun _ => 0⟩} := by
  classical
  ext u
  rcases u with ⟨r,v⟩
  rw [mem_positiveIncomingOrdersOfDegree, Finset.mem_singleton]
  constructor
  · intro h
    change ∑ i, (v i + 1) = 1 at h
    have hr : r+1 ≤ ∑ i, (v i + 1) := by
      calc
        _ = ∑ _i : Fin (r+1), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.succ_le_succ (Nat.zero_le _)
    have hr0 : r = 0 := by omega
    subst r
    have hv : v = fun _ => 0 := by
      funext i
      have hi : v i + 1 ≤ ∑ j, (v j + 1) :=
        Finset.single_le_sum (f := fun j => v j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [hv]
  · intro h
    rw [h]
    simp [PositiveIncomingOrders.degree]

/-- The linear total-degree term selects the single order-one input. -/
theorem siteLogTotalOrder_one {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d) :
    siteLogTotalOrder C W 1 = siteLogCoefficient C (W 0) 1 := by
  rw [siteLogTotalOrder, positiveIncomingOrdersOfDegree_one, Finset.sum_singleton]
  rfl

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- Irrelevant coefficients for the ordered restart with prescribed
ratios and vanishing finite local correction. The fresh quartic
endpoint enters at positive degree one in every shell. -/
@[expose] noncomputable def orderedTaylorHistoryOrder (P : GMT20Parameters)
    (c0 L : ℝ) (N : ℕ) (z : ℕ → ℂ) (f : ℂ) : ℕ → ℕ → Algebra (taylorJetDim N)
  | 0 => fun _ => 0
  | k+1 => fun n =>
    let W := fun m => siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k m) +
      if m = 0 then f • taylorJetQuartic N else 0
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    taylorJetGridAverage N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
      (siteLogTotalOrder C W (n+1)))

/-- The ordered irrelevant recursion never carries a term with only
one prescribed quartic endpoint. -/
theorem orderedTaylorHistoryOrder_zero_endpoint (P : GMT20Parameters) (c0 : ℝ)
    (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (z : ℕ → ℂ) (f : ℂ) (k : ℕ) : P.orderedTaylorHistoryOrder c0 L N z f k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [orderedTaylorHistoryOrder, zero_add, siteLogTotalOrder_one, ih, map_zero, ite_true]
    have hl (C : Matrix (Fin (taylorJetDim N)) (Fin (taylorJetDim N)) ℂ) :
        siteLogCoefficient C (f • taylorJetQuartic N) 1 =
          f • siteLogCoefficient C (taylorJetQuartic N) 1 := by
      simp [siteLogCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
        externalCovarianceFunctional_doubled]
    rw [hl, P.siteLogCoefficient_one_taylorJetQuartic c0 hc hL hN,
      map_smul, taylorTrimLinearOrdered_taylorJetQuartic_eq_zero, smul_zero, map_zero]

end TiltedIsing.Impl.Reference.GMT20Parameters
