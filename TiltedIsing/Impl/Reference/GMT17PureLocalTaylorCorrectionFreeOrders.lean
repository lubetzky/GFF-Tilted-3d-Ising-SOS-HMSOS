-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCorrectionFreeBudget
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorHistoryOrders
import Mathlib.Tactic

/-! # Absolute regrouping on the correction-free prefix

At fixed volume and scale the mixed-order mass allows the signed
shell logarithm to be regrouped into finite total-order coefficients.
This is a step towards the order-by-order spatial limits in GMT20
Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

private theorem summable_totalOrder_coord {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d) (S : Finset (Fin (2*d)))
    (hW : ∀ U, Summable fun n => ‖(monomialBasis d).coord U (W n)‖)
    (houter : Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
      ‖(monomialBasis d).coord S (siteMixedLogCoefficient C (fun i => W (u i)))‖) :
    Summable fun n => ‖(monomialBasis d).coord S (siteLogTotalOrder C W n)‖ := by
  let p := (monomialBasis d).coord S
  let f (u : PositiveIncomingOrders) := p (siteMixedLogCoefficient C (fun i => W (u.2 i)))
  have hf : Summable fun u => ‖f u‖ := by
    apply (summable_sigma_of_nonneg (fun u => norm_nonneg (f u))).mpr
    exact ⟨fun r => (siteMixedLogCoefficient_readout_basisTsum C (fun _ : Fin (r+1) => W)
      p (fun _ => hW)).1, houter⟩
  have hs (n : ℕ) : (∑' u : PositiveIncomingOrders.degree ⁻¹' ({n} : Set ℕ), ‖f u.1‖) =
      ∑ u ∈ positiveIncomingOrdersOfDegree n, ‖f u‖ := by
    have hmem (u : PositiveIncomingOrders) :
        u ∈ positiveIncomingOrdersOfDegree n ↔ u ∈ PositiveIncomingOrders.degree ⁻¹' {n} :=
      (mem_positiveIncomingOrdersOfDegree n u).trans Set.mem_singleton_iff.symm
    letI : Fintype (PositiveIncomingOrders.degree ⁻¹' ({n} : Set ℕ)) := Fintype.ofFinset _ hmem
    rw [tsum_fintype]
    exact (Finset.sum_subtype _ hmem (fun u => ‖f u‖)).symm
  have hsum := (hf.hasSum.tsum_fiberwise PositiveIncomingOrders.degree).summable
  simp_rw [hs] at hsum
  refine hsum.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
  simp only [siteLogTotalOrder, map_sum]
  exact norm_sum_le _ _

private theorem basisTsum_positive_totalOrder {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (W : ℕ → Algebra d)
    (h : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (siteLogTotalOrder C W n)‖) :
    basisTsum (monomialBasis d) (siteLogTotalOrder C W) =
      basisTsum (monomialBasis d) (fun n => siteLogTotalOrder C W (n+1)) := by
  apply (monomialBasis d).ext_elem
  intro S
  change (monomialBasis d).coord S _ = (monomialBasis d).coord S _
  rw [coord_basisTsum, coord_basisTsum, (h S).of_norm.tsum_eq_zero_add]
  have he : positiveIncomingOrdersOfDegree 0 = ∅ := by
    ext u
    simp [positiveIncomingOrdersOfDegree,Finset.mem_sigma]
  simp [siteLogTotalOrder,he]

private theorem basisTsum_add_at_zero {d : ℕ} (W : ℕ → Algebra d) (Q : Algebra d)
    (hW : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (W n)‖) :
    basisTsum (monomialBasis d) (fun n => W n + if n = 0 then Q else 0) =
      basisTsum (monomialBasis d) W + Q := by
  apply (monomialBasis d).ext_elem
  intro S
  change (monomialBasis d).coord S _ = (monomialBasis d).coord S _
  simp only [coord_basisTsum,map_add,apply_ite (fun x : Algebra d => (monomialBasis d).coord S x),
    map_zero]
  have h := (hasSum_ite_eq (0 : ℕ) ((monomialBasis d).coord S Q)).summable
  rw [(hW S).of_norm.tsum_add h, tsum_ite_eq]

private theorem siteLogSum_eq_basisTsum_positive_totalOrder_of_orderMass {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (W : ℕ → Algebra d) (Y : Algebra d)
    (hY : basisTsum (monomialBasis d) W = Y)
    (hW : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (W n)‖)
    (hlog : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (siteLogCoefficient C Y n)‖)
    (hmass : ∀ S, Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
      ‖(monomialBasis d).coord S (siteMixedLogCoefficient C (fun i => W (u i)))‖) :
    (∀ S, Summable fun n => ‖(monomialBasis d).coord S (siteLogTotalOrder C W (n+1))‖) ∧
    siteLogSum C Y = basisTsum (monomialBasis d) (fun n => siteLogTotalOrder C W (n+1)) := by
  have hsum (S : Finset (Fin (2*d))) :
      Summable fun n => ‖(monomialBasis d).coord S (siteLogTotalOrder C W n)‖ :=
    summable_totalOrder_coord C W S hW (hmass S)
  refine ⟨fun S => (summable_nat_add_iff (f := fun n => ‖(monomialBasis d).coord S
    (siteLogTotalOrder C W n)‖) 1).mpr (hsum S), ?_⟩
  have hmap := map_siteLogSum_eq_basisTsum_totalOrder_of_summable (d := d) (e := d) C W LinearMap.id
    hW (fun S => by rw [hY]; exact hlog S)
    (fun S => by simpa only [LinearMap.id_apply] using hmass S)
  rw [hY] at hmap
  have he : siteLogSum C Y = basisTsum (monomialBasis d) (siteLogTotalOrder C W) := by
    simpa only [LinearMap.id_apply] using hmap
  exact he.trans (basisTsum_positive_totalOrder C W hsum)

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The correction-free signed shell logarithm equals its finite
total-degree expansion when the absolute mixed-order mass is
summable at each incoming scale. Coordinate summability of the
actual arity series comes from the uniform activity induction. -/
theorem taylorCorrectionFreeLog_eq_basisTsum_totalOrder_of_orderMass
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ (t : ℝ), |t| ≤ a → ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
      ∀ {N : ℕ}, 0 < N → L ≤ N*(Real.pi/c0) →
      let z := P.pureLocalScalarRatio c0 t
      let f := (t : ℂ)*((L : ℂ)/N)^2
      let C j := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L j (z j))
      let H := P.orderedTaylorHistoryOrder c0 L N z f
      let W j n := siteRescaleEven (1+z j)⁻¹ (H j n) +
        if n = 0 then f • taylorJetQuartic N else 0
      (∀ j ≤ k, ‖z j‖ ≤ 1/96) →
      (∀ j ≤ k, ∀ S, Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
        ‖(monomialBasis (taylorJetDim N)).coord S
          (siteMixedLogCoefficient (C j) (fun i => W j (u i)))‖) →
      let Y := P.taylorCorrectionFreePrefix c0 t L N k + f • taylorJetQuartic N
      (∀ S, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord S
        (siteLogTotalOrder (C k) (W k) (n+1))‖) ∧
      siteLogSum (C k) Y =
        basisTsum (monomialBasis (taylorJetDim N)) (fun n => siteLogTotalOrder (C k) (W k) (n+1)) := by
  obtain ⟨κmax,hκmax,hguard⟩ := P.taylorCorrectionFreePrefix_activity_and_summable_of_smallRatios c0 hc
  have hκ : κmax/2 ∈ Set.Ioc 0 κmax := ⟨half_pos hκmax, (half_lt_self hκmax).le⟩
  obtain ⟨ρ,_,hguard⟩ := hguard (κmax/2) hκ
  obtain ⟨a,_,ha,_,hguard⟩ := hguard ρ le_rfl
  refine ⟨a,ha,?_⟩
  intro t ht k L hL N hN hm z f C H W hz hmass Y
  let d := taylorJetDim N
  let b := monomialBasis d
  let A j := (siteRescaleEven (1+z j)⁻¹ : Algebra d →ₗ[ℂ] Algebra d)
  let V := P.taylorCorrectionFreePrefix c0 t L N
  let T j n := siteLogTotalOrder (C j) (W j) (n+1)
  let R j := (taylorJetGridAverage N).comp
    (taylorTrimLinearOrdered c0 L j taylorTrimLegLexRank false)
  have hlog j (hj : j ≤ k) :
      ∀ S, Summable fun n => ‖b.coord S (siteLogCoefficient (C j)
        (V j + f • taylorJetQuartic N) n)‖ :=
    (hguard t ht j ((pow_le_pow_right₀ (by norm_num) hj).trans hL) hN hm
      (fun i hi => hz i (hi.trans hj))).2
  have hstep j (hj : j ≤ k) (hH : ∀ S, Summable fun n => ‖b.coord S (H j n)‖)
      (hV : V j = basisTsum b (fun n => A j (H j n))) :
      (∀ S, Summable fun n => ‖b.coord S (T j n)‖) ∧
      siteLogSum (C j) (V j + f • taylorJetQuartic N) = basisTsum b (T j) := by
    have hA := summable_coord_map b b (A j) (H j) hH
    have hw : ∀ S, Summable fun n => ‖b.coord S (W j n)‖ := by
      intro S
      have he n : b.coord S (W j n) =
          b.coord S (A j (H j n)) + if n = 0 then b.coord S (f • taylorJetQuartic N) else 0 := by
        by_cases hn : n = 0 <;> simp [W,A,hn]
      simp only [he]
      exact ((hA S).add (hasSum_ite_eq (0 : ℕ) ‖b.coord S (f • taylorJetQuartic N)‖).summable).of_nonneg_of_le
        (fun n => norm_nonneg _) (fun n => by
          simpa only [apply_ite norm, norm_zero] using
            norm_add_le (b.coord S (A j (H j n))) (if n = 0 then b.coord S (f • taylorJetQuartic N) else 0))
    have hY : basisTsum b (W j) = V j + f • taylorJetQuartic N := by
      rw [hV]
      exact basisTsum_add_at_zero (fun n => A j (H j n)) _ hA
    exact siteLogSum_eq_basisTsum_positive_totalOrder_of_orderMass (C j) (W j) _ hY hw
      (hlog j hj) (hmass j hj)
  have hh j (hj : j ≤ k) :
      (∀ S, Summable fun n => ‖b.coord S (H j n)‖) ∧
      V j = basisTsum b (fun n => A j (H j n)) := by
    induction j with
    | zero =>
      refine ⟨fun S => by simp [H,orderedTaylorHistoryOrder], ?_⟩
      simp [V,taylorCorrectionFreePrefix,H,orderedTaylorHistoryOrder,basisTsum]
    | succ j ih =>
      obtain ⟨hs,he⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨hsT,heT⟩ := hstep j (Nat.le_of_succ_le hj) hs he
      have heH n : H (j+1) n = R j (T j n) := rfl
      have hsH := summable_coord_map b b (R j) (T j) hsT
      refine ⟨fun S => by simpa only [heH] using hsH S, ?_⟩
      change P.taylorOrderedSignedRestart c0 L N j (z j) (1+z (j+1))
        (V j + f • taylorJetQuartic N) = _
      rw [P.taylorOrderedSignedRestart_eq_normalized_raw]
      change A (j+1) (R j (siteLogSum (C j) (V j + f • taylorJetQuartic N))) = _
      rw [heT, map_basisTsum b b (R j) (T j) hsT, map_basisTsum b b (A (j+1)) _ hsH]
      rfl
  exact hstep k le_rfl (hh k le_rfl).1 (hh k le_rfl).2

end TiltedIsing.Impl.Reference.GMT20Parameters
