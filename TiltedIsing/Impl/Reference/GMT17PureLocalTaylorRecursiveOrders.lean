-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEndpointResponse
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Expanding the incoming orders at each higher shell

Absolute convergence at each incoming support lets the independent
orders remain explicit under the next shell's connected coefficient.
This is the finite-volume Fubini step for the recursive signed
expansion used in GMT20 Appendix B.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

private theorem product_order_sums {r : ℕ} (c : Fin r → ℕ → ℂ)
    (hc : ∀ i, Summable fun n => ‖c i n‖) :
    (Summable fun n : Fin r → ℕ => ‖∏ i, c i (n i)‖) ∧
      (∑' n : Fin r → ℕ, ∏ i, c i (n i)) = ∏ i, ∑' n, c i n := by
  induction r with
  | zero =>
    letI : Fintype (Fin 0 → ℕ) := Fintype.ofFinite _
    exact ⟨(hasSum_fintype _).summable, by simp⟩
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => ℕ)
    let g (n : Fin r → ℕ) := ∏ i : Fin r, c i.succ (n i)
    have hg := ih (fun i => c i.succ) (fun i => hc i.succ)
    have he (p : ℕ × (Fin r → ℕ)) : (∏ i, c i (e p i)) = c 0 p.1 * g p.2 := by
      rw [Fin.prod_univ_succ]
      rfl
    constructor
    · apply e.summable_iff.mp
      change Summable (fun p => ‖∏ i, c i (e p i)‖)
      simp only [he]
      exact (hc 0).mul_norm hg.1
    · rw [← e.tsum_eq]
      simp only [he, Fin.prod_univ_succ]
      calc
        _ = (∑' n, c 0 n) * ∑' n, g n :=
          (tsum_mul_tsum_of_summable_norm (f := c 0) (g := g) (hc 0) hg.1).symm
        _ = _ := congrArg (_ * ·) hg.2

/-- Expand the coefficient of an arbitrary linear readout of a mixed
logarithm in the independent incoming orders. The multiple series
converges absolutely and keeps the original signed coefficients. -/
theorem siteMixedLogCoefficient_readout_basisTsum {d r : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ)
    (Y : Fin (r+1) → ℕ → Algebra d) (p : Algebra d →ₗ[ℂ] ℂ)
    (hY : ∀ i S, Summable fun n => ‖(monomialBasis d).coord S (Y i n)‖) :
    (Summable fun n : Fin (r+1) → ℕ => ‖p (siteMixedLogCoefficient C (fun i => Y i (n i)))‖) ∧
      p (siteMixedLogCoefficient C (fun i => basisTsum (monomialBasis d) (Y i))) =
        ∑' n : Fin (r+1) → ℕ, p (siteMixedLogCoefficient C (fun i => Y i (n i))) := by
  let b := monomialBasis d
  let v (τ : Fin (r+1) → Finset (Fin (2*d))) :=
    p (siteMixedLogCoefficient C (fun i => b (τ i)))
  let f (τ : Fin (r+1) → Finset (Fin (2*d))) (n : Fin (r+1) → ℕ) :=
    (∏ i, b.coord (τ i) (Y i (n i))) * v τ
  have hnorm (τ : Fin (r+1) → Finset (Fin (2*d))) :
      Summable fun n => ‖f τ n‖ := by
    simp only [f, norm_mul]
    exact (product_order_sums (fun i n => b.coord (τ i) (Y i n)) (fun i => hY i (τ i))).1.mul_right _
  have he (W : Fin (r+1) → Algebra d) :
    p (siteMixedLogCoefficient C W) = ∑ τ, (∏ i, b.coord (τ i) (W i)) * v τ := by
    rw [siteMixedLogCoefficient_eq_sum, map_sum]
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, v, b]
  have hsum (n : Fin (r+1) → ℕ) :
      p (siteMixedLogCoefficient C (fun i => Y i (n i))) = ∑ τ, f τ n := he _
  constructor
  · simp_rw [hsum]
    exact (summable_sum (s := Finset.univ) (fun τ _ => hnorm τ)).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => norm_sum_le _ _)
  · simp_rw [hsum]
    rw [Summable.tsum_finsetSum (fun τ _ => (hnorm τ).of_norm), he]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [f, b, coord_basisTsum, tsum_mul_right]
    exact congrArg (· * v τ)
      (product_order_sums (fun i n => b.coord (τ i) (Y i n)) (fun i => hY i (τ i))).2.symm

/-- Regroup the independent incoming orders by their total degree.
Every total-degree coefficient is a finite sum, and the regrouping
preserves the value of the absolutely convergent series. -/
theorem tsum_incomingOrders_eq_tsum_total {r : ℕ} (f : (Fin r → ℕ) → ℂ)
    (hf : Summable fun n => ‖f n‖) :
    (∑' n, f n) = ∑' m : ℕ,
      ∑ n ∈ (Fintype.piFinset (fun _ : Fin r => Finset.range (m+1))).filter
        (fun n => (∑ i, n i) = m), f n := by
  classical
  let degree (n : Fin r → ℕ) := ∑ i, n i
  refine (hf.of_norm.hasSum.tsum_fiberwise degree).tsum_eq.symm.trans (tsum_congr fun m => ?_)
  let s := (Fintype.piFinset (fun _ : Fin r => Finset.range (m+1))).filter (fun n => degree n = m)
  have hs (n : Fin r → ℕ) : n ∈ s ↔ degree n = m := by
    simp only [s, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
    apply Nat.lt_succ_of_le
    rw [← h]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  have hs' (n : Fin r → ℕ) : n ∈ s ↔ n ∈ degree ⁻¹' {m} :=
    (hs n).trans Set.mem_singleton_iff.symm
  letI : Fintype (degree ⁻¹' {m} : Set (Fin r → ℕ)) := Fintype.ofFinset s hs'
  rw [tsum_fintype]
  exact (Finset.sum_subtype s hs' f).symm

end TiltedIsing.Impl.Reference.SiteCluster
