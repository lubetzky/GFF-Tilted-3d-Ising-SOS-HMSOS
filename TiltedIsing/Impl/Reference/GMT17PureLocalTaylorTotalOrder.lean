-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRecursiveOrders
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Total endpoint degree of the one-shell recursion

Each incoming term has a positive order. At a fixed total degree,
both the outer shell-log arity and every incoming order range over
finite sets. An absolutely summable family can be grouped this way
before taking any spatial grid limit.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

/-- The shell-log order and the incoming positive orders minus one. -/
abbrev PositiveIncomingOrders := Σ r : ℕ, Fin (r+1) → ℕ

/-- The total degree counts every incoming order starting at one. -/
@[expose] def PositiveIncomingOrders.degree (u : PositiveIncomingOrders) : ℕ :=
  ∑ i, (u.2 i + 1)

/-- The exact finite set of incoming orders at a fixed total degree. -/
@[expose] def positiveIncomingOrdersOfDegree (m : ℕ) : Finset PositiveIncomingOrders :=
  ((Finset.range m).sigma (fun r => Fintype.piFinset (fun _ : Fin (r+1) => Finset.range m))).filter
    (fun u => u.degree = m)

@[simp] theorem mem_positiveIncomingOrdersOfDegree (m : ℕ) (u : PositiveIncomingOrders) :
    u ∈ positiveIncomingOrdersOfDegree m ↔ u.degree = m := by
  rcases u with ⟨r,u⟩
  simp only [positiveIncomingOrdersOfDegree, Finset.mem_filter, Finset.mem_sigma,
    Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨And.right, fun hm => ⟨⟨?_, fun i => ?_⟩, hm⟩⟩
  · apply Nat.lt_of_succ_le
    rw [← hm]
    change r+1 ≤ ∑ i, (u i + 1)
    calc
      _ = ∑ _i : Fin (r+1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun _ _ => Nat.succ_le_succ (Nat.zero_le _)
  · rw [← hm]
    exact Nat.lt_of_succ_le (Finset.single_le_sum
      (f := fun j : Fin (r+1) => u j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- The absolutely convergent incoming orders over all arities regroup
by total degree. This retains the signed shell factors. -/
theorem tsum_positiveIncomingOrders_eq_tsum_degree (f : PositiveIncomingOrders → ℂ)
    (hf : Summable fun u => ‖f u‖) :
    (∑' u, f u) = ∑' m, ∑ u ∈ positiveIncomingOrdersOfDegree m, f u := by
  refine (hf.of_norm.hasSum.tsum_fiberwise PositiveIncomingOrders.degree).tsum_eq.symm.trans
    (tsum_congr fun m => ?_)
  have hs (u : PositiveIncomingOrders) :
      u ∈ positiveIncomingOrdersOfDegree m ↔ u ∈ PositiveIncomingOrders.degree ⁻¹' {m} :=
    (mem_positiveIncomingOrdersOfDegree m u).trans Set.mem_singleton_iff.symm
  letI : Fintype (PositiveIncomingOrders.degree ⁻¹' {m} : Set PositiveIncomingOrders) :=
    Fintype.ofFinset _ hs
  rw [tsum_fintype]
  exact (Finset.sum_subtype _ hs f).symm

/-- A positive reserve on the total incoming order gives a geometric
dominator on the finite grouped coefficients. -/
theorem norm_sum_positiveIncomingOrders_le_of_weightedBound
    (f : PositiveIncomingOrders → ℂ) {R B : ℝ} (hR : 0 < R)
    (hsum : Summable fun u => ‖f u‖ * R^u.degree)
    (hB : (∑' u, ‖f u‖ * R^u.degree) ≤ B) (m : ℕ) :
    ‖∑ u ∈ positiveIncomingOrdersOfDegree m, f u‖ ≤ B * R⁻¹^m := by
  have hfinite := hsum.sum_le_tsum (positiveIncomingOrdersOfDegree m)
    (fun u _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _))
  have hdegree : ∑ u ∈ positiveIncomingOrdersOfDegree m, ‖f u‖ * R^u.degree =
      (∑ u ∈ positiveIncomingOrdersOfDegree m, ‖f u‖) * R^m := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u hu => by rw [(mem_positiveIncomingOrdersOfDegree m u).mp hu]
  rw [hdegree] at hfinite
  refine (norm_sum_le _ _).trans ?_
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hR _)).mpr (hfinite.trans hB)

private theorem basisTsum_readout_eq_tsum {d : ℕ} (W : ℕ → Algebra d)
    (p : Algebra d →ₗ[ℂ] ℂ)
    (hW : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (W n)‖) :
    (Summable fun n => ‖p (W n)‖) ∧
      p (basisTsum (monomialBasis d) W) = ∑' n, p (W n) := by
  let b := monomialBasis d
  have he (n) : p (W n) = ∑ S, b.coord S (W n) * p (b S) := by
    conv_lhs => rw [← b.sum_repr (W n)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hs (S) : Summable fun n => ‖b.coord S (W n) * p (b S)‖ := by
    simp only [norm_mul]
    exact (hW S).mul_right _
  constructor
  · refine (summable_sum (s := Finset.univ) (fun S _ => hs S)).of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => ?_)
    rw [he]
    exact norm_sum_le _ _
  · simp_rw [he]
    rw [Summable.tsum_finsetSum (fun S _ => (hs S).of_norm)]
    simp only [basisTsum, map_sum, map_smul, smul_eq_mul, tsum_mul_right, b]

private theorem sum_mixedLogCoefficient_eq_tsum_degree {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (W : ℕ → Algebra d) (p : Algebra d →ₗ[ℂ] ℂ)
    (hW : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (W n)‖)
    (houter : Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
      ‖p (siteMixedLogCoefficient C (fun i => W (u i)))‖) :
    (∑' r : ℕ, p (siteMixedLogCoefficient C
      (fun _ : Fin (r+1) => basisTsum (monomialBasis d) W))) =
      ∑' m, ∑ u ∈ positiveIncomingOrdersOfDegree m,
        p (siteMixedLogCoefficient C (fun i => W (u.2 i))) := by
  let f (u : PositiveIncomingOrders) := p (siteMixedLogCoefficient C (fun i => W (u.2 i)))
  have hnorm (r : ℕ) : Summable fun u : Fin (r+1) → ℕ => ‖f ⟨r,u⟩‖ :=
    (siteMixedLogCoefficient_readout_basisTsum C (fun _ : Fin (r+1) => W) p (fun _ => hW)).1
  have hf : Summable fun u => ‖f u‖ :=
    (summable_sigma_of_nonneg (fun u => norm_nonneg (f u))).mpr ⟨hnorm, houter⟩
  calc
    _ = ∑' r, ∑' u : Fin (r+1) → ℕ, f ⟨r,u⟩ := by
      apply tsum_congr
      intro r
      exact (siteMixedLogCoefficient_readout_basisTsum C (fun _ : Fin (r+1) => W) p
        (fun _ => hW)).2
    _ = ∑' u, f u := (hf.of_norm.tsum_sigma' fun r => (hnorm r).of_norm).symm
    _ = _ := tsum_positiveIncomingOrders_eq_tsum_degree f hf

/-- Read any linear Taylor projection of the actual connected sum
on its explicit finite total-degree coefficients. -/
theorem siteLogSum_readout_tsum_degree_of_summable {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (W : ℕ → Algebra d)
    (p : Algebra d →ₗ[ℂ] ℂ)
    (hW : ∀ S, Summable fun n => ‖(monomialBasis d).coord S (W n)‖)
    (hlog : ∀ S, Summable fun n => ‖(monomialBasis d).coord S
      (siteLogCoefficient C (basisTsum (monomialBasis d) W) n)‖)
    (houter : Summable fun r : ℕ => ∑' u : Fin (r+1) → ℕ,
      ‖p (siteMixedLogCoefficient C (fun i => W (u i)))‖) :
    p (siteLogSum C (basisTsum (monomialBasis d) W)) =
      ∑' m, ∑ u ∈ positiveIncomingOrdersOfDegree m,
        p (siteMixedLogCoefficient C (fun i => W (u.2 i))) := by
  let Y := basisTsum (monomialBasis d) W
  have hr := basisTsum_readout_eq_tsum (siteLogCoefficient C Y) p hlog
  calc
    _ = ∑' n, p (siteLogCoefficient C Y n) := hr.2
    _ = ∑' r, p (siteLogCoefficient C Y (r+1)) := by
      rw [hr.1.of_norm.tsum_eq_zero_add, siteLogCoefficient_zero, map_zero, zero_add]
    _ = _ := sum_mixedLogCoefficient_eq_tsum_degree C W p hW houter

end TiltedIsing.Impl.Reference.SiteCluster
