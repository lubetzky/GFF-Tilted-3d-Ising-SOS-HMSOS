-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
public import TiltedIsing.Impl.RG.JetKernelSymbol
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledMarkedDegreeReserve
import Mathlib.Tactic

/-! # Occurrence selection sums for the sampled quadratic defect -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Sum factorial-normalized quadratic sector
bounds over every retained selection of size two. The input masses
from the disjoint colour fibres are summed before the counting
bound. The factor of the marked degree counts displaced slots only
at the marked word. -/
theorem witnessEndpoint_sampledQuadraticSelections_sum_le
    {m : ℕ} (f : Fin m → ℕ) (root : Fin m)
    (a τ Λ C : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (M : Fin m → ℝ) (hM : ∀ i, 0 ≤ M i) :
    let E := (Fintype.piFinset (fun i => Finset.range (f i + 1))).filter (fun e => (∑ i : Fin m, e i) = 2)
    ∀ (B : (e : {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type)
      [∀ e S, Fintype (B e S)]
      (mass : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
        B e S → Fin m → ℝ)
      (cost : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) → B e S → ℝ),
      (∀ e S, (∑ b, ∏ i, mass e S b i) ≤ ∏ i, M i) →
      (∀ e S b, cost e S b ≤
        (C * (f root : ℝ) * (4 * Λ ^ (m - 1) / (m.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (a ^ 2 * τ ^ (∑ i : Fin m, (f i - e.val i)))) * ∏ i, mass e S b i) →
      (∑ e, ∑ S, ∑ b, cost e S b) ≤
        C * (f root : ℝ) * jetKernelOneStepCountedBranching f a τ Λ * ∏ i, M i := by
  intro E B _ mass cost hpartition hcost
  let prefactor := C * (f root : ℝ) * (4 * Λ ^ (m - 1) / (m.factorial : ℝ))
  let trees (e : Fin m → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ)
  let term (e : Fin m → ℕ) :=
    trees e * ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)
  have hE (e : {e // e ∈ E}) : (∑ i : Fin m, e.val i) = 2 := (Finset.mem_filter.mp e.property).2
  have hpow (e : {e // e ∈ E}) :
      a ^ 2 * τ ^ (∑ i : Fin m, (f i - e.val i)) = ∏ i, a ^ (e.val i) * τ ^ (f i - e.val i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hE e]
  have hsel (e : {e // e ∈ E}) :
      (∑ S, ∑ b, cost e S b) ≤ prefactor * term e.val * ∏ i, M i := by
    let K := prefactor * trees e.val * (a ^ 2 * τ ^ (∑ i : Fin m, (f i - e.val i)))
    have hK : 0 ≤ K := by unfold K prefactor trees; positivity
    calc
      _ ≤ ∑ S : JetKernelOneStepSelections f e.val, K * ∏ i, M i := by
        apply Finset.sum_le_sum
        intro S _
        refine (Finset.sum_le_sum (fun b _ => hcost e S b)).trans ?_
        change (∑ b, K * ∏ i, mass e S b i) ≤ _
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hpartition e S) hK
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, jetKernelOneStepSelections_card,
          Nat.cast_prod]
        unfold K term
        rw [hpow e]
        simp only [Finset.prod_mul_distrib]
        ring
  calc
    _ ≤ ∑ e : {e // e ∈ E}, prefactor * term e.val * ∏ i, M i :=
      Finset.sum_le_sum fun e _ => hsel e
    _ = prefactor * (∑ e ∈ E, term e) * ∏ i, M i := by
      rw [← Finset.sum_coe_sort E, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := by
      unfold jetKernelOneStepCountedBranching
      change _ ≤ C * (f root : ℝ) *
        (4 * Λ ^ (m - 1) / (m.factorial : ℝ) *
          (∑ e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1)), term e)) * ∏ i, M i
      rw [← mul_assoc (C * (f root : ℝ))]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by unfold prefactor; positivity))
        (Finset.prod_nonneg fun i _ => hM i)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun e _ _ => by unfold term trees; positivity)

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Sum the positive-order fixed-degree
majorants over all possible input degrees. The prefactor is uniform
in the degree range. The resulting product includes the total
first-moment mass of the marked row and ordinary masses elsewhere. -/
theorem witnessEndpoint_sampledQuadraticDegreeSum_le
    {m B : ℕ} (hm : 2 ≤ m) (root : Fin m)
    (a τ Λ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ)
    (hreserve : a + 4 * τ ≤ 9 / 10)
    (mass : Fin m → Fin B → ℝ) (hMass : ∀ i n, 0 ≤ mass i n) :
    (∑ d : Fin m → Fin B, ((d root).val + 2 : ℕ) *
      jetKernelOneStepCountedBranching (fun i => (d i).val + 2) a τ Λ * ∏ i, mass i (d i)) ≤
      9 * (4 / ((m : ℝ) * (m - 1 : ℕ)) * Λ ^ (m - 1) * (1 / 2 : ℝ) ^ m) *
        ∏ i, ∑ n, mass i n := by
  let K := 9 * (4 / ((m : ℝ) * (m - 1 : ℕ)) * Λ ^ (m - 1) * (1 / 2 : ℝ) ^ m)
  calc
    _ ≤ ∑ d : Fin m → Fin B, K * ∏ i, mass i (d i) := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_right
        (witnessEndpoint_sampledCountedBranching_mul_markedDegree_le hm
          (fun i => (d i).val + 2) root a τ Λ ha hτ hΛ hreserve)
        (Finset.prod_nonneg fun i _ => hMass i (d i))
    _ = _ := by rw [← Finset.mul_sum, Fintype.prod_sum mass]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Partition the complete word masses by their
ordered colour profiles. A restricted sum over profiles that admit
the chosen contraction is bounded by the product of the full word
masses without charging the number of profiles. -/
theorem witnessEndpoint_sampledQuadraticColorMass_le
    {m : ℕ} (f : Fin m → ℕ)
    (mass : (i : Fin m) → (Fin (f i) → JetLeg) → ℝ)
    (hmass : ∀ i L, 0 ≤ mass i L)
    (B : Finset ((i : Fin m) → Fin (f i) → Bool)) :
    let colorMass (i : Fin m) (b : Fin (f i) → Bool) :=
      ∑ L : {L : Fin (f i) → JetLeg // (fun j => decide ((L j).1.val % 2 = 0)) = b},
        mass i L.val
    (∑ b ∈ B, ∏ i, colorMass i (b i)) ≤ ∏ i, ∑ L, mass i L := by
  intro colorMass
  have hfull (i : Fin m) : (∑ b, colorMass i b) = ∑ L, mass i L := by
    exact Fintype.sum_fiberwise (fun (L : Fin (f i) → JetLeg) j =>
      decide ((L j).1.val % 2 = 0)) (mass i)
  calc
    _ ≤ ∑ b : ((i : Fin m) → Fin (f i) → Bool), ∏ i, colorMass i (b i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      intro b _ _
      exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun L _ => hmass i L.val
    _ = _ := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_congr rfl fun i _ => hfull i

end TiltedIsing.Impl.Transfer
