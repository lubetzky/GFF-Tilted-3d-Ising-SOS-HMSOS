-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
public import TiltedIsing.Impl.RG.JetKernelOneStepSelectedHistoryCount
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-! # Summation of the marked shell branching histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The Taylor allocation weight for ordered source slots. Repeated
occurrences retain distinct slots before choosing their owner. -/
@[expose] noncomputable def sourceAllocationFactor {m s : ℕ} (owner : Fin m → Fin s) : ℝ :=
  (∏ i, (Fintype.card {l : Fin m // owner l = i}).factorial : ℝ) / m.factorial

/-- The child factorials never cost more than the original source
factorial, also when the same source amplitude is used in every slot. -/
theorem sourceAllocationFactor_le_one {m s : ℕ} (owner : Fin m → Fin s) :
    0 ≤ sourceAllocationFactor owner ∧ sourceAllocationFactor owner ≤ 1 := by
  let c (i : Fin s) := Fintype.card {l : Fin m // owner l = i}
  have hsum : ∑ i, c i = m := by
    simpa only [Fintype.card_sigma, Fintype.card_fin, c] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv owner)
  have h := Nat.le_of_dvd (Nat.factorial_pos (∑ i, c i))
    (Nat.prod_factorial_dvd_factorial_sum Finset.univ c)
  rw [hsum] at h
  refine ⟨by unfold sourceAllocationFactor; positivity, ?_⟩
  unfold sourceAllocationFactor
  apply (div_le_one (by positivity)).2
  exact_mod_cast h

private theorem subword_length_eq_card {s : ℕ} (e : SourceWord) (owner : Fin e.length → Fin s)
    (i : Fin s) : (subword e owner i).length = Fintype.card {l : Fin e.length // owner l = i} := by
  classical
  let p (l : Fin e.length) := owner l = i
  have hall : (List.finRange e.length).toFinset = Finset.univ := by ext j; simp
  rw [subword, List.length_filterMap_eq_countP, List.ofFn_eq_map, List.countP_map]
  have hpred : (fun x : Fin e.length =>
      (if owner x = i then some (e.get x) else none).isSome) = fun x => decide (p x) := by
    funext x
    dsimp only [p]
    by_cases hx : owner x = i <;> simp [hx]
  change List.countP (fun x : Fin e.length =>
    (if owner x = i then some (e.get x) else none).isSome) (List.finRange e.length) = _
  rw [hpred, ← (List.nodup_finRange e.length).card_eq_countP (P := p), hall,
    Fintype.card_subtype p]

/-- The weight used in the counted sum is exactly the complex factorial
weight of the signed kernel allocation. Contacts in one child retain
their factorial even if their source labels coincide. -/
theorem sourceAllocationFactor_eq_subword {s : ℕ} (e : SourceWord) (owner : Fin e.length → Fin s) :
    (sourceAllocationFactor owner : ℂ) =
      (e.length.factorial : ℂ)⁻¹ * ∏ i, ((subword e owner i).length.factorial : ℂ) := by
  rw [sourceAllocationFactor]
  push_cast
  simp only [subword_length_eq_card, div_eq_mul_inv]
  exact mul_comm _ _

/-- The actual Wick histories at each retained selection fit the
counted branching majorant if each lifted row satisfies the one-history
mass bound. The innermost index may include joint source images, jet
labels and field lifts. The slot capacity counts the actual complement
of the retained selection. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem shellMarkedBranching_mass_le_of_liftBounds {s : ℕ}
    (f : Fin s → ℕ) (D : Finset (Fin s → ℕ))
    (hD : D ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (q : (e : Fin s → ℕ) → JetKernelOneStepSelections f e → ℕ)
    (b w : (e : Fin s → ℕ) → (E : JetKernelOneStepSelections f e) → Fin (q e E) → Fin s)
    (hcap : ∀ e ∈ D, ∀ E v, Nat.card {j : Fin (q e E) ⊕ Fin (q e E) //
      Sum.elim (b e E) (w e E) j = v} = f v - e v)
    (I : (e : Fin s → ℕ) → JetKernelOneStepSelections f e → Type*)
    (row : (e : Fin s → ℕ) → (E : JetKernelOneStepSelections f e) →
      JetKernelOneStepWickHistories (b e E) (w e E) → I e E → ℂ)
    (a τ lam B : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (A : Fin s → ℕ → ℝ) (hA : ∀ i d, 0 ≤ A i d)
    (hlift : ∀ e E (h : JetKernelOneStepWickHistories (b e E) (w e E)),
      Summable (fun u => ‖row e E h u‖) ∧
      (∑' u, ‖row e E h u‖) ≤ B * (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
        ∏ i, a ^ (e i) * τ ^ (f i - e i) * A i (f i)) :
    let J := Σ e : D, Σ E : JetKernelOneStepSelections f e.val,
      JetKernelOneStepWickHistories (b e.val E) (w e.val E)
    let g (v : Σ j : J, I j.1.val j.2.1) := ‖row v.1.1.val v.1.2.1 v.1.2.2 v.2‖
    Summable g ∧
      (∑' v, g v) ≤ B * (jetKernelOneStepCountedBranching f a τ lam * ∏ i, A i (f i)) := by
  intro J g
  let c := 4 * lam ^ (s - 1) / (s.factorial : ℝ)
  let M (e : Fin s → ℕ) := B * c * ∏ i, a ^ (e i) * τ ^ (f i - e i) * A i (f i)
  have hsumJ : ∀ j : J, Summable (fun v : I j.1.val j.2.1 => g ⟨j,v⟩) :=
    fun j => (hlift j.1.val j.2.1 j.2.2).1
  have hg : ∀ v, 0 ≤ g v := fun _ => norm_nonneg _
  have hs := (summable_sigma_of_nonneg hg).2 ⟨hsumJ, Summable.of_finite⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_sigma' hsumJ, tsum_fintype]
  refine (Finset.sum_le_sum (fun (j : J) _ => (hlift j.1.val j.2.1 j.2.2).2)).trans ?_
  change (∑ j : J, M j.1.val) ≤ _
  rw [Fintype.sum_sigma]
  let p (e : Fin s → ℕ) := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
    ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)
  let N := ∏ i, A i (f i)
  have hM (e : D) : 0 ≤ M e.val := by
    unfold M c
    apply mul_nonneg (mul_nonneg hB (by positivity))
    exact Finset.prod_nonneg (fun i _ => mul_nonneg (by positivity) (hA i (f i)))
  have hp (e : D) :
      (∑ j : Σ E : JetKernelOneStepSelections f e.val,
        JetKernelOneStepWickHistories (b e.val E) (w e.val E), M e.val) ≤ B * c * (p e.val * N) := by
    have hj := Fintype.sum_sigma (fun _j : Σ E : JetKernelOneStepSelections f e.val,
      JetKernelOneStepWickHistories (b e.val E) (w e.val E) => M e.val)
    rw [hj]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
      ← Finset.sum_mul]
    have hcount := jetKernelOneStep_selected_histories_count f e.val (q e.val)
      (b e.val) (w e.val) (hcap e.val e.property)
    apply (mul_le_mul_of_nonneg_right hcount (hM e)).trans_eq
    have hprod :
        (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) =
        (∏ i, ((f i).choose (e.val i) : ℝ)) * (∏ i, a ^ (e.val i) * τ ^ (f i - e.val i)) := by
      simp only [mul_assoc, Finset.prod_mul_distrib]
    have hM' : M e.val = B * c * ((∏ i, a ^ (e.val i) * τ ^ (f i - e.val i)) * N) := by
      simp only [M, N, Finset.prod_mul_distrib]
    rw [hM']
    unfold p
    rw [hprod]
    ring
  apply (Finset.sum_le_sum (fun e _ => hp e)).trans
  rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.univ_eq_attach, Finset.sum_attach D]
  have hpos (e : Fin s → ℕ) : 0 ≤ p e := by dsimp [p]; positivity
  have hbound := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hD (fun e _ _ => hpos e)
  have hcoeff : 0 ≤ B * c := mul_nonneg hB (by dsimp [c]; positivity)
  have hN : 0 ≤ N := Finset.prod_nonneg (fun i _ => hA i (f i))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbound hN) hcoeff).trans_eq ?_
  change _ = B * ((c * _) * N)
  ring

private theorem shifted_geometric_poly_summable (m : ℕ) {q : ℝ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ)^m * q^k) := by
  by_cases hzero : q = 0
  · rw [hzero]
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    rw [zero_pow (by simpa using hk : k ≠ 0), mul_zero]
  · have h0 : Summable (fun k : ℕ => (k : ℝ)^m * q^k) :=
      summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) m hq
    have hinj : Function.Injective (fun k : ℕ => k + 2) :=
      fun _ _ h => Nat.add_right_cancel h
    have hs : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ)^m * q^(k + 2)) :=
      h0.comp_injective hinj
    apply (hs.mul_right (q^2)⁻¹).congr
    intro k
    change (((k + 2 : ℕ) : ℝ)^m * q^(k + 2)) * (q^2)⁻¹ = _
    rw [pow_add q k 2, mul_assoc (((k + 2 : ℕ) : ℝ)^m), mul_assoc (q^k),
      mul_inv_cancel₀ (pow_ne_zero 2 hzero), mul_one]

private theorem branching_order_summable (m : ℕ) {lam B x : ℝ}
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hx : 0 ≤ x) (hsmall : lam * x < 2) :
    Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ)^m * (B *
      (4 / (((k + 2 : ℕ) : ℝ) * (k + 2 - 1 : ℕ)) * lam ^ (k + 2 - 1) *
        (1 / 2 : ℝ) ^ (k + 2) * x ^ (k + 2)))) := by
  have ht : ‖lam * x / 2‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_lt_one (by norm_num)]
    exact hsmall
  apply ((shifted_geometric_poly_summable m ht).mul_left (B * lam * x^2)).of_nonneg_of_le
    (fun _ => by positivity)
  intro k
  have hden : 1 ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 - 1 : ℕ) : ℝ)) := by
    have h₁ : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
    have h₂ : (1 : ℝ) ≤ (((k + 2 - 1 : ℕ) : ℝ)) :=
      by exact_mod_cast (by omega : 1 ≤ k + 2 - 1)
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  have hcoef : 4 / (((k + 2 : ℕ) : ℝ) * (((k + 2 - 1 : ℕ) : ℝ))) ≤ 4 :=
    div_le_self (by norm_num) hden
  calc
    _ ≤ ((k + 2 : ℕ) : ℝ)^m *
        (B * (4 * lam ^ (k + 2 - 1) * (1 / 2 : ℝ) ^ (k + 2) * x ^ (k + 2))) := by
      gcongr
    _ = (B * lam * x^2) * (((k + 2 : ℕ) : ℝ)^m * (lam * x / 2)^k) := by
      have hratio : (lam * x / 2)^k = lam^k * x^k / 2^k := by rw [div_pow, mul_pow]
      have hhalf : (1 / 2 : ℝ)^k = (2^k)⁻¹ := by rw [div_pow, one_pow, one_div]
      rw [show k + 2 - 1 = k + 1 by omega, pow_succ lam, pow_add (1 / 2 : ℝ) k 2,
        pow_add x k 2, hratio, hhalf, div_eq_mul_inv]
      ring

private theorem counted_degree_mass {s : ℕ} (hs : 2 ≤ s)
    {I : (Fin s → ℕ) → Type*} (row : (f : Fin s → ℕ) → I f → ℂ)
    (a τ lam B x : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hB : 0 ≤ B) (hreserve : a + 4 * τ ≤ 1)
    (A : Fin s → ℕ → ℝ) (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i))
    (hAx : ∀ i, (∑' f, A i f) ≤ x)
    (hlift : ∀ f, Summable (fun u => ‖row f u‖) ∧
      (∑' u, ‖row f u‖) ≤ B *
        (jetKernelOneStepCountedBranching f a τ lam * ∏ i, A i (f i))) :
    Summable (fun v : Σ f, I f => ‖row v.1 v.2‖) ∧
      (∑' v : Σ f, I f, ‖row v.1 v.2‖) ≤
        B * (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ)^s * x^s) := by
  obtain ⟨hsum, hle⟩ := jetKernelOneStep_counted_branching_norm hs a τ lam ha hτ hlam hreserve
    A hA hAs
  let g (f : Fin s → ℕ) := B * (jetKernelOneStepCountedBranching f a τ lam * ∏ i, A i (f i))
  have hg : Summable g := hsum.mul_left B
  have houter : Summable (fun f => ∑' u, ‖row f u‖) :=
    hg.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun f => (hlift f).2)
  have hf : ∀ f, Summable (fun u => ‖row f u‖) := fun f => (hlift f).1
  have H : Summable (fun v : Σ f, I f => ‖row v.1 v.2‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2 ⟨hf, houter⟩
  refine ⟨H, ?_⟩
  rw [H.tsum_sigma' hf]
  refine (houter.tsum_le_tsum (fun f => (hlift f).2) hg).trans ?_
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ hB
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => tsum_nonneg (hA i)) (fun i _ => hAx i)

private theorem hasSum_connectedOrders {O : ℕ → Type*} [∀ k, Fintype (O k)]
    {D : (k : ℕ) → O k → Type*} {I : (k : ℕ) → (o : O k) → D k o → Type*}
    (F : (k : ℕ) → (o : O k) → (f : D k o) → I k o f → ℂ)
    (hs : Summable (fun v : Σ k, Σ o, Σ f, I k o f => F v.1 v.2.1 v.2.2.1 v.2.2.2)) :
    HasSum (fun v : Σ k, Σ o, Σ f, I k o f => F v.1 v.2.1 v.2.2.1 v.2.2.2)
      (∑' k, ∑ o : O k, ∑' f, ∑' u, F k o f u) := by
  let G (k : ℕ) (v : Σ o, Σ f, I k o f) := F k v.1 v.2.1 v.2.2
  have hG (k : ℕ) : Summable (G k) := hs.sigma_factor k
  have hs' : HasSum (fun v : Σ k, Σ o, Σ f, I k o f => G v.1 v.2)
      (∑' k, ∑' v, G k v) := (hs.tsum_sigma' hG) ▸ hs.hasSum
  suffices h : (∑' k, ∑' v, G k v) = ∑' k, ∑ o : O k, ∑' f, ∑' u, F k o f u from h ▸ hs'
  apply tsum_congr
  intro k
  rw [(hG k).tsum_sigma' (fun o => (hG k).sigma_factor o), tsum_fintype]
  apply Finset.sum_congr rfl
  intro o _
  exact ((hG k).sigma_factor o).tsum_sigma' (fun f => ((hG k).sigma_factor o).sigma_factor f)

/-- A fixed source order multiplies the ordinary branching count by
at most the number of maps from the ordered source slots to children.
A strict geometric margin pays this polynomial in the connected
order, without any dependence on the image-fibre cardinalities.
The unary order is supplied separately by the self-contraction bound. -/
theorem shellMarkedBranching_jointly_summable_of_countedMass {m : ℕ}
    (I : (s : ℕ) → (Fin m → Fin s) → (Fin s → ℕ) → Type*)
    (row : (s : ℕ) → (owner : Fin m → Fin s) → (f : Fin s → ℕ) → I s owner f → ℂ)
    (a τ lam B x : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hB : 0 ≤ B) (hx : 0 ≤ x) (hsmall : lam * x < 2) (hreserve : a + 4 * τ ≤ 1)
    (A : (s : ℕ) → (Fin m → Fin s) → Fin s → ℕ → ℝ)
    (hA : ∀ s owner i f, 0 ≤ A s owner i f)
    (hAs : ∀ s owner i, Summable (A s owner i))
    (hAx : ∀ s owner i, (∑' f, A s owner i f) ≤ x)
    (hlift : ∀ s, 2 ≤ s → ∀ owner f,
      Summable (fun u => ‖row s owner f u‖) ∧
      (∑' u, ‖row s owner f u‖) ≤ B *
        (jetKernelOneStepCountedBranching f a τ lam * ∏ i, A s owner i (f i))) :
    let J := Σ k : ℕ, Σ owner : Fin m → Fin (k + 2), Σ f : Fin (k + 2) → ℕ, I (k + 2) owner f
    let q (v : J) := (sourceAllocationFactor v.2.1 : ℂ) * row (v.1 + 2) v.2.1 v.2.2.1 v.2.2.2
    Summable (fun v => ‖q v‖) ∧
      (∑' v, ‖q v‖) ≤ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ)^m * (B *
        (4 / (((k + 2 : ℕ) : ℝ) * (k + 2 - 1 : ℕ)) * lam ^ (k + 2 - 1) *
          (1 / 2 : ℝ) ^ (k + 2) * x ^ (k + 2))) ∧
      HasSum q (∑' k : ℕ, ∑ owner : Fin m → Fin (k + 2), ∑' f, ∑' u,
        (sourceAllocationFactor owner : ℂ) * row (k + 2) owner f u) := by
  intro J q
  let c k := (k + 2 : ℕ)
  let b (s : ℕ) := 4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s
  let F (k : ℕ) (owner : Fin m → Fin (c k)) (f : Fin (c k) → ℕ) (u : I (c k) owner f) :=
    (sourceAllocationFactor owner : ℂ) * row (c k) owner f u
  have hnorm k owner f u : ‖F k owner f u‖ =
      sourceAllocationFactor owner * ‖row (c k) owner f u‖ := by
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sourceAllocationFactor_le_one owner).1]
  have hu k owner f : Summable (fun u => ‖F k owner f u‖) ∧
      (∑' u, ‖F k owner f u‖) ≤ B *
        (jetKernelOneStepCountedBranching f a τ lam * ∏ i, A (c k) owner i (f i)) := by
    obtain ⟨hs, hbound⟩ := hlift (c k) (by dsimp [c]; omega) owner f
    simp_rw [hnorm]
    refine ⟨hs.mul_left _, ?_⟩
    rw [tsum_mul_left]
    exact (mul_le_of_le_one_left (tsum_nonneg fun _ => norm_nonneg _)
      (sourceAllocationFactor_le_one owner).2).trans hbound
  have hf k owner :
      Summable (fun v : Σ f, I (c k) owner f => ‖F k owner v.1 v.2‖) ∧
      (∑' v : Σ f, I (c k) owner f, ‖F k owner v.1 v.2‖) ≤ B * (b (c k) * x ^ (c k)) := by
    exact counted_degree_mass (by dsimp [c]; omega) (F k owner) a τ lam B x ha hτ hlam hB hreserve
      (A (c k) owner) (hA _ _) (hAs _ _) (hAx _ _) (hu k owner)
  let N (k : ℕ) := (c k : ℝ)^m * (B * (b (c k) * x ^ (c k)))
  have hN : Summable N := branching_order_summable m hlam hB hx hsmall
  have hk (k : ℕ) : Summable (fun v : Σ owner : Fin m → Fin (c k), Σ f, I (c k) owner f =>
      ‖F k v.1 v.2.1 v.2.2‖) := (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
        ⟨fun owner => (hf k owner).1, Summable.of_finite⟩
  have hbound (k : ℕ) : (∑' v : Σ owner : Fin m → Fin (c k), Σ f, I (c k) owner f,
      ‖F k v.1 v.2.1 v.2.2‖) ≤ N k := by
    rw [(hk k).tsum_sigma' (fun o => (hf k o).1), tsum_fintype]
    refine (Finset.sum_le_sum (fun o _ => (hf k o).2)).trans_eq ?_
    simp [N, Finset.sum_const, Nat.cast_pow, nsmul_eq_mul]
  have houter := hN.of_nonneg_of_le (fun k => tsum_nonneg (fun _ => norm_nonneg _)) hbound
  have htotal : Summable (fun v : J => ‖q v‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2 ⟨hk, houter⟩
  refine ⟨htotal, ?_, hasSum_connectedOrders F htotal.of_norm⟩
  change (∑' v, ‖q v‖) ≤ ∑' k, N k
  rw [htotal.tsum_sigma' hk]
  exact houter.tsum_le_tsum hbound hN

end TiltedIsing.Impl.RG.Packet3

