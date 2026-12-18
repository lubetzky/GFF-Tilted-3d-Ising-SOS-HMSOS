-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBlockCount
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Tactic

/-! # Removing the shell scales from the counted tree majorant -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

private theorem assignedCapacity_ge_edges {b : ℕ} [Nonempty (Fin b)]
    (c : Fin b → ℕ) (A : JetKernelOneStepAssignedWickTrees c) :
    2 * (b-1) ≤ ∑ i, c i := by
  classical
  let S := A.1.val
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin b) => e.1.1) (fun e => e.1.2) S
  letI : DecidableRel G.Adj := Classical.decRel _
  have hn : S.card = b-1 := by
    have hc := wickSpanningTrees_card A.1.property
    change S.card + 1 = Fintype.card (Fin b) at hc
    rw [Fintype.card_fin] at hc
    omega
  have hG : G.edgeFinset.card = b-1 := by
    unfold G
    rw [forestEdgeSetGraph_edgeFinset, Finset.card_image_of_injective _ forestPair_endpoints_injective, hn]
  rw [← hG, ← G.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_le_sum fun i _ => by
    exact Fin.le_of_embedding (A.2 i)

/-- Shell line and residual determinant masses give the usual
ratio per tree edge and one square-root Gram bound per contraction.
An impossible tree contributes zero by its empty assignment set. -/
theorem referenceUV_torusShell_assignmentWeight_le
    {b : ℕ} [Nonempty (Fin b)] (c : Fin b → ℕ)
    (Γ μ : ℝ) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ) :
    let H := (Nat.card (JetKernelOneStepAssignedWickTrees c) : ℝ≥0∞)
    H * ENNReal.ofReal μ^(b-1) * ENNReal.ofReal (Γ^((∑ i, c i)/2 - (b-1))) ≤
      H * ENNReal.ofReal ((μ/Γ)^(b-1) * (Real.sqrt Γ)^(∑ i, c i)) := by
  intro H
  classical
  by_cases hA : Nonempty (JetKernelOneStepAssignedWickTrees c)
  · obtain ⟨A⟩ := hA
    have hc := assignedCapacity_ge_edges c A
    have hΓpos : 0 < Γ := by linarith
    let k := (∑ i, c i)/2
    have hk : b-1 ≤ k := by dsimp [k]; omega
    have hp : Γ ^ (k - (b-1)) * Γ^(b-1) = Γ^k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hfactor : μ^(b-1) * Γ^(k-(b-1)) = (μ/Γ)^(b-1) * Γ^k := by
      rw [div_pow, ← hp]
      field_simp
    have hsqrt : 1 ≤ Real.sqrt Γ := by simpa using Real.sqrt_le_sqrt hΓ
    have hpow : Γ^k ≤ (Real.sqrt Γ)^(∑ i, c i) := by
      calc
        Γ^k = (Real.sqrt Γ)^(2*k) := by rw [pow_mul, Real.sq_sqrt hΓpos.le]
        _ ≤ _ := pow_le_pow_right₀ hsqrt (by
          change 2 * ((∑ i, c i)/2) ≤ ∑ i, c i
          omega)
    rw [← ENNReal.ofReal_pow hμ, mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hμ _)]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    rw [show (∑ i, c i)/2 = k from rfl, hfactor]
    exact mul_le_mul_of_nonneg_left hpow (pow_nonneg (div_nonneg hμ hΓpos.le) _)
  · haveI : IsEmpty (JetKernelOneStepAssignedWickTrees c) := not_nonempty_iff.mp hA
    simp [H, Nat.card_of_isEmpty]

private theorem sum_subset_binomial {R : Type*} [CommSemiring R] (a b : R) (n : ℕ) :
    (∑ S : Finset (Fin n), a^S.card * b^(n-S.card)) = (a+b)^n := by
  classical
  rw [← Finset.powerset_univ]
  rw [Finset.sum_powerset_apply_card (fun k => a^k * b^(n-k)), add_pow]
  simp [nsmul_eq_mul, mul_comm]

/-- The elementary counting reserve allows a factor four per occupied
vertex, which will absorb the two absolute input families in the
cutoff difference. -/
theorem referenceUV_wickTree_assignments_four_vertex_reserve
    {b : ℕ} (c : Fin b → ℕ) (hb : 2 ≤ b) :
    4^b * Nat.card (JetKernelOneStepAssignedWickTrees c) ≤
      (b-2).factorial * ∏ i, 4^(c i) := by
  have hp (n : ℕ) : n+1 ≤ 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      omega
  have hc (n : ℕ) : 4 * (n*2^(n-1)) ≤ 4^n := by
    cases n with
    | zero => norm_num
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ]
      calc
        _ ≤ 4 * (2^n * 2^n) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (hp n))
        _ = _ := by
          rw [← mul_pow]
          ring
  have hd : Nat.card (JetKernelOneStepAssignedWickTrees c) ≤
      (b-2).factorial * ∏ i, c i*2^(c i-1) :=
    (jetKernelOneStep_assignedWickTrees_card_le_degree_sum c hb).trans
      (jetKernelOneStep_wickTree_assignment_degree_sum c hb)
  calc
    _ ≤ 4^b * ((b-2).factorial * ∏ i, c i*2^(c i-1)) := Nat.mul_le_mul_left _ hd
    _ = (b-2).factorial * ∏ i : Fin b, 4 * (c i*2^(c i-1)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.prod_le_prod' (fun i _ => hc (c i)))

private theorem retainedSelectionReserve_of_count
    {b : ℕ} (hb : 2 ≤ b) (F : Fin b → ℕ)
    (B Γ μ a A : ℝ) (hB : 0 < B)
    (hcountB : ∀ c : Fin b → ℕ, B^b * (Nat.card (JetKernelOneStepAssignedWickTrees c) : ℝ) ≤
      ((b-2).factorial : ℝ) * ∏ i, (4 : ℝ)^c i) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt Γ ≤ A) :
    (∑ s : (∀ i, Finset (Fin (F i))),
      ENNReal.ofReal (a^(∑ i, (s i).card)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => F i - (s i).card)) : ℝ≥0∞) *
          (ENNReal.ofReal μ)^(b-1) *
            ENNReal.ofReal (Γ^((∑ i, (F i - (s i).card))/2 - (b-1))))) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / B^b * (μ/Γ)^(b-1) * A^(∑ i, F i)) := by
  classical
  haveI : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  let K := (b-2).factorial / B^b * (μ/Γ)^(b-1)
  let p := ENNReal.ofReal a
  let q := ENNReal.ofReal (4*Real.sqrt Γ)
  have hΓ₀ : 0 ≤ Γ := by linarith
  have hK : 0 ≤ K := by unfold K; positivity
  have ht (s : ∀ i, Finset (Fin (F i))) :
      ENNReal.ofReal (a^(∑ i, (s i).card)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => F i - (s i).card)) : ℝ≥0∞) *
          (ENNReal.ofReal μ)^(b-1) * ENNReal.ofReal (Γ^((∑ i, (F i - (s i).card))/2 - (b-1)))) ≤
        ENNReal.ofReal K * ∏ i, p^(s i).card * q^(F i - (s i).card) := by
    let c := fun i => F i - (s i).card
    let N := Nat.card (JetKernelOneStepAssignedWickTrees c)
    have hcount : (N : ℝ) ≤ ((b-2).factorial : ℝ) / B^b * ∏ i, (4 : ℝ)^c i := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hB _)]
      simpa only [mul_comm (N : ℝ)] using hcountB c
    have hn : 0 ≤ (N : ℝ) := by positivity
    have hμΓ : 0 ≤ μ/Γ := div_nonneg hμ hΓ₀
    have hS := referenceUV_torusShell_assignmentWeight_le c Γ μ hΓ hμ
    refine (mul_le_mul' le_rfl hS).trans ?_
    change ENNReal.ofReal (a^(∑ i, (s i).card)) * ((N : ℝ≥0∞) *
        ENNReal.ofReal ((μ/Γ)^(b-1) * (Real.sqrt Γ)^(∑ i, c i))) ≤ _
    have hd : ENNReal.ofReal (N : ℝ) = (N : ℝ≥0∞) := ENNReal.ofReal_natCast _
    rw [← hd, ← ENNReal.ofReal_mul hn, ← ENNReal.ofReal_mul (pow_nonneg ha _)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcount (by positivity)) (by positivity))).trans_eq ?_
    simp only [p, q, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_pow
      (show 0 ≤ 4*Real.sqrt Γ by positivity)]
    simp_rw [← ENNReal.ofReal_mul (pow_nonneg ha _)]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), ← ENNReal.ofReal_mul hK]
    apply congrArg ENNReal.ofReal
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, mul_pow]
    unfold K c
    ring
  calc
    _ ≤ ∑ s : (∀ i, Finset (Fin (F i))), ENNReal.ofReal K *
        ∏ i, p^(s i).card * q^(F i - (s i).card) := Finset.sum_le_sum fun s _ => ht s
    _ = ENNReal.ofReal K * (p+q)^(∑ i, F i) := by
      have hp := Fintype.prod_sum (fun i (s : Finset (Fin (F i))) =>
        p^s.card * q^(F i - s.card))
      rw [← Finset.mul_sum, ← hp]
      simp_rw [sum_subset_binomial]
      rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ENNReal.ofReal (K * A^(∑ i,F i)) := by
      change ENNReal.ofReal K * (ENNReal.ofReal a + ENNReal.ofReal (4*Real.sqrt Γ))^(∑ i, F i) ≤ _
      rw [← ENNReal.ofReal_add ha (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hreserve _) hK)

/-- The total fixed-degree remainder pays one scale reserve per
contracted field and the tree factor before the block factorial.
All retained subsets have already been summed. -/
theorem referenceUV_torusShell_retainedSelectionReserve
    {b : ℕ} (hb : 2 ≤ b) (F : Fin b → ℕ)
    (Γ μ a A : ℝ) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt Γ ≤ A) :
    (∑ s : (∀ i, Finset (Fin (F i))),
      ENNReal.ofReal (a^(∑ i, (s i).card)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => F i - (s i).card)) : ℝ≥0∞) *
          (ENNReal.ofReal μ)^(b-1) *
            ENNReal.ofReal (Γ^((∑ i, (F i - (s i).card))/2 - (b-1))))) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1) * A^(∑ i, F i)) :=
  retainedSelectionReserve_of_count hb F 2 Γ μ a A (by norm_num) (fun c => by
    exact_mod_cast jetKernelOneStep_wickTree_assignments_four_reserve c hb) hΓ hμ ha hreserve

/-- The retained-field reserve with the sharper tree count. -/
theorem referenceUV_torusShell_retainedSelectionReserve_sharp
    {b : ℕ} (hb : 2 ≤ b) (F : Fin b → ℕ)
    (Γ μ a A : ℝ) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt Γ ≤ A) :
    (∑ s : (∀ i, Finset (Fin (F i))),
      ENNReal.ofReal (a^(∑ i, (s i).card)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => F i - (s i).card)) : ℝ≥0∞) *
          (ENNReal.ofReal μ)^(b-1) *
            ENNReal.ofReal (Γ^((∑ i, (F i - (s i).card))/2 - (b-1))))) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1) * A^(∑ i, F i)) :=
  retainedSelectionReserve_of_count hb F 4 Γ μ a A (by norm_num) (fun c => by
    exact_mod_cast referenceUV_wickTree_assignments_four_vertex_reserve c hb) hΓ hμ ha hreserve

private theorem retainedSubsetBudget_sum_degree_le_of_total
    {b : ℕ} (F : Fin b → ℕ) (E : Finset ℕ) (Γ μ a : ℝ) (M : ℝ≥0∞)
    (hB : (∑ s : (∀ i, Finset (Fin (F i))),
      ENNReal.ofReal (a^(∑ i, (s i).card)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i => F i - (s i).card)) : ℝ≥0∞) *
          (ENNReal.ofReal μ)^(b-1) *
            ENNReal.ofReal (Γ^((∑ i, (F i - (s i).card))/2 - (b-1))))) ≤ M) :
    (∑ t ∈ E, ENNReal.ofReal (a^t) * referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal μ)) ≤
      M := by
  classical
  let U := (∀ i, Finset (Fin (F i)))
  let d (s : U) := ∑ i, (s i).card
  let C (s : U) := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => F i - (s i).card)) : ℝ≥0∞) *
    (ENNReal.ofReal μ)^(b-1) * ENNReal.ofReal (Γ^((∑ i, (F i - (s i).card))/2 - (b-1)))
  have he (t : ℕ) : referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal μ) =
      ∑ s : U, if d s = t then C s else 0 := by
    unfold referenceUV_torusRetainedSubsetBudget
    rw [Finset.sum_filter]
  simp_rw [he, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine le_trans ?_ hB
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases h : d s ∈ E <;> simp [Finset.sum_ite_eq, h, d, C]

/-- The same branching reserve bounds any selected set of outgoing
degrees. In particular the vacuum degree or the carry can be excluded
before transferring the estimate to the shell norm. -/
theorem referenceUV_torusRetainedSubsetBudget_sum_degree_le
    {b : ℕ} (hb : 2 ≤ b) (F : Fin b → ℕ) (E : Finset ℕ)
    (Γ μ a A : ℝ) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt Γ ≤ A) :
    (∑ t ∈ E, ENNReal.ofReal (a^t) * referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal μ)) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1) * A^(∑ i, F i)) :=
  retainedSubsetBudget_sum_degree_le_of_total F E Γ μ a _
    (referenceUV_torusShell_retainedSelectionReserve hb F Γ μ a A hΓ hμ ha hreserve)

/-- The sharper branching reserve also restricts to selected output degrees. -/
theorem referenceUV_torusRetainedSubsetBudget_sum_degree_le_sharp
    {b : ℕ} (hb : 2 ≤ b) (F : Fin b → ℕ) (E : Finset ℕ)
    (Γ μ a A : ℝ) (hΓ : 1 ≤ Γ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt Γ ≤ A) :
    (∑ t ∈ E, ENNReal.ofReal (a^t) * referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal μ)) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1) * A^(∑ i, F i)) :=
  retainedSubsetBudget_sum_degree_le_of_total F E Γ μ a _
    (referenceUV_torusShell_retainedSelectionReserve_sharp hb F Γ μ a A hΓ hμ ha hreserve)

/-- With at least two vertices, a connected tree cannot use a block
having zero contracted capacity. In particular a source-only block
never enters the nonlinear shell estimate. -/
theorem referenceUV_torusRetainedSubsetBudget_zero_of_zero_degree
    {b : ℕ} (hb : 2 ≤ b) (F : Fin b → ℕ) (i : Fin b) (hi : F i = 0)
    (t : ℕ) (Γ : ℝ) (η : ℝ≥0∞) :
    referenceUV_torusRetainedSubsetBudget F t Γ η = 0 := by
  classical
  haveI : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
  haveI : Nontrivial (Fin b) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  unfold referenceUV_torusRetainedSubsetBudget
  apply Finset.sum_eq_zero
  intro s _
  let c := fun j => F j - (s j).card
  have hc : c i = 0 := by simp [c, hi]
  haveI : IsEmpty (JetKernelOneStepAssignedWickTrees c) := by
    refine ⟨fun A => ?_⟩
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin b) => e.1.1)
      (fun e => e.1.2) A.1.val
    letI : DecidableRel G.Adj := Classical.decRel _
    have hpos : 0 < G.degree i :=
      (wickSpanningTrees_isTree A.1.property).connected.preconnected.degree_pos_of_nontrivial i
    have hle : G.degree i ≤ c i := Fin.le_of_embedding (A.2 i)
    omega
  change (Nat.card (JetKernelOneStepAssignedWickTrees c) : ℝ≥0∞) * _ * _ = 0
  simp

end TiltedIsing.Impl.RG
