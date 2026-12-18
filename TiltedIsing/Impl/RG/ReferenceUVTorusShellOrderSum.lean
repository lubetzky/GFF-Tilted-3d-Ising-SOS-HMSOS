-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBlockAllocation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic

/-! # Positive Cauchy summation of the actual joint-order budgets -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

private theorem tsum_pi_product {X : Type*} {b : ℕ} (M : Fin b → X → ℝ≥0∞) :
    (∑' x : Fin b → X, ∏ i, M i (x i)) = ∏ i, ∑' z, M i z := by
  induction b with
  | zero => simp
  | succ b ih =>
    let e := Fin.consEquiv (fun _ : Fin (b+1) => X)
    have he (p : X × (Fin b → X)) :
        (∏ i, M i (e p i)) = M 0 p.1 * ∏ i : Fin b, M i.succ (p.2 i) := by
      rw [Fin.prod_univ_succ]
      rfl
    calc
      _ = ∑' p : X × (Fin b → X), ∏ i, M i (e p i) := (e.tsum_eq _).symm
      _ = ∑' x : X, M 0 x * ∑' y : Fin b → X, ∏ i, M i.succ (y i) := by
        simp_rw [he, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
      _ = _ := by rw [ih, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

private theorem tsum_allocations {X Y Z : Type*} [Fintype Z]
    (R : Finset X) (Q : Finset Y) (c : ℝ≥0∞) (F : X → Y → Z → ℝ≥0∞) :
    (∑' x : R × Q × Z, c * F x.1.val x.2.1.val x.2.2) =
      c * ∑ r ∈ R, ∑ q ∈ Q, ∑ z : Z, F r q z := by
  rw [tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
  apply congrArg (c * ·)
  rw [← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_coe_sort Q (fun q => ∑ z : Z, F x.val q z)

/-- The total positive bare-coupling and source-order budget is the
product of the independent incoming degree masses, even if they differ by block. The finite exterior
carrier in each sector can be enlarged under this nonnegative sum. -/
theorem referenceUV_shellArity_mixedOrderSum_le
    (b : ℕ) (B : ℕ → ℕ → ℕ) (γ ζ : ℝ≥0∞) (M : Fin b → ℕ → ℕ → ℕ → ℝ≥0∞) :
    let R := fun r => (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := fun q => (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    (∑' r, ∑' q, γ^r * ζ^q *
      ∑ e ∈ R r, ∑ s ∈ Q q,
        ∑ f : Fin b → Fin (2*B r q+1), ∏ i, M i (e i) (s i) (f i).val) ≤
      ∏ i, ∑' r, ∑' q, ∑' f, γ^r * ζ^q * M i r q f := by
  classical
  intro R Q
  let C := fun p : ℕ × ℕ => (R p.1 : Type) × (Q p.2 : Type) × (Fin b → Fin (2*B p.1 p.2+1))
  let T := Σ p : ℕ × ℕ, C p
  let e (z : T) (i : Fin b) : ℕ × ℕ × ℕ := (z.2.1.val i, z.2.2.1.val i, (z.2.2.2 i).val)
  let N (i : Fin b) (p : ℕ × ℕ × ℕ) := γ^p.1 * ζ^p.2.1 * M i p.1 p.2.1 p.2.2
  have hsum (z : T) :
      (∑ i, (e z i).1) = z.1.1 ∧ (∑ i, (e z i).2.1) = z.1.2 :=
    ⟨(Finset.mem_filter.mp z.2.1.property).2,(Finset.mem_filter.mp z.2.2.1.property).2⟩
  have he : Function.Injective e := by
    intro x y heq
    have hp : x.1 = y.1 := by
      apply Prod.ext
      · rw [← (hsum x).1, ← (hsum y).1, heq]
      · rw [← (hsum x).2, ← (hsum y).2, heq]
    rcases x with ⟨p,x⟩
    rcases y with ⟨q,y⟩
    dsimp only at hp
    subst q
    congr 1
    apply Prod.ext
    · apply Subtype.ext
      funext i
      exact congrArg Prod.fst (congrFun heq i)
    · apply Prod.ext
      · apply Subtype.ext
        funext i
        exact congrArg (fun x => x.2.1) (congrFun heq i)
      · funext i
        exact Fin.ext (congrArg (fun x => x.2.2) (congrFun heq i))
  have hP (z : T) : (∏ i, N i (e z i)) =
      γ^z.1.1 * ζ^z.1.2 * ∏ i, M i (z.2.1.val i) (z.2.2.1.val i) (z.2.2.2 i).val := by
    unfold N
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, (hsum z).1, (hsum z).2]
  have hcnt : (∑' z : T, ∏ i, N i (e z i)) ≤ ∑' u : Fin b → ℕ × ℕ × ℕ, ∏ i, N i (u i) :=
    ENNReal.tsum_comp_le_tsum_of_injective he (fun u => ∏ i, N i (u i))
  let A (p : ℕ × ℕ) := γ^p.1 * ζ^p.2
  let D (p : ℕ × ℕ) (z : C p) := ∏ i, M i (z.1.val i) (z.2.1.val i) (z.2.2 i).val
  have hsumC (p : ℕ × ℕ) :
      (∑' z : C p, A p * D p z) =
        A p * (∑ e ∈ R p.1, ∑ s ∈ Q p.2,
          ∑ f : Fin b → Fin (2*B p.1 p.2+1), ∏ i, M i (e i) (s i) (f i).val) := by
    exact tsum_allocations (R p.1) (Q p.2) (A p)
      (fun e s (f : Fin b → Fin (2*B p.1 p.2+1)) => ∏ i, M i (e i) (s i) (f i).val)
  calc
    _ = ∑' p : ℕ × ℕ, A p * (∑ e ∈ R p.1, ∑ s ∈ Q p.2,
          ∑ f : Fin b → Fin (2*B p.1 p.2+1), ∏ i, M i (e i) (s i) (f i).val) :=
      ENNReal.tsum_prod'.symm
    _ = ∑' p : ℕ × ℕ, ∑' z : C p, A p * D p z := tsum_congr fun p => (hsumC p).symm
    _ = ∑' z : T, ∏ i, N i (e z i) := by
      calc
        _ = ∑' z : T, A z.1 * D z.1 z.2 := (ENNReal.tsum_sigma (fun p z => A p * D p z)).symm
        _ = _ := tsum_congr fun z => (hP z).symm
    _ ≤ _ := hcnt
    _ = _ := by
      rw [tsum_pi_product]
      simp [N, ENNReal.tsum_prod']

/-- The total positive bare-coupling and source-order budget is the
product of the independent incoming degree masses. The finite exterior
carrier in each sector can be enlarged under this nonnegative sum. -/
theorem referenceUV_shellArity_orderSum_le
    (b : ℕ) (B : ℕ → ℕ → ℕ) (γ ζ : ℝ≥0∞) (M : ℕ → ℕ → ℕ → ℝ≥0∞) :
    let R := fun r => (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := fun q => (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    (∑' r, ∑' q, γ^r * ζ^q *
      ∑ e ∈ R r, ∑ s ∈ Q q,
        ∑ f : Fin b → Fin (2*B r q+1), ∏ i, M (e i) (s i) (f i).val) ≤
      (∑' r, ∑' q, ∑' f, γ^r * ζ^q * M r q f)^b := by
  have h := referenceUV_shellArity_mixedOrderSum_le b B γ ζ (fun _ => M)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

set_option backward.isDefEq.respectTransparency false in
/-- Summing the marked cutoff comparison over all allocated orders
puts the mass of the difference at exactly one input. -/
theorem referenceUV_shellArity_markedOrderSum_le
    (b : ℕ) (B : ℕ → ℕ → ℕ) (γ ζ : ℝ≥0∞)
    (M D : ℕ → ℕ → ℕ → ℝ≥0∞) :
    let R := fun r => (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := fun q => (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    (∑' r, ∑' q, γ^r * ζ^q *
      ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*B r q+1),
        referenceUV_markedAllocationProduct (fun i => M (e i) (s i) (f i).val)
          (fun i => D (e i) (s i) (f i).val)) ≤
      (b : ℝ≥0∞) * ((∑' r, ∑' q, ∑' f, γ^r * ζ^q * D r q f) *
        (∑' r, ∑' q, ∑' f, γ^r * ζ^q * M r q f)^(b-1)) := by
  classical
  intro R Q
  let W (l i : Fin b) (r q f : ℕ) := if i = l then D r q f else M r q f
  let A (r q : ℕ) (l : Fin b) := γ^r * ζ^q *
    ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*B r q+1),
      ∏ i, W l i (e i) (s i) (f i).val
  have hsum (r q : ℕ) : γ^r * ζ^q *
      (∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*B r q+1),
        referenceUV_markedAllocationProduct (fun i => M (e i) (s i) (f i).val)
          (fun i => D (e i) (s i) (f i).val)) = ∑ l, A r q l := by
    unfold A referenceUV_markedAllocationProduct
    simp_rw [Finset.mul_sum]
    let H (e s : Fin b → ℕ) (f : Fin b → Fin (2*B r q+1)) (l : Fin b) :=
      γ^r * ζ^q * ∏ i, W l i (e i) (s i) (f i).val
    change (∑ e ∈ R r, ∑ s ∈ Q q, ∑ f, ∑ l, H e s f l) =
      ∑ l, ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f, H e s f l
    have h₁ (e s : Fin b → ℕ) :
        (∑ f, ∑ l, H e s f l) = ∑ l, ∑ f, H e s f l := Finset.sum_comm
    simp_rw [h₁]
    have h₂ (e : Fin b → ℕ) :
        (∑ s ∈ Q q, ∑ l, ∑ f, H e s f l) = ∑ l, ∑ s ∈ Q q, ∑ f, H e s f l := Finset.sum_comm
    simp_rw [h₂]
    exact Finset.sum_comm
  let total (U : ℕ → ℕ → ℕ → ℝ≥0∞) := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * U r q f
  have hP (l : Fin b) : (∑' r, ∑' q, A r q l) ≤ total D * total M^(b-1) := by
    have h := referenceUV_shellArity_mixedOrderSum_le b B γ ζ (W l)
    change (∑' r, ∑' q, A r q l) ≤ ∏ i, total (W l i) at h
    refine h.trans_eq ?_
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin b)) (fun i => total (W l i)) (Finset.mem_univ l)]
    have hd : W l l = D := by funext r q f; simp [W]
    have hw : (∏ i ∈ (Finset.univ : Finset (Fin b)).erase l, total (W l i)) =
      ∏ _ ∈ (Finset.univ : Finset (Fin b)).erase l, total M := by
      apply Finset.prod_congr rfl
      intro i hi
      have hh : W l i = M := by
        funext r q f
        simp only [W, ite_eq_right (Finset.ne_of_mem_erase hi)]
      rw [hh]
    rw [hd, hw, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
      Finset.card_univ, Fintype.card_fin]
  simp_rw [hsum, show ∀ r q, (∑ l, A r q l) = ∑' l, A r q l from fun _ _ => (tsum_fintype _).symm]
  calc
    _ = ∑' r, ∑' l, ∑' q, A r q l := tsum_congr fun r => ENNReal.tsum_comm
    _ = ∑' l, ∑' r, ∑' q, A r q l := ENNReal.tsum_comm
    _ ≤ ∑ l : Fin b, total D * total M^(b-1) := by
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun l _ => hP l
    _ = _ := by simp [nsmul_eq_mul, total]

end TiltedIsing.Impl.RG
