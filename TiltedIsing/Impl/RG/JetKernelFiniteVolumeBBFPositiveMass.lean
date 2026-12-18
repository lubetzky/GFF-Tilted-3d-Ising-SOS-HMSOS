-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFCanonicalStep
import Mathlib.Tactic

/-! # Positive selection mass in the quotient BBF count

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. Expose the positive spatial majorant used in the
datum estimate. Winding comparisons use a common choice of line rows
in this majorant.
-/

public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : ℕ} [Nonempty (Fin s)] {f e : Fin s → ℕ} {mass : Fin s → ℝ} {lam : ℝ}

/-- The weighted mass before cancellation of interpolation, tree,
and internal occurrence contributions. -/
noncomputable def JetKernelOneStepNormData.positiveMass
    (D : JetKernelOneStepNormData L X H f e mass lam) (a τ : ℝ) : ℝ :=
  ((4 / (s.factorial : ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)) /
      ∏ i, ((D.datum.words i).length.factorial : ℝ)) *
    ∑' y : {y : Fin (D.q + D.q + D.n) → L × X // (y (Fin.natAdd (D.q + D.q) D.pin)).2 = 0},
      jetKernelOneStepCompleteMajorant D.datum D.covariance D.kernel 1 D.weight y.val

/-- Both comparisons in the original fixed-datum count, with the
positive mass retained as an intermediate term. -/
theorem JetKernelOneStepNormData.positiveMass_bounds
    (D : JetKernelOneStepNormData L X H f e mass lam)
    (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    D.norm a τ ≤ D.positiveMass a τ ∧ D.positiveMass a τ ≤
      (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        (∏ i, a ^ (e i) * τ ^ (f i - e i)) * ∏ i, mass i := by
  have hsp := jetKernelOneStep_complete_spatial_bound D.datum D.covariance D.kernel
    D.translate 1 (by norm_num) D.weight D.weight_nonneg D.pin D.root D.pivot D.pin_eq
    D.childWeight (fun i => (f i).factorial * mass i) D.childWeight_nonneg
    D.input_summable D.input_bound D.row lam hlam D.row_nonneg D.row_summable D.row_bound D.gluing
  have hnorm := jetKernelOneStep_datum_norm_le_complete D.datum D.even D.covariance
    D.left D.right 1 (by norm_num) D.gram D.left_bound D.right_bound D.kernel
    D.weight D.weight_nonneg D.pin
    (4 / (s.factorial : ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)) (by positivity) hsp.1
  refine ⟨hnorm.2, ?_⟩
  unfold JetKernelOneStepNormData.positiveMass
  apply (mul_le_mul_of_nonneg_left hsp.2 (by positivity)).trans_eq
  simp only [one_pow, one_mul, D.capacity, D.lengths, Finset.prod_mul_distrib]
  have hfac : (∏ i, ((f i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  field_simp

/-- Extract the degree reserve from the actual external and integrated
field factors. Enlarging both costs by 5/4 leaves the same datum,
including its factorials, with one 4/5 per input occurrence. -/
theorem finiteVolumeBBF_selection_degree_reserve {r : ℕ}
    (f e : Fin r → ℕ) (he : ∀ i, e i ≤ f i) (a τ : ℝ) :
    (∏ i, a ^ (e i) * τ ^ (f i - e i)) =
      (4 / 5 : ℝ) ^ (∑ i, f i) *
        ∏ i, (5 / 4 * a) ^ (e i) * (5 / 4 * τ) ^ (f i - e i) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hpow : (4 / 5 : ℝ) ^ f i =
      (4 / 5 : ℝ) ^ e i * (4 / 5 : ℝ) ^ (f i - e i) := by
    rw [← pow_add, Nat.add_sub_of_le (he i)]
  have ha : (4 / 5 : ℝ) * (5 / 4 * a) = a := by ring
  have hτ : (4 / 5 : ℝ) * (5 / 4 * τ) = τ := by ring
  calc
    _ = ((4 / 5 : ℝ) * (5 / 4 * a)) ^ e i *
          ((4 / 5 : ℝ) * (5 / 4 * τ)) ^ (f i - e i) := by rw [ha, hτ]
    _ = _ := by rw [hpow]; simp only [mul_pow]; ring

/-- Count the selected defects once the common positive lifted mass
has been bounded by the per-datum coefficient. -/
theorem finiteVolumeBBF_selection_defect_sum_le_of_datum_bounds
    {E : Type*} [SeminormedAddCommGroup E]
    (F : Finset (Fin s → ℕ))
    (hF : F ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (hmass : ∀ i, 0 ≤ mass i)
    (B : (e : {e // e ∈ F}) → JetKernelOneStepSelections f e.val → Type*)
    [∀ e S, Fintype (B e S)]
    (sector : (e : {e // e ∈ F}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → Fin s → ℝ)
    (hpartition : ∀ e S, (∑ b, ∏ i, sector e S b i) ≤ ∏ i, mass i)
    (w a τ : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (wind : (e : {e // e ∈ F}) → (S : JetKernelOneStepSelections f e.val) → B e S → E)
    (hwind : ∀ e S b, ‖wind e S b‖ ≤ w *
      ((4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
        (∏ i, a ^ (e.val i) * τ ^ (f i - e.val i)) * ∏ i, sector e S b i)) :
    (∑ e, ∑ S, ∑ b, ‖wind e S b‖) ≤
      w * (jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i) := by
  let C (e : Fin s → ℕ) := (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
    (∏ i, a ^ (e i) * τ ^ (f i - e i))
  have hcolor (e : {e // e ∈ F}) (S : JetKernelOneStepSelections f e.val) :
      (∑ b, ‖wind e S b‖) ≤ (w * C e.val) * ∏ i, mass i := by
    calc
      _ ≤ ∑ b, (w * C e.val) * ∏ i, sector e S b i := by
        apply Finset.sum_le_sum
        intro b _
        rw [mul_assoc]
        exact hwind e S b
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hpartition e S) (by dsimp [C]; positivity)
  have hsel (e : {e // e ∈ F}) :
      (∑ S, ∑ b, ‖wind e S b‖) ≤
        (w * C e.val) * (∏ i, ((f i).choose (e.val i) : ℝ)) * ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun S _ => hcolor e S)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      jetKernelOneStepSelections_card, Nat.cast_prod]
    ring
  let Q (e : Fin s → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
      ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)
  calc
    _ ≤ ∑ e : {e // e ∈ F}, (w * C e.val) *
        (∏ i, ((f i).choose (e.val i) : ℝ)) * ∏ i, mass i :=
      Finset.sum_le_sum (fun e _ => hsel e)
    _ = (w * (4 * lam ^ (s - 1) / (s.factorial : ℝ))) *
        (∑ e ∈ F, Q e) * ∏ i, mass i := by
      rw [← Finset.sum_coe_sort F, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      dsimp [C, Q]
      simp only [Finset.prod_mul_distrib]
      ring
    _ ≤ _ := by
      unfold jetKernelOneStepCountedBranching
      rw [← mul_assoc w, ← mul_assoc w]
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => hmass i))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hF (fun e _ _ => by dsimp [Q]; positivity)

/-- Sum the positive mass with the branching count after a
common winding factor has been extracted from each selected row. -/
theorem finiteVolumeBBF_selection_defect_sum_le
    {E : Type*} [SeminormedAddCommGroup E]
    (F : Finset (Fin s → ℕ))
    (hF : F ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (hmass : ∀ i, 0 ≤ mass i)
    (B : (e : {e // e ∈ F}) → JetKernelOneStepSelections f e.val → Type*)
    [∀ e S, Fintype (B e S)]
    (sector : (e : {e // e ∈ F}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → Fin s → ℝ)
    (hpartition : ∀ e S, (∑ b, ∏ i, sector e S b i) ≤ ∏ i, mass i)
    (D : (e : {e // e ∈ F}) → (S : JetKernelOneStepSelections f e.val) →
      (b : B e S) → JetKernelOneStepNormData L X H f e.val (sector e S b) lam)
    (w a τ : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (wind : (e : {e // e ∈ F}) → (S : JetKernelOneStepSelections f e.val) → B e S → E)
    (hwind : ∀ e S b, ‖wind e S b‖ ≤ w * (D e S b).positiveMass a τ) :
    (∑ e, ∑ S, ∑ b, ‖wind e S b‖) ≤
      w * (jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i) := by
  exact finiteVolumeBBF_selection_defect_sum_le_of_datum_bounds F hF hmass B sector hpartition
    w a τ hw ha hτ hlam wind (fun e S b =>
      (hwind e S b).trans (mul_le_mul_of_nonneg_left
        ((D e S b).positiveMass_bounds a τ ha hτ hlam).2 hw))

private theorem windingDegreeSum_le
    {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (wind : (Fin (k + 2) → ℕ) → E) (mass : Fin (k + 2) → ℕ → ℝ)
    (w a τ lam R : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (hsmall : lam * R ≤ 1) (hreserve : a + 4 * τ ≤ 1)
    (hmass : ∀ i d, 0 ≤ mass i d) (hsum : ∀ i, Summable (mass i))
    (hbound : ∀ i, (∑' d, mass i d) ≤ R)
    (hwind : ∀ d, ‖wind d‖ ≤
      w * (jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam * ∏ i, mass i (d i))) :
    Summable (fun d => ‖wind d‖) ∧
      (∑' d, ‖wind d‖) ≤ w * (lam * R ^ 2 * (1 / 2 : ℝ) ^ k) := by
  let C := 4 / (((k : ℝ) + 2) * ((k : ℝ) + 1)) * lam ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 2)
  let f (d : Fin (k + 2) → ℕ) := ∏ i, mass i (d i)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdegree (d : Fin (k + 2) → ℕ) :
      jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam ≤ C := by
    have hh := jetKernelOneStep_counted_branching_reserve (fun i => d i + 2)
      (by omega) a τ lam ha hτ hlam hreserve
    have hsub : k + 2 - 1 = k + 1 := by omega
    simpa only [C, jetKernelOneStepCountedBranching, hsub, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using hh
  have hprod : Summable f ∧ (∑' d, f d) ≤ ∏ _ : Fin (k + 2), R :=
    jetKernelOneStep_dependent_product_rows mass (fun _ => R) hmass hsum hbound
  have hpoint (d : Fin (k + 2) → ℕ) : ‖wind d‖ ≤ (w * C) * f d := by
    rw [mul_assoc]
    exact (hwind d).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hdegree d) (Finset.prod_nonneg (fun i _ => hmass i _))) hw)
  have hmajor : Summable (fun d => (w * C) * f d) := hprod.1.mul_left (w * C)
  have habs : Summable (fun d => ‖wind d‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨habs, ?_⟩
  calc
    _ ≤ ∑' d, (w * C) * f d := habs.tsum_le_tsum hpoint hmajor
    _ ≤ (w * C) * ∏ _ : Fin (k + 2), R := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hprod.2 (mul_nonneg hw hC)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc,
        show C * R ^ (k + 2) = jetKernelOneStepMajorant k lam R by
          rw [jetKernelOneStepMajorant_eq]]
      exact mul_le_mul_of_nonneg_left
        (jetKernelOneStepMajorant_le k lam R hlam hR hsmall).2 hw

/-- Once the selection count has supplied the fixed-degree defects,
sum the degrees and all branching orders. The same multiplier is
carried through each sum. The one-input carry and same-vertex terms
are included through their linear bound. -/
theorem finiteVolumeBBF_complete_defect_le_of_degree_count
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (linear : E) (wind : (k : ℕ) → (Fin (k + 2) → ℕ) → E)
    (mass : (k : ℕ) → Fin (k + 2) → ℕ → ℝ)
    (w a τ lam R : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (hτ : 0 ≤ τ)
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (hsmall : lam * R ≤ 1) (hreserve : a + 4 * τ ≤ 1)
    (hmass : ∀ k i d, 0 ≤ mass k i d)
    (hsum : ∀ k i, Summable (mass k i))
    (hbound : ∀ k i, (∑' d, mass k i d) ≤ R)
    (hlinear : ‖linear‖ ≤ w * (4 * R))
    (hwind : ∀ k d, ‖wind k d‖ ≤
      w * (jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam * ∏ i, mass k i (d i))) :
    (∀ k, Summable (fun d => ‖wind k d‖)) ∧
      Summable (fun k => ∑' d, ‖wind k d‖) ∧
      ‖linear + ∑' k, ∑' d, wind k d‖ ≤ w * (4 * R + 2 * lam * R ^ 2) := by
  have hdegree (k : ℕ) := windingDegreeSum_le (wind k) (mass k) w a τ lam R
    hw ha hτ hlam hR hsmall hreserve (hmass k) (hsum k) (hbound k) (hwind k)
  have habs (k : ℕ) := (hdegree k).1
  have hsum_le (k : ℕ) := (hdegree k).2
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (w * (lam * R ^ 2))
  have hg' : Summable (fun k => w * (lam * R ^ 2 * (1 / 2 : ℝ) ^ k)) := by
    simpa only [mul_assoc] using hg
  have houter := hg'.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) hsum_le
  have hnorm (k : ℕ) := norm_tsum_le_tsum_norm (habs k)
  have houterNorm := houter.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have hgeo : (∑' k, w * (lam * R ^ 2 * (1 / 2 : ℝ) ^ k)) = w * (2 * lam * R ^ 2) := by
    simp_rw [← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)]
    ring
  have hbranch : ‖∑' k, ∑' d, wind k d‖ ≤ w * (2 * lam * R ^ 2) :=
    (norm_tsum_le_tsum_norm houterNorm).trans
      ((houterNorm.tsum_le_tsum hnorm houter).trans
        ((houter.tsum_le_tsum hsum_le hg').trans_eq hgeo))
  exact ⟨habs, houter, (norm_add_le _ _).trans
    ((add_le_add hlinear hbranch).trans_eq (by ring))⟩

end TiltedIsing.Impl.RG
