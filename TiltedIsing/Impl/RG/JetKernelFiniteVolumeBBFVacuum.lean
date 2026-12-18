-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import TiltedIsing.Impl.RG.JetKernelOneStepNormalization
import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition
import Mathlib.Tactic

/-! # The vacuum term and the volume factor in finite quotient sums -/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The sum of a translation-invariant absolute integrand is its
anchored sum times the number of possible origins. The anchor can
be an integrated occurrence. -/
theorem jetBBF_tsum_eq_volume_mul_anchor
    {L X : Type*} [Fintype L] [Fintype X] [AddCommGroup X] {n : ℕ}
    (pin : Fin n) (F : (Fin n → L × X) → ℝ)
    (hF : ∀ z t, F (fun i => ((z i).1, (z i).2 + t)) = F z) :
    (∑' z, F z) =
      (Fintype.card X : ℝ) *
        ∑' z : {z : Fin n → L × X // (z pin).2 = 0}, F z.val := by
  let e : (Fin n → L × X) ≃ X × {z : Fin n → L × X // (z pin).2 = 0} :=
    { toFun := fun z => ((z pin).2, ⟨fun i => ((z i).1, (z i).2 - (z pin).2), by simp⟩)
      invFun := fun v i => ((v.2.val i).1, (v.2.val i).2 + v.1)
      left_inv := by intro z; funext i; simp
      right_inv := by
        rintro ⟨t, z⟩
        apply Prod.ext
        · change (z.val pin).2 + t = t
          rw [z.property, zero_add]
        · apply Subtype.ext
          funext i
          change ((z.val i).1, (z.val i).2 + t - ((z.val pin).2 + t)) = z.val i
          simp [z.property] }
  rw [← e.symm.tsum_eq]
  simp_rw [show ∀ v : X × {z : Fin n → L × X // (z pin).2 = 0},
    F (e.symm v) = F v.2.val from fun v => hF v.2.val v.1]
  rw [(Summable.of_finite (f := fun v : X × {z : Fin n → L × X // (z pin).2 = 0} =>
    F v.2.val)).tsum_prod, tsum_fintype]
  change (∑ _ : X, ∑' z : {z : Fin n → L × X // (z pin).2 = 0}, F z.val) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed vacuum datum is bounded by the same Gram and tree-line
costs as a positive-degree datum. Its complete words are all integrated,
so any root-child pivot can fix the origin. -/
theorem finiteVolumeJetBBF_vacuum_datum_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r q : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ s lam : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hlam : 0 ≤ lam)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (N : Fin (r + 1) → ℝ)
    (hN : ∀ i, (∑' y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
      ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) :
    (s ^ 2)⁻¹ * ‖jetKernelOneStepContraction a g K Fin.elim0 Fin.elim0‖ ≤
      (Fintype.card Q[Γ] : ℝ) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((∏ i, N i) * lam ^ r)) := by
  let V (_ : Fin 0 → JetLeg) (x : Fin 0 → Q[Γ]) :=
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x
  have hV (α x) : 0 ≤ V α x := by dsimp [V, finiteVolumeJetBBFPositionWeight]; positivity
  have hV0 (α x) : V α x = (s ^ 2)⁻¹ := by
    simp [V, finiteVolumeJetBBFPositionWeight, finiteVolumeJetDiameter]
  let W (i : Fin (r + 1)) (y : {y : Fin (a.words i).length → JetLeg × Q[Γ] //
      (y (pivot i)).2 = 0}) :=
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)
  let row := jetBBFParentRow a g (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot
  have hrow h y i : ∑' x, row h y i x ≤ lam := by
    apply (jetBBFParentRow_summable a g ht (finiteVolumeJetBBFLineWeight Γ κ s) s _
      (fun _ _ => Summable.of_finite) hgl root pivot h y i).2.trans_eq
    field_simp
  have hsp := jetKernelOneStep_complete_spatial_bound_at_anchor a g K hK 1 zero_le_one V hV
    root pivot W N (fun _ _ => mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)
    (fun _ => Summable.of_finite) hN row lam hlam
    (fun _ _ _ _ => mul_nonneg (sq_nonneg s) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
    (fun _ _ _ => Summable.of_finite) hrow (by
      intro h y x
      have hh := finiteVolumeJetBBF_scaled_weight_gluing Γ a κ s hκ hs root pivot h y x
      have hp := finiteVolumeJetBBF_parent_rows_product Γ a g ht κ s root pivot h y x
      dsimp only [V, W, row] at *
      refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq ?_
      rw [mul_assoc, mul_comm (finiteVolumeJetBBFHistoryLineWeight Γ a κ s _ _), hp]
      congr 1
      congr 1
      ext v
      simp)
  let F := jetKernelOneStepCompleteMajorant a g K 1 V
  have hF (z : Fin (q + q + 0) → JetLeg × Q[Γ]) (t : Q[Γ]) :
      F (fun j => ((z j).1, (z j).2 + t)) = F z := by
    have hcov : jetKernelOneStepCovariance g
        (fun i : Fin (q + q) => ((z (Fin.castAdd 0 i)).1, (z (Fin.castAdd 0 i)).2 + t)) =
        jetKernelOneStepCovariance g (fun i : Fin (q + q) => z (Fin.castAdd 0 i)) := by
      ext i j
      exact ht _ _ _
    unfold F jetKernelOneStepCompleteMajorant jetKernelOneStepInputProduct
    simp only [hV0, norm_prod, hK, hcov]
  have hFsum := jetBBF_tsum_eq_volume_mul_anchor ((a.words root).get (pivot root)) F hF
  let f (z : Fin (q + q) → JetLeg × Q[Γ]) :=
    jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z Fin.elim0 Fin.elim0) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
  have hz (z : Fin (q + q) → JetLeg × Q[Γ]) :
      jetKernelOneStepOccurrences z (Fin.elim0 : Fin 0 → JetLeg) (Fin.elim0 : Fin 0 → Q[Γ]) = z := by
    funext i
    exact Fin.append_left _ _ i
  have hpoint z : (s ^ 2)⁻¹ * ‖f z‖ ≤ F z := by
    unfold f F jetKernelOneStepCompleteMajorant
    simp only [hz, hV0, norm_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply jetKernelOneStep_cumulant_le_majorant a heven _
      (fun i => A (z (Fin.castAdd q i))) (fun j => B (z (Fin.natAdd q j))) 1 zero_le_one
      (fun i j => hg _ _) (fun i => hA _) (fun j => hB _)
  have hf : Summable (fun z : Fin (q + q) → JetLeg × Q[Γ] => ‖f z‖) := Summable.of_finite
  change (s ^ 2)⁻¹ * ‖∑' z, f z‖ ≤ _
  calc
    _ ≤ (s ^ 2)⁻¹ * ∑' z, ‖f z‖ :=
      mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hf) (by positivity)
    _ ≤ ∑' z, F z := by
      rw [← tsum_mul_left]
      exact (hf.mul_left _).tsum_le_tsum hpoint Summable.of_finite
    _ = _ * (∑' z : {z : Fin (q + q + 0) → JetLeg × Q[Γ] //
        (z ((a.words root).get (pivot root))).2 = 0}, F z.val) := hFsum
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (by simpa only [F, Nat.add_sub_cancel, one_pow, one_mul] using hsp.2) (by positivity)

/-- In a vacuum choice every occurrence of each input belongs to its
integrated capacity. This identifies the labelled tree count in the
vacuum datum bound with the complete input degrees. -/
theorem GaussianOccurrenceFamily.vacuum_capacity_eq_wordLength
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + 0)) (v : V) :
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v} =
      (a.words v).length := by
  let e : Fin q ⊕ Fin q ≃ Fin (q + q + 0) := finSumFinEquiv.trans (finCongr (Nat.add_zero _).symm)
  have he (j : Fin q ⊕ Fin q) :
      e j ∈ a.words v ↔ Sum.elim a.blackVertex a.whiteVertex j = v := by
    rw [firstTreeOccurrence_mem_word_iff]
    cases j <;> rfl
  let E := e.subtypeEquiv (fun j => (he j).symm)
  have hget : Function.Bijective
      (fun i : Fin (a.words v).length =>
        (⟨(a.words v).get i, List.get_mem _ _⟩ : {j // j ∈ a.words v})) := by
    constructor
    · intro i j h
      exact (firstTreeOccurrenceWord_nodup a v).injective_get (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp j.property
      exact ⟨i, Subtype.ext hi⟩
  exact (Nat.card_congr E).trans
    ((Nat.card_congr (Equiv.ofBijective _ hget)).symm.trans (Nat.card_fin _))

/-- The empty retained word needs only the integrated degree reserve.
For two or more vertices the degree count has the same factorial
decay as the full branching envelope. -/
theorem finiteVolumeJetBBF_vacuum_degree_reserve {r : ℕ}
    (f : Fin (r + 1) → ℕ) (hr : 1 ≤ r) (t lam : ℝ)
    (ht : 0 ≤ t) (hlam : 0 ≤ lam) (hreserve : 4 * t ≤ 1) :
    (lam ^ r / ((r + 1).factorial : ℝ)) *
      ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ) * ∏ i, t ^ (f i)) ≤
      (1 / (((r + 1 : ℕ) : ℝ) * r)) * lam ^ r * (1 / 2 : ℝ) ^ (r + 1) := by
  have hr' : 2 ≤ r + 1 := by omega
  have ha := jetKernelOneStep_assignment_real_bound f hr'
  have hbound : (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ) * ∏ i, t ^ (f i) ≤
      (((r + 1 - 2).factorial : ℝ) / 2 ^ (r + 1)) := by
    calc
      _ ≤ (((r + 1 - 2).factorial : ℝ) / 2 ^ (r + 1)) *
          (∏ i, (4 * t) ^ (f i)) := by
        apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq
        simp only [mul_pow, Finset.prod_mul_distrib]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by
        apply Finset.prod_le_one₀
        · intro i _
          positivity
        · intro i _
          exact pow_le_one₀ (by positivity) hreserve)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  rw [div_pow]
  simp only [one_pow]
  have hf := jetKernelOneStep_branching_factorials (r + 1) hr'
  rw [show r + 1 - 1 = r by omega] at hf
  calc
    _ = (((r + 1 - 2).factorial : ℝ) / ((r + 1).factorial : ℝ)) *
        lam ^ r * (1 / 2 ^ (r + 1)) := by ring
    _ = _ := by rw [hf]

end TiltedIsing.Impl.RG
