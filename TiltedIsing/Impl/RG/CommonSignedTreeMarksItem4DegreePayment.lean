-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ContractEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBranchEnvelope

/-! # Degree payment from the strict Wick counting reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- Reducing both field factors by the same number pays that number
once per original child field. This includes the retained slots as
well as the slots spent on contractions. -/
theorem item4_sineBranchWeight_degree_payment {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (a τ lam q : ℝ) :
    sineBranchWeight d (q * a) (q * τ) lam =
      sineBranchWeight d a τ lam * ∏ i, q ^ (d.degree i + 2) := by
  let w : ℝ := (4 * lam ^ (r - 1) / (r.factorial : ℝ)) *
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i)) : ℝ)
  change w * (∏ i, (q * a) ^ d.retained i * (q * τ) ^ (d.degree i + 2 - d.retained i)) =
    (w * (∏ i, a ^ d.retained i * τ ^ (d.degree i + 2 - d.retained i))) *
      ∏ i, q ^ (d.degree i + 2)
  rw [mul_assoc w]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have he : d.retained i ≤ d.degree i + 2 := by
    rw [← (d.selection i).property]
    exact (d.selection i).val.card_le_univ.trans_eq (Fintype.card_fin _)
  rw [mul_pow, mul_pow]
  calc
    _ = (a ^ d.retained i * τ ^ (d.degree i + 2 - d.retained i)) *
        (q ^ d.retained i * q ^ (d.degree i + 2 - d.retained i)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le he]

/-- The same payment applies to the ordinary datum's disjoint colour
masses. The arity factorial is identical on both sides. -/
theorem item4_countedEnvelope_degree_payment {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (A : Fin r → ℕ → ℝ) (a τ lam q : ℝ) :
    item4CountedEnvelope d A (q * a) (q * τ) lam =
      item4CountedEnvelope d (fun i n => q ^ (n + 2) * A i n) a τ lam := by
  have h (A : Fin r → ℕ → ℝ) (a τ : ℝ) : item4CountedEnvelope d A a τ lam =
      sineBranchWeight d a τ lam *
        ∏ i, item4ColorProfile (d.degree i) (d.color i) * A i (d.degree i) := by
    simp only [item4CountedEnvelope, jetPropagatorMarkDatumEnvelope, sineBranchWeight, mul_assoc]
  rw [h, h, item4_sineBranchWeight_degree_payment, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mul_left_comm _ _ _

/-- Summing a paid degree profile multiplies the total child mass by one
fixed geometric constant, independently of the depth and address type. -/
theorem item4_geometricChildEnvelope_mass {I : Type} (q : ℝ) (hq : 0 ≤ q) (hq₁ : q < 1)
    (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (x : ℝ) (hx : 0 ≤ x)
    (hMass : (∑' i, ENNReal.ofReal (m i)) ≤ ENNReal.ofReal x) :
    let g := ∑' n : ℕ, q ^ (n + 2)
    let A (i : I) (n : ℕ) := q ^ (n + 2) * m i
    0 ≤ g ∧ (∀ i n, 0 ≤ A i n) ∧ (∀ i, Summable (A i)) ∧
      (∑' i, ENNReal.ofReal (∑' n, A i n)) ≤ ENNReal.ofReal (g * x) := by
  intro g A
  have hg : 0 ≤ g := tsum_nonneg (fun _ => pow_nonneg hq _)
  have hs : Summable (fun n : ℕ => q ^ (n + 2)) := by
    simpa only [pow_add] using (summable_geometric_of_lt_one hq hq₁).mul_right (q ^ 2)
  refine ⟨hg, fun i n => mul_nonneg (pow_nonneg hq _) (hm i), fun i => hs.mul_right _, ?_⟩
  simp only [A, tsum_mul_right]
  change (∑' i, ENNReal.ofReal (g * m i)) ≤ _
  simp only [ENNReal.ofReal_mul hg, ENNReal.tsum_mul_left]
  exact mul_le_mul_right hMass _

/-- The positive-shell divisor and Gram reserve can pay a geometric
factor `(24 / 25) ^ f` per complete child degree using the same degree
weight at each shell. -/
theorem item4_positive_counting_degree_margin (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96)
    (b cΓ : ℝ) (hτ : Real.sqrt cΓ / b ≤ 6 / 125) :
    1 / Real.sqrt (2 * ‖ζ‖) ≤ (24 / 25 : ℝ) * (3 / 4) ∧
      (3 / 4 : ℝ) + (Real.sqrt cΓ / b / (24 / 25)) ≤ 4 / 5 ∧
      (3 / 4 : ℝ) + 4 * (Real.sqrt cΓ / b / (24 / 25)) ≤ 1 := by
  have hz' : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hZ : 0 < 2 * ‖ζ‖ := by linarith
  have hS : (25 / 18 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) := by
    apply (Real.le_sqrt (by norm_num) hZ.le).2
    linarith
  refine ⟨(div_le_iff₀ (Real.sqrt_pos.2 hZ)).2 ?_, ?_, ?_⟩
  · nlinarith only [hS]
  · linarith
  · linarith

end TiltedIsing.Impl.RG.Packet3
