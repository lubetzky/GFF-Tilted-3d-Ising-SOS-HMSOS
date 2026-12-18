-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ColorPartition
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BranchEnvelopeSum

/-! # Degree envelopes and complete-colour input masses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- One fixed complete-colour profile works for all ordinary kernels. -/
@[expose] noncomputable def item4ColorProfile (n : ℕ) : (Fin (n + 2) → Bool) → ℝ :=
  fun b => ((item4_exists_colorPartition n).choose b).toReal

theorem item4ColorProfile_nonneg (n : ℕ) (b : Fin (n + 2) → Bool) :
    0 ≤ item4ColorProfile n b := ENNReal.toReal_nonneg

private theorem item4_colorProfile_bound (n : ℕ) (b : Fin (n + 2) → Bool) :
    (item4_exists_colorPartition n).choose b ≤ 1 :=
  (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ b)).trans
    (item4_exists_colorPartition n).choose_spec.1

theorem item4ColorProfile_sum_le (n : ℕ) :
    (∑ b, item4ColorProfile n b) ≤ 1 := by
  unfold item4ColorProfile
  rw [← ENNReal.toReal_sum (fun b _ => ((item4_colorProfile_bound n b).trans_lt ENNReal.one_lt_top).ne)]
  exact (ENNReal.toReal_mono (by simp) (item4_exists_colorPartition n).choose_spec.1).trans_eq
    ENNReal.toReal_one

/-- Restrict a product of complete-colour profiles to the actual
canonical selection fibre. -/
theorem item4_colorFiber_product_le {r : ℕ} (d f : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => d i + 2) f)
    (c : (i : Fin r) → (Fin (d i + 2) → Bool) → ℝ)
    (hc : ∀ i b, 0 ≤ c i b) (m : Fin r → ℝ) (hm : ∀ i, (∑ b, c i b) ≤ m i) :
    (∑ b : JetKernelOneStepColorFiber d f S, ∏ i, c i (b.val i)) ≤ ∏ i, m i := by
  let F (b : (i : Fin r) → Fin (d i + 2) → Bool) := ∏ i, c i (b i)
  have hF b : 0 ≤ F b := Finset.prod_nonneg (fun i _ => hc i (b i))
  change (∑ b : JetKernelOneStepColorFiber d f S, F b.val) ≤ _
  calc
    _ ≤ ∑ b, F b := Finset.sum_le_sum_of_injOn Subtype.val
      (fun _ _ _ _ h => Subtype.ext h) (by simp) (fun _ _ => le_rfl) (fun b _ _ => hF b)
    _ = ∏ i, ∑ b, c i b := (Fintype.prod_sum c).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun b _ => hc i b)) (fun i _ => hm i)

/-- Partition the product of the common child degree budgets on each
canonical selection fibre. -/
theorem item4_colorPartition_product {r : ℕ} (d f : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => d i + 2) f)
    (m : Fin r → ℝ) (hm : ∀ i, 0 ≤ m i) :
    (∑ b : JetKernelOneStepColorFiber d f S, ∏ i, item4ColorProfile (d i) (b.val i) * m i) ≤
      ∏ i, m i := by
  apply item4_colorFiber_product_le d f S _
    (fun i b => mul_nonneg (item4ColorProfile_nonneg _ b) (hm i))
  intro i
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (item4ColorProfile_sum_le _) (hm i)).trans_eq (one_mul _)

/-- The colour mass used in the signed Wick bound is controlled by the
same common partition, at the incoming engineering scale. -/
theorem item4_colorInputMass_le_of_degreeEnvelope
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum r)
    (K : Fin r → JetKernel p) {κ b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (i : Fin r) (m : ℝ) (hm₀ : 0 ≤ m)
    (hm : item4JoinedDegreeMass (K i) κ b s (a.degree i) ≤ ENNReal.ofReal m) :
    a.inputMass (fun j => wickJoinedReweight (K j) κ s) κ s
      (fun j => ((b ^ (a.degree j + 2) * Real.sqrt s ^ (a.degree j + 2) : ℝ) : ℂ)) i ≤
      item4ColorProfile (a.degree i) (a.color i) * m := by
  have hpos : 0 < b ^ (a.degree i + 2) * s ^ ((a.degree i + 2 : ℝ) / 2 - 2) :=
    mul_pos (pow_pos hb _) (Real.rpow_pos_of_pos hs _)
  have he : ((wickJoinedReweight (K i) κ s).maskedDegreeNorm κ s (a.degree i)
      (fun α => a.mask i (fun j => α (Fin.cast (a.length i) j)))) =
      ((wickJoinedReweight (K i) κ s).maskedDegreeNorm κ s (a.degree i)
        (jetKernelOneStepWordColorMask (a.color i))) := by
    congr 1
    funext α
    exact propext (a.mask_original i α)
  unfold JetKernelOneStepColorDatum.inputMass
  rw [jetKernelOneStep_input_engineering _ (a.even i) b s hb hs, he,
    (item4_exists_colorPartition (a.degree i)).choose_spec.2]
  simp only [ENNReal.toReal_mul]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (item4ColorProfile_nonneg _ _)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  unfold item4JoinedDegreeMass at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal hm₀] at h
  push_cast at h ⊢
  exact h

/-- A summable per-degree profile at a literal child address supplies the
finite incoming norm used by the primitive Gram estimate. -/
theorem item4_finiteJoined_of_degreeEnvelope
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ b s : ℝ) (hs : 0 ≤ s)
    (m : ℕ → ℝ) (hm₀ : ∀ n, 0 ≤ m n) (hm : Summable m)
    (hK : ∀ n, item4JoinedDegreeMass K κ b s n ≤ ENNReal.ofReal (m n)) :
    wickJoinedNormAt K κ b s ≤ ENNReal.ofReal (∑' n, m n) := by
  rw [← wickJoinedReweight_normAt K κ b s hs, ENNReal.ofReal_tsum_of_nonneg hm₀ hm]
  exact ENNReal.tsum_le_tsum hK

end TiltedIsing.Impl.RG.Packet3
