-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PrescribedScalarMarks
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import Mathlib.Tactic

/-! # Adjacent pure scalars with the first ratio change at the boundary -/

public section

open Finset

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 Packet7R1

private theorem prescribed_eq_prefix (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (j : ℕ) :
    criticalComplexPrescribedScalar D q z j =
      criticalComplexPrefixScalar D j (fun i => q i, fun i => z i) := by
  have h (u : ℕ → ℂ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendComplexPrefix (j := j) (fun i => u i.val) k = u k := by
    simp only [criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  simp only [criticalComplexPrefixScalar, criticalComplexPrescribedScalar]
  rw [criticalComplexCanonicalUnrescaled_congr_prefix D (criticalComplexPureHistory q)
    (JetKernel.zero D.shell.p) true j (fun k hk => (h z k hk).symm)]
  rw [criticalComplexCanonicalUnrescaled_pure_congr_quartics D _ j (fun k hk => (h q k hk).symm)]

/-- Compare successive pure scalar readouts at supplied histories. The
new quartic at coordinate zero and the first changed ratio at coordinate
one are boundary terms, including at depth zero. -/
theorem selectedPrescribedScalar_adjacent_le (support : ℝ) (hsupport : 0 < support) :
    ∃ S r η Q Z : ℝ, 0 < S ∧ 0 < r ∧ 0 < η ∧ 0 < Q ∧ 0 < Z ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ r → ∀ (q z : ℕ → ℂ) (j : ℕ),
            (∀ k ≤ j+1, ‖q k‖ ≤ e) → (∀ k ≤ j+1, ‖z k‖ ≤ η) →
            let D := packet7C3SelectedChart P i
            let σ := decay (3/4)
            ‖criticalComplexPrescribedScalar D q z (j+1) -
              criticalComplexPrescribedScalar D q z j‖ ≤
              Q*e*(σ^(j+1)*‖q 0‖ + ∑ k ∈ range (j+1), σ^(j-k)*‖q (k+1) - q k‖) +
              Z*e^2*(σ^j*‖z 1 - z 0‖ + ∑ k ∈ range j, σ^(j-1-k)*‖z (k+2) - z (k+1)‖) := by
  obtain ⟨S₁,r₁,hS₁,hr₁,HShift⟩ := selectedPrescribedScalar_shift support hsupport
  obtain ⟨S₂,r₂,η,Q,Z,hS₂,hr₂,hη,hQ,hZ,HMarks⟩ := selectedPrescribedScalar_difference support hsupport
  let ε := min (η/2) (1/96)
  refine ⟨min S₁ S₂,min r₁ r₂,ε,Q,Z,lt_min hS₁ hS₂,lt_min hr₁ hr₂,
    lt_min (half_pos hη) (by norm_num),hQ,hZ,?_⟩
  intro W s b P hcap i e he her q z j hq hz D σ
  let p (k : ℕ) := if k = 0 then 0 else q (k-1)
  let v (k : ℕ) := z (k-1)
  have hShift : criticalComplexPrescribedScalar D p v (j+1) =
      criticalComplexPrescribedScalar D q z j :=
    HShift W s b P (hcap.trans (min_le_left ..)) i q z j
      (fun k hk => (hq k (by omega)).trans (her.trans (min_le_left ..)))
      (fun k hk => (hz k (by omega)).trans (min_le_right ..))
  have hnq (f : Fin (j+2) → ℂ) (h : ∀ k, ‖f k‖ ≤ e) : ‖f‖ < 4*e :=
    ((pi_norm_le_iff_of_nonneg he.le).mpr h).trans_lt (by linarith)
  have hnz (f : Fin (j+2) → ℂ) (h : ∀ k, ‖f k‖ ≤ ε) : ‖f‖ < η :=
    ((pi_norm_le_iff_of_nonneg (le_min (by positivity) (by norm_num))).mpr h).trans_lt
      ((min_le_left ..).trans_lt (half_lt_self hη))
  have h := HMarks W s b P (hcap.trans (min_le_right ..)) i e he (her.trans (min_le_right ..)) (j+1)
    (fun k => p k) (fun k => v k) (fun k => q k) (fun k => z k)
    (hnq _ fun k => by
      have hk := k.isLt
      dsimp only [p]
      split_ifs
      · simpa only [norm_zero] using he.le
      · exact hq _ (by omega))
    (hnq _ fun k => hq _ (by have := k.isLt; omega))
    (hnz _ fun k => hz _ (by have := k.isLt; omega))
    (hnz _ fun k => hz _ (by have := k.isLt; omega))
  dsimp only at h
  rw [← prescribed_eq_prefix D q z, ← prescribed_eq_prefix D p v, hShift] at h
  refine h.trans_eq ?_
  have hm (k : ℕ) : memory (3/4) (j+1) k = σ^(j+1-k) := by
    unfold memory σ decay
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [hm, mul_add, sum_add_distrib]
  have hFirst :
      (∑ k : Fin (j+2), σ^(j+1-(k : ℕ)) * (Q * e * ‖q k - p k‖)) =
        Q*e * (σ^(j+1)*‖q 0‖ + ∑ k ∈ range (j+1), σ^(j-k)*‖q (k+1) - q k‖) := by
    rw [Fin.sum_univ_succ, mul_add, mul_sum, ← Fin.sum_univ_eq_sum_range]
    simp only [Fin.val_zero, Nat.sub_zero, p, ite_eq_left rfl, sub_zero, Fin.val_succ,
      Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.add_sub_add_right]
    congr 1
    · ring
    · exact sum_congr rfl fun _ _ => by ring
  have hSecond :
      (∑ k : Fin (j+2), σ^(j+1-(k : ℕ)) * (Z * e^2 * ‖z k - v k‖)) =
        Z*e^2 * (σ^j*‖z 1 - z 0‖ + ∑ k ∈ range j, σ^(j-1-k)*‖z (k+2) - z (k+1)‖) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, v, Nat.zero_sub, sub_self, norm_zero, mul_zero, zero_add,
      Fin.val_succ, Nat.add_sub_add_right, Nat.add_sub_cancel]
    rw [Fin.sum_univ_succ, mul_add, mul_sum, ← Fin.sum_univ_eq_sum_range]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    congr 1
    · ring
    · refine sum_congr rfl fun k _ => ?_
      rw [show j - (k.val+1) = j-1-k.val by omega]
      ring
  rw [hFirst, hSecond]
  ring

end TiltedIsing.Impl.Reference
