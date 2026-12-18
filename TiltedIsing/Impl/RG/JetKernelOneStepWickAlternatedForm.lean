-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickFormExpansion
import Mathlib.Tactic

/-!
# Output antisymmetrization in the full Wick form

Output permutations move to the external test family with their actual
signs. Each permuted test is paid by the same external summable occurrence
after repinning the absolute Wick mass.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Pairing an alternating projection amounts to antisymmetrizing the
test. This moves signs at the level of the full form and is valid with
absolute convergence in each permuted test. -/
theorem jetWickAlternatedForm_eq_ordered_tests {n : ℕ} {R : ℝ}
    (F : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → ℤ × ℤ) → ℂ)
    (φ : JetLowFamily R (n + 2))
    (h : ∀ (π : Equiv.Perm (Fin (n + 2))) (α : Fin (n + 2) → JetLeg),
      Summable (fun x => F α x *
        ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i))) :
    (∑ α : Fin (n + 2) → JetLeg, ∑' x,
      jetKernelOneStepAlternating F α x * ∏ i, φ.jetValue i (α i) (x i)) =
      (Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign π : ℂ) *
          (∑ α : Fin (n + 2) → JetLeg, ∑' x, F α x *
            ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i)) := by
  let P (π : Equiv.Perm (Fin (n + 2)))
      (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :=
    F (α ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (α i) (x i)
  let A (π : Equiv.Perm (Fin (n + 2)))
      (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :=
    F α x * ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i)
  have hp (π : Equiv.Perm (Fin (n + 2))) (α : Fin (n + 2) → JetLeg)
      (x : Fin (n + 2) → ℤ × ℤ) : P π α x = A π (α ∘ π) (x ∘ π) := by
    dsimp only [P, A]
    congr 1
    change (∏ i, φ.jetValue i (α i) (x i)) =
      ∏ i, φ.jetValue (π i) (α (π i)) (x (π i))
    exact (Equiv.prod_comp π (fun i => φ.jetValue i (α i) (x i))).symm
  have hs (π : Equiv.Perm (Fin (n + 2))) (α : Fin (n + 2) → JetLeg) :
      Summable (P π α) := by
    have hh := (h π (α ∘ π)).comp_injective
      (jetOccurrencePermute (A := ℤ × ℤ) π).injective
    exact hh.congr (fun x => (hp π α x).symm)
  have ht (π : Equiv.Perm (Fin (n + 2))) :
      (∑ α : Fin (n + 2) → JetLeg, ∑' x, P π α x) =
        ∑ α : Fin (n + 2) → JetLeg, ∑' x, A π α x := by
    calc
      _ = ∑ α : Fin (n + 2) → JetLeg, ∑' x, A π (α ∘ π) x := by
        apply Finset.sum_congr rfl
        intro α _
        simp_rw [hp]
        exact (jetOccurrencePermute (A := ℤ × ℤ) π).tsum_eq (A π (α ∘ π))
      _ = _ := (jetOccurrencePermute (A := JetLeg) π).sum_comp (fun α => ∑' x, A π α x)
  have hz (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
      jetKernelOneStepAlternating F α x * (∏ i, φ.jetValue i (α i) (x i)) =
        (Nat.factorial (n + 2) : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) * P π α x := by
    simp only [jetKernelOneStepAlternating, P, mul_assoc, Finset.sum_mul]
  simp_rw [hz, tsum_mul_left, ← Finset.mul_sum]
  have hf (α : Fin (n + 2) → JetLeg) :
      (∑' x, ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) * P π α x) =
        ∑ π : Equiv.Perm (Fin (n + 2)), ∑' x, (Equiv.Perm.sign π : ℂ) * P π α x :=
    Summable.tsum_finsetSum (fun π _ => (hs π α).mul_left _)
  simp_rw [hf, tsum_mul_left]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ht]
  rfl

/-- The actual tested canonical masked contraction has its finite
signed output-permutation and connected Wick expansion. The positive
input is the complete integrand with one retained occurrence
pinned, before applying any full-form Wick slicing identity. -/
theorem JetKernel.lowForm_oneStepMaskedContraction_eq_wick_sum
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + (n + 2)))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetKernelOneStepPairingData p)
    (mask : (i : Fin s) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin s → JetKernel p)
    (R : ℝ) (hR : 0 < R) (hcov : ∀ l m, ‖g.value l m‖ ≤ R ^ 2)
    {B : ℝ} (φ : JetLowFamily B (n + 2)) (hφ : φ.SummableFirst)
    (hpin : Summable (fun v : {v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ) //
      (v (Fin.natAdd (q + q) 0)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask K)
        R (fun _ _ => 1) v.val)) :
    (JetKernel.oneStepMaskedContraction g a (by omega) heven mask K).lowForm n φ =
      (Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign π : ℂ) *
          (((Nat.factorial (n + 2) : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a * a.wickSign) *
            ∑ σ : Equiv.Perm (Fin q),
              ∑' v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ),
                jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask K) σ v *
                  ∏ i : Fin (n + 2), φ.jetValue (π i)
                    (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2) := by
  let F := jetKernelOneStepNormalizedContraction a g.value (jetKernelOneStepMaskedInput a mask K)
  have hs (π : Equiv.Perm (Fin (n + 2))) (σ : Equiv.Perm (Fin q)) :
      Summable (fun v : Fin (q + q + (n + 2)) → JetLeg × (ℤ × ℤ) =>
        ‖jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask K) σ v *
          ∏ i : Fin (n + 2), φ.jetValue (π i)
             (v (Fin.natAdd (q + q) i)).1 (v (Fin.natAdd (q + q) i)).2‖) := by
    have hh := jetWickMatchingTerm_permutedLowForm_summable a heven g mask K σ R hR hcov
      φ hφ π.symm hpin
    apply hh.congr
    intro v
    congr 2
    rw [← Equiv.prod_comp π]
    simp
  let hp (π : Equiv.Perm (Fin (n + 2))) :=
    jetWickOrderedForm_summable_and_eq_matching_sum a heven g.value _
      (fun j => φ (π j)) (hs π)
  unfold JetKernel.lowForm
  simp only [JetKernel.oneStepMaskedContraction_value, jetKernelOneStepAlternatingContraction]
  rw [jetWickAlternatedForm_eq_ordered_tests F φ (fun π => (hp π).1)]
  let fac : ℂ := (Nat.factorial (n + 2) : ℂ)⁻¹
  calc
    _ = fac * ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
        (fac * ∑ α : Fin (n + 2) → JetLeg, ∑' x, F α x *
          ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i)) := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro π _
      ring
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      exact congrArg (fun z : ℂ => (Equiv.Perm.sign π : ℂ) * z) (hp π).2

end TiltedIsing.Impl.RG
