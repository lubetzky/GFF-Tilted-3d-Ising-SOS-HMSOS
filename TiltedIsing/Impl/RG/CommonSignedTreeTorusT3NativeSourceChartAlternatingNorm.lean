-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart
public import TiltedIsing.Impl.RG.JetKernelOneStepAlternating
import Mathlib.Tactic

/-! # The exterior projection in an absolute sourced chart -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators ENNReal NNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem quotientTupleDiameter_comp_perm
    (Γ : AddSubgroup (ℤ × ℤ)) {ι : Type*} [Fintype ι]
    (z : ι → Q[Γ]) (π : Equiv.Perm ι) :
    quotientTupleDiameter Γ (z ∘ π) = quotientTupleDiameter Γ z := by
  unfold quotientTupleDiameter
  apply congrArg ((↑) : ℝ≥0 → ℝ)
  apply le_antisymm <;> apply Finset.sup_le <;> intro ij _
  · exact Finset.le_sup
      (f := fun ij : ι × ι => Real.toNNReal (finiteVolumeJetDistance Γ (z ij.1 - z ij.2)))
      (b := (π ij.1, π ij.2)) (Finset.mem_univ _)
  · have h := Finset.le_sup
      (f := fun ij : ι × ι =>
        Real.toNNReal (finiteVolumeJetDistance Γ ((z ∘ π) ij.1 - (z ∘ π) ij.2)))
      (Finset.mem_univ (π.symm ij.1, π.symm ij.2))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h

private theorem sourcedJetChartWeight_perm
    (Γ : AddSubgroup (ℤ × ℤ)) {m n : ℕ} (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ)
    (π : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 2) → JetLeg)
    (x : Fin (n + 2) → Q[Γ]) :
    sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a ∘ π, x ∘ π⟩ =
      sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩ := by
  have hOrder : jetWordOrder (a ∘ π) = jetWordOrder a :=
    Equiv.sum_comp π (fun j => (a j).2.order)
  have hPos : Sum.elim e (x ∘ π) = Sum.elim e x ∘ (Equiv.sumCongr (Equiv.refl (Fin m)) π) := by
    funext j
    cases j <;> rfl
  simp only [sourcedJetChartWeight, hOrder, hPos, quotientTupleDiameter_comp_perm]

/-- Antisymmetrizing the retained fields contracts the weighted absolute
degree mass. The source positions stay fixed throughout the permutation. -/
theorem sourcedJetChart_degree_alternating_mass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m n : ℕ}
    (e : Fin m → Q[Γ]) (σ κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (F : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → Q[Γ]) → ℂ) :
    let W (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :=
      sourcedJetChartWeight Γ e σ κ ρ s ⟨n, a, x⟩
    (∑ a, ∑ x, W a x * ‖jetKernelOneStepAlternating F a x‖) ≤
      ∑ a, ∑ x, W a x * ‖F a x‖ := by
  intro W
  let P := Equiv.Perm (Fin (n + 2))
  let c : ℝ := ((n + 2).factorial : ℝ)⁻¹
  have hp : Fintype.card P = (n + 2).factorial := by
    simp only [P, ← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_fin]
  have hpoint (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
      ‖jetKernelOneStepAlternating F a x‖ ≤ c * ∑ π : P, ‖F (a ∘ π) (x ∘ π)‖ := by
    unfold jetKernelOneStepAlternating
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) (by positivity)
    apply Finset.sum_congr rfl
    intro π _
    rw [norm_mul, firstTree_unitSign_norm, one_mul]
  let f (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) (π : P) :=
    W a x * ‖F (a ∘ π) (x ∘ π)‖
  have hperm (π : P) : (∑ a, ∑ x, f a x π) = ∑ a, ∑ x, W a x * ‖F a x‖ := by
    let A := Equiv.piCongrLeft (fun _ => JetLeg) π.symm
    let X := Equiv.piCongrLeft (fun _ => Q[Γ]) π.symm
    have ha (a : Fin (n + 2) → JetLeg) : A a = a ∘ π := by
      funext j
      simp [A, Equiv.piCongrLeft_apply]
    have hx (x : Fin (n + 2) → Q[Γ]) : X x = x ∘ π := by
      funext j
      simp [X, Equiv.piCongrLeft_apply]
    calc
      _ = ∑ a, ∑ x, W (A a) (X x) * ‖F (A a) (X x)‖ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
        dsimp only [f]
        rw [ha, hx]
        exact congrArg (· * ‖F (a ∘ π) (x ∘ π)‖)
          (sourcedJetChartWeight_perm Γ e σ κ ρ s π a x).symm
      _ = ∑ a, ∑ x, W (A a) x * ‖F (A a) x‖ :=
        Finset.sum_congr rfl fun a _ => Equiv.sum_comp X (fun x => W (A a) x * ‖F (A a) x‖)
      _ = _ := Equiv.sum_comp A (fun a => ∑ x, W a x * ‖F a x‖)
  calc
    _ ≤ ∑ a, ∑ x, c * ∑ π, f a x π := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
      refine (mul_le_mul_of_nonneg_left (hpoint a x)
        (sourcedJetChartWeight_pos Γ e σ κ ρ s hρ hs ⟨n, a, x⟩).le).trans_eq ?_
      rw [mul_left_comm, Finset.mul_sum]
    _ = c * ∑ π, ∑ a, ∑ x, f a x π := by
      simp only [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 2) → Q[Γ])))
        (t := (Finset.univ : Finset P))]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_congr rfl (fun π _ => hperm π), Finset.sum_const, Finset.card_univ,
        hp, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end TiltedIsing.Impl.RG
