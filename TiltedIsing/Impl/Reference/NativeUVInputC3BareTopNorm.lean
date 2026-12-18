-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareOrderedVariation
public import TiltedIsing.Impl.Reference.NativeUVInputC3BareHistoryCount
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import Mathlib.Tactic

/-! # Retained-degree norm of the bare C.3 partial top -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Projecting the actual bare partial-top coefficient preserves its
retained-subset bound. The permutation sum cancels its averaging
factor after summing the outgoing colors. -/
theorem nativeUVC3TopBareCoefficient_summedVariation_le
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (χ : Fin q → Bool) (j : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (M : ℕ)
    (a : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i)
    (κ : ℝ) (hκ : 0 ≤ κ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ η) :
    let v := nativeUVTorusPotential L width hL hw
    let μ (i : Fin (r+q)) := (nativeUVC3BareVertexPinnedHaar L i (a i)).withDensity
      (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
        ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)
    let Γ : ℝ := 1700 * (2 : ℝ)^M
    (∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂
      (nativeUVC3TopCoefficient L width hL hw top M M r χ α j).variation) ≤
      ‖(((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ *
        (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) *
        referenceUV_torusRetainedSubsetBudget (referenceUV_bareDegree r q) f Γ η := by
  classical
  intro v μ Γ
  let c := ‖(((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ
  let c' := ‖(((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ
  let P := ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i
  let B := referenceUV_torusRetainedSubsetBudget (referenceUV_bareDegree r q) f Γ η
  let W := nativeUVC3TopOrderedCoefficient (f := f) (m := q) (r := r) L hL v top M M
  let T (χ' : Fin q → Bool) (α : Fin f → Bool × Bool) (j' : Fin f ⊕ Fin q) :=
    ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂(W χ' α j').variation
  have hordered (χ' : Fin q → Bool) (j' : Fin f ⊕ Fin q) : (∑ α, T χ' α j') ≤ c * P * B := by
    have h := nativeUVC3TopBareOrdered_summedVariation_le L hL hL₁ v hv χ' j' top M a κ hκ η hη
    have hc := nativeUVC3TopBareHistoryCount_le (r := r) L v χ' j' Γ η
    dsimp only at h
    refine h.trans ?_
    refine le_trans (b := c * P * _) ?_ (mul_le_mul' le_rfl hc)
    apply le_of_eq
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [c, P, Γ]
    ac_rfl
  have hp (α : Fin f → Bool × Bool) :=
    referenceUV_symmetrizeCoefficient_steinerVariation_le L κ W χ α j
  change (∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂
    (referenceUV_symmetrizeCoefficient W χ α j).variation) ≤ c * P * B
  refine (Finset.sum_le_sum (fun α _ => hp α)).trans ?_
  change (∑ α, c' * ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
    T (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)) ≤ _
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hperm (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      (∑ α, T (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)) ≤ c*P*B := by
    let e := Equiv.arrowCongr p (Equiv.refl (Bool × Bool))
    have he := e.sum_comp (fun α => T (χ ∘ t.symm) α ((p.sumCongr t) j))
    change (∑ α, T (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)) =
      (∑ α, T (χ ∘ t.symm) α ((p.sumCongr t) j)) at he
    exact he.le.trans (hordered _ _)
  calc
    _ ≤ c' * (∑ _p : Equiv.Perm (Fin f), ∑ _t : Equiv.Perm (Fin q), c*P*B) := by
      apply mul_le_mul' le_rfl
      exact Finset.sum_le_sum fun p _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun t _ => hperm p t
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      have hc' : c' = ((f.factorial : ℝ≥0∞) * (q.factorial : ℝ≥0∞))⁻¹ := by
        unfold c'
        rw [enorm_inv (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero f)
          (by exact_mod_cast Nat.factorial_ne_zero q)), enorm_mul]
        simp only [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
      rw [hc', ← mul_assoc (f.factorial : ℝ≥0∞) _, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero])
          (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)), one_mul]

end TiltedIsing.Impl.Reference
