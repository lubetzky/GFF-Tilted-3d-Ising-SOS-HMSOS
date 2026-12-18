-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareTopNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import Mathlib.Tactic

/-! # Weighted degrees of the compact-width partial top -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The bare partial top at connected order at least two pays the same
retained-degree reserve as the integer-shell connected expansion.
This applies to a set of positive degrees or to any scalar source
sector with a surviving mark to use as anchor. -/
theorem nativeUVC3TopBareCoefficient_summedDegrees_le
    {r q : ℕ} (hb : 2 ≤ r+q)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (M : ℕ)
    (a : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i)
    (E : Finset ℕ) (j : ∀ f : E, Fin f.val ⊕ Fin q)
    (κ η A B : ℝ) (hκ : 0 ≤ κ) (hη : 0 ≤ η) (hA : 0 ≤ A)
    (hres : A + 4 * Real.sqrt (1700 * (2 : ℝ)^M) ≤ B)
    (hline : ∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ ENNReal.ofReal η) :
    let v := nativeUVTorusPotential L width hL hw
    let μ (i : Fin (r+q)) := (nativeUVC3BareVertexPinnedHaar L i (a i)).withDensity
      (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
        ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)
    let Γ : ℝ := 1700 * (2 : ℝ)^M
    (∑ f : E, ENNReal.ofReal (A^f.val) * ∑ χ : Fin q → Bool, ∑ α : Fin f.val → Bool × Bool,
      ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂
        (nativeUVC3TopCoefficient L width hL hw top M M r χ α (j f)).variation) ≤
      ‖(((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ *
        (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) * (2 : ℝ≥0∞)^q *
        ENNReal.ofReal ((((r+q-2).factorial : ℝ) / (2 : ℝ)^(r+q)) *
          (η/Γ)^(r+q-1) * B^(4*r+2*q)) := by
  classical
  intro v μ Γ
  let nonemptyBare : Nonempty (Fin (r+q)) := ⟨⟨0,by omega⟩⟩
  let c := ‖(((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)‖ₑ
  let P := ∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i
  let F := referenceUV_bareDegree r q
  let D f := ENNReal.ofReal (A^f) * referenceUV_torusRetainedSubsetBudget F f Γ (ENNReal.ofReal η)
  have hΓ : 1 ≤ Γ := by
    unfold Γ
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have hF : ∑ i, F i = 4*r+2*q := by
    rw [Fin.sum_univ_add]
    have h₁ (i : Fin r) : F (Fin.castAdd q i) = 4 := ite_eq_left i.isLt
    have h₂ (i : Fin q) : F (Fin.natAdd r i) = 2 := ite_eq_right (Nat.le_add_right r i.val).not_gt
    simp only [h₁,h₂, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change r*4+q*2 = 4*r+2*q
    omega
  have hsum := referenceUV_torusRetainedSubsetBudget_sum_degree_le hb F E Γ η A B hΓ hη hA hres
  rw [hF] at hsum
  have hsum' : (∑ f : E, D f.val) ≤
      ENNReal.ofReal ((((r+q-2).factorial : ℝ) / (2 : ℝ)^(r+q)) *
        (η/Γ)^(r+q-1) * B^(4*r+2*q)) := by
    rw [Finset.sum_coe_sort E D]
    exact hsum
  refine le_trans (b := (c * P * (2 : ℝ≥0∞)^q) * ∑ f : E, D f.val) ?_
    (mul_le_mul' le_rfl hsum')
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  change ENNReal.ofReal (A^f.val) * (∑ χ, ∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂
    (nativeUVC3TopCoefficient L width hL hw top M M r χ α (j f)).variation) ≤ _
  calc
    _ ≤ ENNReal.ofReal (A^f.val) * (∑ _χ : Fin q → Bool, c * P *
        referenceUV_torusRetainedSubsetBudget F f.val Γ (ENNReal.ofReal η)) := by
      apply mul_le_mul' le_rfl
      exact Finset.sum_le_sum fun χ _ =>
        nativeUVC3TopBareCoefficient_summedVariation_le L width hL hL₁ hw hv χ (j f) top M a κ hκ _ hline
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, D]
      ac_rfl

end TiltedIsing.Impl.Reference
