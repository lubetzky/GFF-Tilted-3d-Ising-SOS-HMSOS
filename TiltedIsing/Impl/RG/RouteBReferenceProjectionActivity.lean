-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSymmetry
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation

/-! # Total activity of the projected reference words -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The exterior projection spends its permutation factorial
once. Summing over the outgoing labels preserves the activity price
because the cut-bit reversal is a bijection and leaves jets unchanged. -/
theorem packet9RouteBReferenceProjection_sliceActivity_le
    (B : SelectedPlaneWords) (M f n j : ℕ) (κ A δ : ℝ) :
    let U : SelectedPlaneWords := fun f n β col =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
          (fun x => x ∘ Sum.map π.symm id)
    (∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity M κ A δ j U ⟨f,n,z⟩) ≤
    ∑' z : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity M κ A δ j B ⟨f,n,z⟩ := by
  classical
  intro U
  let Z := (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3)
  let e (π : Equiv.Perm (Fin f)) : Z ≃ Z :=
    { toFun := fun z => (fun l => (((z.1 (π l)).1.1, !(z.1 (π l)).1.2), (z.1 (π l)).2), z.2)
      invFun := fun z => (fun l => (((z.1 (π.symm l)).1.1, !(z.1 (π.symm l)).1.2),
        (z.1 (π.symm l)).2), z.2)
      left_inv := by intro z; ext l <;> simp
      right_inv := by intro z; ext l <;> simp }
  let F (z : Z) := boundedSourceInputActivity M κ A δ j B ⟨f,n,z⟩
  let N : ℝ≥0∞ := (f.factorial : ℕ)
  have hN₀ : N ≠ 0 := by simp [N, Nat.factorial_ne_zero]
  let R := ((2 : ℝ)^j)⁻¹
  let w (x : Pos f n) := referencePlanar_steinerWeight κ (R • x)
  have hPoint (z : Z) :
      boundedSourceInputActivity M κ A δ j U ⟨f,n,z⟩ ≤
        ∑ π : Equiv.Perm (Fin f), N⁻¹ * F (e π z) := by
    change boundedSourceInputActivity M κ A δ j U ⟨f,n,z.1,z.2⟩ ≤ _
    by_cases h : Even f ∧ 0 < f ∧ n ≤ M
    · let : Nonempty (Fin f ⊕ Fin n) := ⟨.inl ⟨0,h.2.1⟩⟩
      have hw : Measurable w := (referencePlanar_steinerWeight_measurable κ).comp
        (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul R)
      let c (π : Equiv.Perm (Fin f)) : ℂ := (π.sign : ℂ) / (f.factorial : ℂ)
      let p (π : Equiv.Perm (Fin f)) (x : Pos f n) := x ∘ Sum.map π.symm id
      let T (π : Equiv.Perm (Fin f)) := c π • (B f n (e π z).1 z.2).map (p π)
      let Q (z : Z) := ENNReal.ofReal ((A * Real.sqrt R)^f *
        R^((∑ l, (selectedPlaneDirections (z.1 l)).length)+n) / R^2 * δ^n / n.factorial)
      have hQ (π : Equiv.Perm (Fin f)) : Q (e π z) = Q z := by
        have hsum : (∑ l, (selectedPlaneDirections ((e π z).1 l)).length) =
            ∑ l, (selectedPlaneDirections (z.1 l)).length :=
          Equiv.sum_comp π (fun l => (selectedPlaneDirections (z.1 l)).length)
        simp only [Q, hsum]
      have hF (z : Z) : F z = Q z * ∫⁻ x, w x ∂(B f n z.1 z.2).variation := by
        change boundedSourceInputActivity M κ A δ j B ⟨f,n,z.1,z.2⟩ = _
        rw [boundedSourceInputActivity, ite_eq_left h]
      rw [boundedSourceInputActivity, ite_eq_left h]
      change Q z * (∫⁻ x, w x ∂(∑ π, T π).variation) ≤ _
      refine (mul_le_mul' le_rfl (referenceUV_weightedVariation_finsetSum_le Finset.univ T w)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun π _ => ?_
      have hnorm : ‖c π‖ₑ = N⁻¹ := by
        rw [← ofReal_norm, show ‖c π‖ = (f.factorial : ℝ)⁻¹ by
          simp [c, Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs],
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      let σ := π.symm.sumCongr (Equiv.refl (Fin n))
      have hp : Measurable (p π) := Measurable.of_eval fun i => measurable_pi_apply (σ i)
      have hSymm (x : Pos f n) : w (p π x) = w x :=
        referencePlanar_steinerWeight_comp_equiv κ σ (R • x)
      dsimp only [T]
      rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      change Q z * (‖c π‖ₑ * _) ≤ _
      rw [hnorm, hF, hQ]
      rw [mul_left_comm]
      refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
      refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
      rw [lintegral_map hw hp]
      simp_rw [hSymm, show (e π z).2 = z.2 from rfl]
    · rw [boundedSourceInputActivity, ite_eq_right h]
      exact zero_le
  simp only [tsum_fintype]
  refine (Finset.sum_le_sum fun z _ => hPoint z).trans_eq ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Equiv.sum_comp]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  change N⁻¹ * (N * ∑ z, F z) = _
  rw [← mul_assoc, ENNReal.inv_mul_cancel hN₀ (by simp [N]), one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
