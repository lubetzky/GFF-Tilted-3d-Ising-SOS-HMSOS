-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import Mathlib.Tactic

/-! # Testing the source permutation average -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- With zero surviving fermions the actual coefficient pairs as
the average of the ordered source tests, with each anchor transported
by the same permutation as the source labels. -/
theorem referenceDensitySymmetricMeasure_pair_eq_mean
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin m → Bool) (M : ℕ) (h : ℤ) (n : ℕ) (a : Fin 0 ⊕ Fin m)
    (ψ : ((Fin 0 ⊕ Fin m) → ℝ × ℝ) → ℝ) (hψ : Measurable ψ)
    (hb : ∀ z, ‖ψ z‖ ≤ 1) :
    let α : Fin 0 → Bool × Bool := Fin.elim0
    let e (t : Equiv.Perm (Fin m)) := (Equiv.refl (Fin 0)).sumCongr t
    (∫ᵛ z, ψ z ∂•(referenceUV_torusCoefficient (r := r) L hL v χ α M h n a)) =
      (m.factorial : ℂ)⁻¹ *
        ∑ t : Equiv.Perm (Fin m),
          ∫ᵛ z, ψ (z ∘ e t)
            ∂•(referenceUV_torusOrderedCoefficient (r := r) L hL v
              (χ ∘ t.symm) α M h n (e t a)) := by
  classical
  intro α e
  let ν (t : Equiv.Perm (Fin m)) :=
    referenceUV_torusOrderedCoefficient (r := r) L hL v (χ ∘ t.symm) α M h n (e t a)
  let f (t : Equiv.Perm (Fin m)) (z : (Fin 0 ⊕ Fin m) → ℝ × ℝ) := z ∘ e t
  have hf (t : Equiv.Perm (Fin m)) : Measurable (f t) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hν (t : Equiv.Perm (Fin m)) : IsFiniteMeasure (ν t).variation :=
    referenceUV_torusOrderedCoefficient_finiteVariation L hL v _ α M h n _
  have hi (t : Equiv.Perm (Fin m)) : ((ν t).map (f t)).Integrable ψ := by
    have := hν t
    exact (integrable_const (1 : ℝ)).mono' hψ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hi' (t : Equiv.Perm (Fin m)) : (ν t).Integrable (ψ ∘ f t) := by
    have := hν t
    exact (integrable_const (1 : ℝ)).mono' (hψ.comp (hf t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hb (f t z))
  have hsum : (∑ p : Equiv.Perm (Fin 0), ∑ t : Equiv.Perm (Fin m),
      let g := p.sumCongr t
      (p.sign : ℂ) • (referenceUV_torusOrderedCoefficient (r := r) L hL v
        (χ ∘ t.symm) (α ∘ p.symm) M h n (g a)).map (fun x => x ∘ g)) =
      ∑ t, (ν t).map (f t) := by
    rw [Fintype.sum_eq_single (Equiv.refl (Fin 0))]
    · have hs : ((Equiv.Perm.sign (Equiv.refl (Fin 0))) : ℂ) = 1 := by simp
      simp only [hs, one_smul, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id]
      rfl
    · intro p hp
      exact (hp (Subsingleton.elim _ _)).elim
  let c : ℝ := (m.factorial : ℝ)⁻¹
  have hc : (m.factorial : ℂ)⁻¹ = (c : ℂ) := by simp [c]
  rw [referenceUV_torusCoefficient, referenceUV_symmetrizeCoefficient, hsum]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [hc]
  change (∫ᵛ z, ψ z ∂•(c • ∑ t, (ν t).map (f t))) = _
  rw [VectorMeasure.integral_smul_vectorMeasure]
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun t _ => hi t)]
  rw [Complex.real_smul]
  apply congrArg ((c : ℂ) * ·)
  exact Finset.sum_congr rfl fun t _ =>
    VectorMeasure.integral_map (hf t) hψ.aestronglyMeasurable (hi' t)

end TiltedIsing.Impl.RG
