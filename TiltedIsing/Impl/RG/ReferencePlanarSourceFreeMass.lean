-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.ReferencePlanarEndpointSymmetry
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # Capped source-free incoming masses at arbitrary fermion pins -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Odd fermion degree has no retained selection in the planar
Gaussian coefficient at any cutoff. -/
theorem referencePlanar_p115_widthCoefficient_eq_zero_of_odd {r q f : ℕ}
    (hf : Odd f) (w : ℝ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    referencePlanar_widthCoefficient (r := r) w χ α h n j = 0 := by
  have : IsEmpty {s // s ∈ referenceUV_bareSelections r q f} :=
    ⟨fun s => (Nat.not_even_iff_odd.mpr hf) (referenceUV_bareSelection_even s)⟩
  simp [referencePlanar_widthCoefficient, referenceUV_symmetrizeCoefficient,
    referencePlanar_widthOrderedCoefficient]

/-- The capped weight has finite mass at every source-free UV block
and at every pin. Moving the canonical pin to another fermion slot
uses the exact symmetry of the same finite-cutoff coefficient. -/
theorem referencePlanar_p115_sourceFree_cappedMass_lt_top
    (w : ℝ) (hw : 0 < w) :
    ∃ κ > 0, ∀ h : ℤ, 0 ≤ h → ∀ n r f : ℕ,
      ∀ (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0) (s δ : ℝ),
      0 ≤ s → s ≤ 1 → 0 ≤ δ → δ ≤ κ →
      (∫⁻ x, referencePlanar_steinerWeight δ (fun i => s • x i)
        ∂(referencePlanar_widthCoefficient (r := r) w (Fin.elim0 : Fin 0 → Bool) α h n j).variation) < ⊤ := by
  classical
  obtain ⟨κ, hκ, H⟩ := referencePlanar_p115_planar_cappedMass_lt_top w hw
  refine ⟨κ, hκ, ?_⟩
  intro h hh n r f α j s δ hs hs₁ hδ hδκ
  obtain i | i := j
  swap
  · exact i.elim0
  let : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl i⟩
  let χ : Fin 0 → Bool := Fin.elim0
  by_cases hf : Even f
  swap
  · rw [referencePlanar_p115_widthCoefficient_eq_zero_of_odd (Nat.not_even_iff_odd.mp hf),
      VectorMeasure.variation_zero, lintegral_zero_measure]
    exact ENNReal.zero_lt_top
  have hdeg : 2 ≤ f := by
    have hi := i.isLt
    obtain ⟨k, hk⟩ := hf
    omega
  let i₀ : Fin f := ⟨0, by omega⟩
  let j₀ : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
  let p : Equiv.Perm (Fin f) := Equiv.swap i i₀
  let t := Equiv.refl (Fin 0)
  let e := p.sumCongr t
  have hj₀ : j₀ = Sum.inl i₀ := finSumFinEquiv_symm_apply_castAdd i₀
  have hpin : e.symm j₀ = Sum.inl i := by
    rw [hj₀]
    change Sum.inl (p.symm i₀) = Sum.inl i
    simp only [p, Equiv.symm_swap, Equiv.swap_apply_right]
  let K := referencePlanar_widthCoefficient (r := r) w χ (α ∘ p.symm) h n j₀
  have hK : (∫⁻ x, referencePlanar_steinerWeight δ (fun i => s • x i) ∂K.variation) < ⊤ :=
    H h hh n r ⟨hdeg,hf⟩ χ (α ∘ p.symm) s δ hs hs₁ hδ hδκ
  have heq : referencePlanar_widthCoefficient (r := r) w χ α h n (Sum.inl i) =
      (p.sign : ℂ) • K.map (fun x => x ∘ e) := by
    have he := referencePlanar_widthCoefficient_map_permute (r := r) w χ (α ∘ p.symm) h n j₀ p t
    change referencePlanar_widthCoefficient (r := r) w (χ ∘ t) ((α ∘ p.symm) ∘ p) h n (e.symm j₀) = _
      at he
    have hχ : χ ∘ t = χ := Subsingleton.elim _ _
    simpa only [hχ, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, hpin, K] using he
  let weight (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := referencePlanar_steinerWeight δ (fun i => s • x i)
  have hweight : Measurable weight :=
    (referencePlanar_steinerWeight_measurable δ).comp
      (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul s)
  have hmap : Measurable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => x ∘ e) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  have hsign : ‖(p.sign : ℂ)‖₊ = 1 := by
    apply NNReal.eq
    exact firstTree_unitSign_norm p.sign
  rw [heq, VectorMeasure.variation_smul, lintegral_smul_measure, hsign, one_smul]
  refine lt_of_le_of_lt (lintegral_mono' VectorMeasure.variation_map_le le_rfl) ?_
  change (∫⁻ x, weight x ∂K.variation.map (fun y => y ∘ e)) < ⊤
  rw [lintegral_map hweight hmap]
  have hew (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : weight (x ∘ e) = weight x :=
    referencePlanar_steinerWeight_comp_equiv δ e (fun i => s • x i)
  simp_rw [hew]
  exact hK

end TiltedIsing.Impl.RG
