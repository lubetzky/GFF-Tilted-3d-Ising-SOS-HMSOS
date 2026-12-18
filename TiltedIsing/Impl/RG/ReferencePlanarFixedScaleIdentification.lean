-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCommonFixedScale
public import TiltedIsing.Impl.RG.ReferencePlanarEndpointFamilyUniqueness
import Mathlib.Tactic

/-! # Identification of fixed-scale planar coefficients

The fixed-scale mark construction is independent of the particular witness
used for the orderwise ultraviolet limit. -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A fixed-scale cutoff certificate identifies its coefficients with any
other geometric cutoff-limit construction, even if the latter uses different
weights and rates. -/
theorem referencePlanar_fixedScale_coefficients_eq_of_cutoffLimit
    (κ γ : ℝ) (B : ℝ≥0∞) (hκ : 0 ≤ κ) (hγ : 0 < γ) (hB : B ≠ ⊤)
    (μ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hμ : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (μ f α r - referencePlanar_coefficient (r := r + 1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
        (2 * B * ((ENNReal.ofReal (1 / 4096 : ℝ))^f *
          ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
          (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹)
    (κ' : ℝ) (hκ' : 0 ≤ κ') (A : ℕ → ℕ → ℝ≥0∞) (θ : ℝ≥0∞)
    (hA : ∀ f r, A f r ≠ ⊤) (hθ : θ < 1)
    (hν : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      (∫⁻ x, referencePlanar_steinerWeight κ' x ∂
        (ν f α r - referencePlanar_coefficient (r := r+1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N (Sum.inl ⟨0, by omega⟩)).variation) ≤
        A f r * θ^N) :
    ∀ (f : ℕ), 2 ≤ f → Even f → ∀ α r, μ f α r = ν f α r := by
  let C : ℕ → ℕ → ℝ≥0∞ := fun f r =>
    (2 * B * ((ENNReal.ofReal (1 / 4096 : ℝ))^f *
      ((ENNReal.ofReal γ)⁻¹)^(r+1))) * (1 - 3 / 4 : ℝ≥0∞)⁻¹
  have ht : (3 / 4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hC : ∀ f r, C f r ≠ ⊤ := by
    intro f r
    have hγ0 : ENNReal.ofReal γ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hγ)
    have hi : (1 - 3 / 4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      simp [ne_of_gt (tsub_pos_iff_lt.mpr ht)]
    unfold C
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top (by simpa using hγ0)))) hi
  apply referencePlanar_endpointFamily_unique_of_parameters κ κ' hκ hκ' C A
    (3 / 4) θ hC hA ht hθ μ ν
  · intro f hf α r N
    have h := hμ f hf α r N
    dsimp only at h
    have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
        Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
    rw [hj] at h
    change _ ≤ (_ * _) * _
    rw [mul_right_comm]
    exact h
  · exact hν

/-- An orderwise family is a planar endpoint if it has the geometric
cutoff-limit estimate supplied by the planar ultraviolet construction. -/
@[expose] def ReferencePlanarEndpointCertificate
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : Prop :=
  ∃ κ γ : ℝ, ∃ B : ℝ≥0∞, 0 < κ ∧ 0 < γ ∧ B ≠ ⊤ ∧
  ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
    (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (μ f α r - referencePlanar_coefficient (r := r + 1)
        (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
      (2 * B * ((ENNReal.ofReal (1 / 4096 : ℝ))^f *
        ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
        (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹

/-- The orderwise planar ultraviolet endpoint exists independently of the
choice of initial sampling scale. -/
theorem referencePlanar_endpointCertificate_exists [JetSamplingKernel] :
    ∃ μ, ReferencePlanarEndpointCertificate μ := by
  obtain ⟨κ, γ, B, hκ, hγ, hB, μ, hμ, _⟩ :=
    referencePlanar_commonMarks_initialBound_fixedScale_with_convergence
  exact ⟨μ, κ, γ, B, hκ, hγ, hB, hμ⟩

/-- A named orderwise planar ultraviolet endpoint, with irrelevant degrees
left as in the construction. Retained coefficients are independent of the
choice of certificate. -/
noncomputable def referencePlanar_canonicalEndpoint [JetSamplingKernel] :=
  Classical.choose referencePlanar_endpointCertificate_exists

/-- The named endpoint is the cutoff limit. -/
theorem referencePlanar_canonicalEndpoint_certificate [JetSamplingKernel] :
    ReferencePlanarEndpointCertificate referencePlanar_canonicalEndpoint :=
  Classical.choose_spec referencePlanar_endpointCertificate_exists

/-- Every certified planar endpoint agrees with the named endpoint in all
retained degrees. -/
theorem referencePlanar_endpointCertificate_eq_canonical [JetSamplingKernel]
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hμ : ReferencePlanarEndpointCertificate μ) :
    ∀ (f : ℕ), 2 ≤ f → Even f → ∀ α r,
      μ f α r = referencePlanar_canonicalEndpoint f α r := by
  obtain ⟨κ, γ, B, hκ, hγ, hB, Hμ⟩ := hμ
  obtain ⟨κ', γ', B', hκ', hγ', hB', Hν⟩ :=
    referencePlanar_canonicalEndpoint_certificate
  let A : ℕ → ℕ → ℝ≥0∞ := fun f r =>
    (2 * B' * ((ENNReal.ofReal (1 / 4096 : ℝ))^f *
      ((ENNReal.ofReal γ')⁻¹)^(r+1))) * (1 - 3 / 4 : ℝ≥0∞)⁻¹
  have ht : (3 / 4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hA : ∀ f r, A f r ≠ ⊤ := by
    intro f r
    have hγ0 : ENNReal.ofReal γ' ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hγ')
    have hi : (1 - 3 / 4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      simp [ne_of_gt (tsub_pos_iff_lt.mpr ht)]
    unfold A
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top (by simpa using hγ0)))) hi
  apply referencePlanar_fixedScale_coefficients_eq_of_cutoffLimit κ γ B hκ.le hγ hB
    μ referencePlanar_canonicalEndpoint Hμ κ' hκ'.le A (3/4) hA ht
  intro f hf α r N
  have h := Hν f hf α r N
  dsimp only at h
  have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
      Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
  rw [hj] at h
  change _ ≤ (_ * _) * _
  rw [mul_right_comm]
  exact h

end TiltedIsing.Impl.RG
