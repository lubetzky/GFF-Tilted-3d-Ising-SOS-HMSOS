-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
public import TiltedIsing.Impl.RG.ReferencePlanarWidthUniformComparison
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import Mathlib.Tactic

/-! # Weighted masses of planar inputs and their wrapped images -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A contraction of all relative positions decreases the planar
Steiner weight at a nonnegative exponent. -/
theorem referencePlanar_p115_steinerWeight_smul_le
    {I : Type*} [Fintype I] [Nonempty I] (s κ : ℝ)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    referencePlanar_steinerWeight κ (fun i => s • x i) ≤ referencePlanar_steinerWeight κ x := by
  classical
  have hLip (u v : ℝ × ℝ) : dist (s • u) (s • v) ≤ dist u v := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    exact mul_le_of_le_one_left (norm_nonneg _) hs₁
  have h := referencePlanar_steinerWeight_image_le (fun u : ℝ × ℝ => s • u) hLip
    (Finset.univ.image x) (Finset.univ_nonempty.image x) κ hκ
  apply ENNReal.ofReal_le_ofReal
  simpa only [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, Finset.image_image,
    Function.comp_def] using h

/-- The variation of the signed quotient pushforward, measured with
the capped torus weight, is bounded by the planar variation at the
same spatial scale. -/
theorem referencePlanar_p115_wrapped_weightedMass_le
    {f q : ℕ} (L s κ : ℝ)
    [Fact (0 < L)] [Fact (0 < s*L)] (hκ : 0 ≤ κ) (j : Fin f ⊕ Fin q)
    (P : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
    (∫⁻ x, referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)
      ∂(referenceUV_wrappedCoefficientReanchor L j P).variation) ≤
    ∫⁻ x, referencePlanar_steinerWeight κ (fun i => s • x i) ∂P.variation := by
  let : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  have hw : Measurable (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ =>
      referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)) :=
    (referenceUV_torusSteinerWeight_measurable _ _).comp
      (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul s)
  calc
    _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)
        ∂(P.variation.map (referenceUV_wrapReanchor L j)) :=
      lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L j P) le_rfl
    _ ≤ _ := by
      rw [lintegral_map hw (referenceUV_wrapReanchor_measurable L j)]
      exact lintegral_mono (referencePlanar_scaledTorusSteinerWeight_wrap_le_planar L s κ hκ j)

/-- The UV joint bound gives finite capped weighted mass at each
positive even fermion degree with its canonical pin. The reserve is
chosen from the planar width-dependent uniform comparison. -/
theorem referencePlanar_p115_planar_cappedMass_lt_top
    (w : ℝ) (hw : 0 < w) :
    ∃ κ > 0, ∀ h : ℤ, 0 ≤ h → ∀ n r : ℕ, ∀ {f q : ℕ} (hf : 2 ≤ f ∧ Even f)
      (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (s δ : ℝ),
      0 ≤ s → s ≤ 1 → 0 ≤ δ → δ ≤ κ →
      let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
      (∫⁻ x, referencePlanar_steinerWeight δ (fun i => s • x i)
        ∂(referencePlanar_widthCoefficient (r := r) w χ α h n j).variation) < ⊤ := by
  classical
  let ε : ℝ := 1 / (64 * Real.sqrt 1000)
  have hsq : 0 < Real.sqrt 1000 := Real.sqrt_pos.2 (by norm_num)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    dsimp [ε]
    apply le_of_eq
    field_simp
  obtain ⟨κ, hκ, ρ, hρ, γ, hγ, K, hK, d, hd, H⟩ :=
    referencePlanar_widthUniformComparison w hw ε hε hsmall
  refine ⟨κ, hκ, ?_⟩
  intro h hh n r f q hf χ α s δ hs hs₁ hδ hδκ j
  let A := referenceUV_fermionFugacity ε h
  let γ' := ENNReal.ofReal γ
  let ζ := referenceUV_sourceFugacity ρ h
  let B := referencePlanar_widthSteinerInputMass w h n κ A
  have hhB := ((H γ hγ.le le_rfl).1 h n hh).2
  change referenceUV_uvNormScale h * referenceUV_uvJointMass γ' ζ B ≤ _ at hhB
  have hrf : γ'^r * ζ^q * B r q f ≤ referenceUV_uvJointMass γ' ζ B := by
    unfold referenceUV_uvJointMass
    exact (ENNReal.le_tsum (f := fun i => γ'^r*ζ^q*B r q i) f).trans
      ((ENNReal.le_tsum (f := fun l => ∑' i, γ'^r*ζ^l*B r l i) q).trans
        (ENNReal.le_tsum (f := fun m => ∑' l, ∑' i, γ'^m*ζ^l*B m l i) r))
  let W (c : Fin q → Bool) (a : Fin f → Bool × Bool) :=
    ∫⁻ x, referencePlanar_steinerWeight κ x
      ∂(referencePlanar_widthCoefficient (r := r) w c a h n j).variation
  have hW : W χ α ≤ ∑ c, ∑ a, W c a :=
    (Finset.single_le_sum (f := W χ) (fun _ _ => zero_le) (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun c => ∑ a, W c a) (fun _ _ => zero_le) (Finset.mem_univ χ))
  have hB : B r q f = ENNReal.ofReal (A^f) * ∑ c, ∑ a, W c a := by
    simp only [B, referencePlanar_widthSteinerInputMass, dite_eq_left hf, W, j]
  rw [hB, ← mul_assoc] at hrf
  let p := referenceUV_uvNormScale h * (γ'^r * ζ^q * ENNReal.ofReal (A^f))
  have hp : p ≠ 0 := by
    dsimp [p, referenceUV_uvNormScale, γ', ζ, referenceUV_sourceFugacity, A, referenceUV_fermionFugacity]
    positivity
  have hbound : p * W χ α ≤ ENNReal.ofReal (K+d) := by
    rw [mul_assoc]
    exact (mul_le_mul' le_rfl ((mul_le_mul' le_rfl hW).trans hrf)).trans hhB
  have hfin : W χ α < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop => ?_
    rw [htop, ENNReal.mul_top hp] at hbound
    exact ENNReal.ofReal_ne_top (top_unique hbound)
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hfin
  let : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact (referencePlanar_p115_steinerWeight_smul_le s δ hs hs₁ hδ x).trans
    (referencePlanar_steinerWeight_mono_parameter κ δ hδκ x)

end TiltedIsing.Impl.RG
