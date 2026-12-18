-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialInfinite
public import TiltedIsing.Impl.RG.ShortMemorySpatialVertex
import Mathlib.Tactic

/-! # Infinite-volume normalized GN vertex amplitudes

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The data contain individual normalized
shell rows, input child kernels, Gram vectors, localization phases and
prescribed history ratios. The spatial value is the infinite contraction
formula. Its absolute convergence and local scale estimate are proved
from these pre-contraction inputs; there is no amplitude-bound field.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Inputs for the normalized local convolution: weighted shell rows,
unit child kernels and Gram vectors, physical phase displacement, and
per-step field normalization. These are all pre-contraction quantities.
-/
@[expose] def ShortMemorySpatialVertexData.HasInfiniteNormalizedInputs
    {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ} (D : ShortMemorySpatialVertexData X H f g) (loss : ℝ) : Prop :=
  (∀ i y, 0 ≤ D.length i y) ∧
  (∀ i, Summable (fun y =>
    ‖D.edge i y‖ * (1 + D.length i y) ^ shortMemoryLocalizationGain f)) ∧
  (∀ i, ∑' y, ‖D.edge i y‖ * (1 + D.length i y) ^ shortMemoryLocalizationGain f ≤ 1) ∧
  (∀ i y, ‖D.child i y‖ ≤ 1) ∧
  (∀ y i, ‖D.left y i‖ ≤ 1) ∧ (∀ y i, ‖D.right y i‖ ≤ 1) ∧
  (∀ y, |D.phase y| ≤ (2 : ℝ) ^ (-((g : ℝ) + 1)) *
    ∏ i, (1 + D.length i (y i))) ∧
  ∀ i, ‖D.normalization i‖ ≤ (2 : ℝ) ^ loss

/-- The actual local spatial scalar, with the engineering dimension
extracted as in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Localization is a Taylor subtraction in
the summand, rather than a decay factor inserted into the definition.
-/
@[expose] noncomputable def ShortMemorySpatialVertexData.infiniteValue
    {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ} (D : ShortMemorySpatialVertexData X H f g) : ℂ :=
  (((2 : ℝ) ^ (((2 : ℝ) - f / 2) * ((g : ℝ) + 1)) : ℝ) : ℂ) *
    (∏ i, D.normalization i) ^ f *
    shortMemoryInfiniteSpatialContraction D.edge D.child
      (fun y => shortMemoryLocalizationPhase (shortMemoryLocalizationGain f) (D.phase y) *
        (Matrix.of fun i j => inner ℂ (D.left y i) (D.right y j)).det)

/-- Absolute convergence of the actual localized infinite-volume block
before applying its engineering and history normalization factors
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem ShortMemorySpatialVertexData.infiniteValue_absolutely_convergent
    {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ} (D : ShortMemorySpatialVertexData X H f g) (loss : ℝ)
    (hD : D.HasInfiniteNormalizedInputs loss) :
    Summable (fun y : Fin D.branches → X =>
      ‖(∏ i, D.edge i (y i) * D.child i (y i)) *
        (shortMemoryLocalizationPhase (shortMemoryLocalizationGain f) (D.phase y) *
          (Matrix.of fun i j => inner ℂ (D.left y i) (D.right y j)).det)‖) := by
  obtain ⟨hlen, hs, hedge, hchild, hl, hr, hphase, _⟩ := hD
  have hgain : shortMemoryLocalizationGain f ≤ 2 := by
    unfold shortMemoryLocalizationGain
    split_ifs <;> omega
  exact (shortMemoryInfiniteSpatial_localized_bound
    (shortMemoryLocalizationGain f) hgain _ (Real.rpow_nonneg (by norm_num) _)
    D.edge D.child D.phase D.length D.left D.right (fun _ => 1) (fun _ => 1)
    hlen (fun _ => zero_le_one) hs hedge hchild hphase hl hr).1

/-- Spatial localization, shell ℓ¹ and Gram bounds imply the local
dimensional bound. In particular, no bound on a scalar or a vertex
amplitude is assumed (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
-/
theorem ShortMemorySpatialVertexData.infiniteValue_bound
    {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ} (D : ShortMemorySpatialVertexData X H f g) (loss : ℝ)
    (hD : D.HasInfiniteNormalizedInputs loss) :
    ‖D.infiniteValue‖ ≤ shortMemoryVertexDecay loss f g := by
  obtain ⟨hlen, hs, hedge, hchild, hl, hr, hphase, hz⟩ := hD
  have hgain : shortMemoryLocalizationGain f ≤ 2 := by
    unfold shortMemoryLocalizationGain
    split_ifs <;> omega
  have hρ : 0 ≤ (2 : ℝ) ^ (-((g : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
  have hloc := shortMemoryInfiniteSpatial_localized_bound
    (shortMemoryLocalizationGain f) hgain _ hρ D.edge D.child D.phase D.length D.left D.right
    (fun _ => 1) (fun _ => 1) hlen (fun _ => zero_le_one) hs hedge hchild hphase hl hr
  simp only [mul_one, Finset.prod_const_one] at hloc
  have hlocBound := hloc.2
  have hfac : (Nat.factorial D.branches : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ Nat.factorial D.branches from Nat.factorial_pos _)
  have hloc' := hlocBound.trans
    (mul_le_of_le_one_left (pow_nonneg hρ _) hfac)
  have hn : ‖(∏ i, D.normalization i) ^ f‖ ≤
      (2 : ℝ) ^ (loss * f * ((g : ℝ) + 1)) := by
    calc
      _ = (∏ i, ‖D.normalization i‖) ^ f := by rw [norm_pow, norm_prod]
      _ ≤ (((2 : ℝ) ^ loss) ^ (g + 1)) ^ f := by
        apply pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
        simpa using Finset.prod_le_prod₀ (s := Finset.univ)
          (fun i _ => norm_nonneg (D.normalization i)) (fun i _ => hz i)
      _ = _ := by
        rw [← pow_mul, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        push_cast
        ring
  unfold ShortMemorySpatialVertexData.infiniteValue
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
  calc
    _ ≤ (2 : ℝ) ^ (((2 : ℝ) - f / 2) * ((g : ℝ) + 1)) *
        (2 : ℝ) ^ (loss * f * ((g : ℝ) + 1)) *
          ((2 : ℝ) ^ (-((g : ℝ) + 1))) ^ shortMemoryLocalizationGain f := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg (by norm_num) _)) hloc'
        (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      unfold shortMemoryVertexDecay
      congr 1
      ring

/-- Construct the previously abstract vertex carrier from an explicit
family of spatial GN contractions. Its former `hscalar` obligation is
discharged by the spatial shell, phase and history estimates above.
-/
noncomputable def shortMemoryVertexAmplitude_of_infiniteSpatialContractions
    {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (loss : ℝ) (D : (f g : ℕ) → ShortMemorySpatialVertexData X H f g)
    (hD : ∀ f g, (D f g).HasInfiniteNormalizedInputs loss) : ShortMemoryVertexAmplitude loss where
  value f g := (D f g).infiniteValue
  norm_le f g _ _ := (D f g).infiniteValue_bound loss (hD f g)

end TiltedIsing.Impl.RG
