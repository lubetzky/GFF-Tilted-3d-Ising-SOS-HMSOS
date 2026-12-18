-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemorySpatialResidual
import Mathlib.Tactic

/-! # From normalized spatial GN contractions to the local scale bound

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The scalar is now the explicit spatial contraction with
its localization phase, engineering rescaling and product of history
normalizations. Its bound is proved from individual shell rows, child
kernels, Gram vectors, phase displacements and normalization ratios.
There is no `hscalar` argument. The separate occurrence/factorial transport
from a multiscale recursion still has to produce these normalized blocks.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Data of one anchored spatial contraction after shell constants and
child norms have been extracted (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). No amplitude estimate is
a field. The strict scale gap is g+1 and f is the external field degree.
-/
structure ShortMemorySpatialVertexData (X H : Type*) (f g : ℕ) where
  branches : ℕ
  loops : ℕ
  edge : Fin branches → X → ℂ
  child : Fin branches → X → ℂ
  length : Fin branches → X → ℝ
  phase : (Fin branches → X) → ℝ
  left : (Fin branches → X) → Fin loops → H
  right : (Fin branches → X) → Fin loops → H
  normalization : Fin (g + 1) → ℂ

/-- Inputs for the normalized local convolution: weighted shell rows,
unit child kernels and Gram vectors, physical phase displacement, and
per-step field normalization. These are all pre-contraction quantities.
-/
@[expose] def ShortMemorySpatialVertexData.HasNormalizedInputs
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ} (D : ShortMemorySpatialVertexData X H f g) (loss : ℝ) : Prop :=
  (∀ i y, 0 ≤ D.length i y) ∧
  (∀ i, ∑ y, ‖D.edge i y‖ * (1 + D.length i y) ^ shortMemoryLocalizationGain f ≤ 1) ∧
  (∀ i y, ‖D.child i y‖ ≤ 1) ∧
  (∀ y i, ‖D.left y i‖ ≤ 1) ∧ (∀ y i, ‖D.right y i‖ ≤ 1) ∧
  (∀ y, |D.phase y| ≤ (2 : ℝ) ^ (-((g : ℝ) + 1)) *
    ∏ i, (1 + D.length i (y i))) ∧
  ∀ i, ‖D.normalization i‖ ≤ (2 : ℝ) ^ loss

/-- The actual local spatial scalar, with the engineering dimension
extracted as in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Localization is a Taylor subtraction in
the summand, rather than a decay factor inserted into the definition.
-/
@[expose] noncomputable def ShortMemorySpatialVertexData.value
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ} (D : ShortMemorySpatialVertexData X H f g) : ℂ :=
  (((2 : ℝ) ^ (((2 : ℝ) - f / 2) * ((g : ℝ) + 1)) : ℝ) : ℂ) *
    (∏ i, D.normalization i) ^ f *
    shortMemorySpatialResidualContraction D.edge D.child
      (fun y => shortMemoryLocalizationPhase (shortMemoryLocalizationGain f) (D.phase y) *
        (Matrix.of fun i j => inner ℂ (D.left y i) (D.right y j)).det)

/-- Spatial localization, shell ℓ¹ and Gram bounds imply the local
dimensional bound. In particular, no bound on a scalar or a vertex
amplitude is assumed (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
-/
theorem ShortMemorySpatialVertexData.value_bound
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℕ} (D : ShortMemorySpatialVertexData X H f g) (loss : ℝ)
    (hD : D.HasNormalizedInputs loss) :
    ‖D.value‖ ≤ shortMemoryVertexDecay loss f g := by
  obtain ⟨hlen, hedge, hchild, hl, hr, hphase, hz⟩ := hD
  have hgain : shortMemoryLocalizationGain f ≤ 2 := by
    unfold shortMemoryLocalizationGain
    split_ifs <;> omega
  have hρ : 0 ≤ (2 : ℝ) ^ (-((g : ℝ) + 1)) := Real.rpow_nonneg (by norm_num) _
  have hloc := shortMemorySpatial_localized_residual_bound
    (shortMemoryLocalizationGain f) hgain _ hρ D.edge D.child D.phase D.length D.left D.right
    (fun _ => 1) (fun _ => 1) hlen (fun _ => zero_le_one) hedge hchild hphase hl hr
  simp only [mul_one, Finset.prod_const_one] at hloc
  have hfac : (Nat.factorial D.branches : ℝ)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast (show 1 ≤ Nat.factorial D.branches from Nat.factorial_pos _)
  have hloc' := hloc.trans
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
  unfold ShortMemorySpatialVertexData.value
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
noncomputable def shortMemoryVertexAmplitude_of_spatialContractions
    {X H : Type*} [Fintype X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (loss : ℝ) (D : (f g : ℕ) → ShortMemorySpatialVertexData X H f g)
    (hD : ∀ f g, (D f g).HasNormalizedInputs loss) : ShortMemoryVertexAmplitude loss where
  value f g := (D f g).value
  norm_le f g _ _ := (D f g).value_bound loss (hD f g)

end TiltedIsing.Impl.RG
