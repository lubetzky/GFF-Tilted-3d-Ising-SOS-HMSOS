-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input2GreenClip
public import TiltedIsing.Impl.Dimers.Input2FourSeam

import Mathlib.Tactic

/-!
# Stage E: convergence of the tagged Green sums along a separated subsequence

The sum `taggedGreenSum w m τ₁ τ₂ x` is split against the clipped integrand `greenClip w δ x`: the
clipped part converges by the Lipschitz quadrature of `Input2GreenQuadrature`, the clipped integral
converges to the Green kernel as `δ → 0` by dominated convergence, and the remainder is controlled
by the sharp reciprocal-distance tail estimate of `Input2GreenTail`. Following Kenyon–Okounkov–
Sheffield, Dimers and amoebae, 2006 (arXiv:math-ph/0311005), §4.3, the conclusion is drawn along
sides for which all four seam grids stay at distance of order `1/m` from the two zeros.

The module also discharges the invertibility hypothesis of the four-seam formula
(`squareTorusPatternProbability_eq_fourSeam`) on such sides.
-/

public section

open Classical MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Dimers

open RG

theorem measurableSet_momentumSquare : MeasurableSet momentumSquare :=
  (isCompact_Icc.prod isCompact_Icc : IsCompact momentumSquare).isClosed.measurableSet

/-- The free Green kernel as an integral over the momentum square. -/
theorem freeGreenKernel_eq_setIntegral (w : LiquidHoneycombWeights) (x : ℤ × ℤ) :
    freeGreenKernel w x = (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume) := by
  unfold freeGreenKernel
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun k hk => freeGreenKernelIntegrand_of_not_mem w x k hk)).symm

/-- **Dominated convergence.** The integrals of the clipped Green integrand over the momentum
square converge, as the clipping level tends to zero, to the integral of the singular integrand. -/
theorem greenClip_integral_tendsto (w : LiquidHoneycombWeights) (x : ℤ × ℤ) :
    Tendsto (fun δ : ℝ => ∫ k in momentumSquare, greenClip w δ x k ∂(volume.prod volume))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun k => ‖freeGreenKernelIntegrand w x k‖)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (continuous_greenClip w δ hδ x).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ae_restrict_of_forall_mem measurableSet_momentumSquare
      (fun k hk => norm_greenClip_le w δ hδ x k hk)
  · exact (freeGreenKernel_integrand_integrable w x).norm.restrict
  · refine ae_restrict_of_forall_mem measurableSet_momentumSquare (fun k hk => ?_)
    rw [freeGreenKernelIntegrand_of_mem w x k hk]
    by_cases hz : kasteleynSymbol w k = 0
    · have : ∀ δ : ℝ, greenClip w δ x k = 0 := fun δ => by simp [greenClip, hz, clipRecip_zero]
      simp only [this, hz, inv_zero, zero_mul]
      exact tendsto_const_nhds
    · have hpos : 0 < ‖kasteleynSymbol w k‖ := norm_pos_iff.mpr hz
      apply tendsto_const_nhds.congr'
      have h1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < ‖kasteleynSymbol w k‖ :=
        nhdsWithin_le_nhds (Iio_mem_nhds hpos)
      filter_upwards [h1, self_mem_nhdsWithin] with δ hδ hδ0
      obtain ⟨t, -, -, ht, he⟩ := clipRecip_factor δ hδ0 _ hz
      simp only [greenClip, he, ht hδ.le]
      simp

theorem norm_integrand_sub_greenClip_eq (w : LiquidHoneycombWeights) (δ : ℝ) (x : ℤ × ℤ)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare) :
    ‖freeGreenKernelIntegrand w x k - greenClip w δ x k‖ =
      ‖(kasteleynSymbol w k)⁻¹ - clipRecip δ (kasteleynSymbol w k)‖ := by
  rw [freeGreenKernelIntegrand_of_mem w x k hk]
  have hn : ‖Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I (k.1 * x.1 + k.2 * x.2)
  have : (kasteleynSymbol w k)⁻¹ * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) -
      greenClip w δ x k = ((kasteleynSymbol w k)⁻¹ - clipRecip δ (kasteleynSymbol w k)) *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) := by
    simp only [greenClip]; ring
  rw [this, norm_mul, hn, mul_one]

/-- **Error bound for the tagged Green sums.** For every clipping level `δ ≤ cA`, side `m` and
offsets in `[0, 1]` for which the tagged grid is at distance at least `c / m` from both zeros, the
tagged sum differs from the free Green kernel by at most the sharp tail bound, the quadrature error
of the clipped integrand, and the clipping error of its integral. -/
theorem taggedGreenSum_error_le (w : LiquidHoneycombWeights) :
    ∃ cL cA : ℝ, 0 < cL ∧ 0 < cA ∧ ∀ (x : ℤ × ℤ) (δ : ℝ), 0 < δ → δ ≤ cA →
      ∀ (m : ℕ), 0 < m → ∀ τ₁ τ₂ : ℝ, τ₁ ∈ Set.Icc (0 : ℝ) 1 → τ₂ ∈ Set.Icc (0 : ℝ) 1 →
      ∀ c : ℝ, 0 < c →
      (∀ i < m, ∀ j < m,
        c / (m : ℝ) ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - liquidRootPlus w)) →
      (∀ i < m, ∀ j < m,
        c / (m : ℝ) ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - liquidRootMinus w)) →
      ‖taggedGreenSum w m τ₁ τ₂ x - freeGreenKernel w x‖ ≤
        2 * cL⁻¹ * ((2 / c + 12) / (m : ℝ) + 4 * (δ / cL)) +
          8 * Real.pi * greenClipLip w δ x / (m : ℝ) +
          (((2 * Real.pi) ^ 2 : ℝ)⁻¹) *
            ‖(∫ k in momentumSquare, greenClip w δ x k ∂(volume.prod volume)) -
              ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume)‖ := by
  obtain ⟨cL, cA, hcL, hcA, htail⟩ := norm_inv_sub_clipRecip_le_roots w
  refine ⟨cL, cA, hcL, hcA, ?_⟩
  intro x δ hδ hδA m hm τ₁ τ₂ hτ₁ hτ₂ c hc hp hmn
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hπ : 0 < Real.pi := Real.pi_pos
  have hr0 : 0 ≤ ((m : ℝ) ^ 2)⁻¹ := by positivity
  have hq0 : 0 ≤ (((2 * Real.pi) ^ 2 : ℝ)⁻¹) := by positivity
  set grid := pressureTaggedGrid m τ₁ τ₂ with hgrid
  set dP : ℕ → ℕ → ℝ := fun i j => momentumNorm (grid i j - liquidRootPlus w) with hdP
  set dM : ℕ → ℕ → ℝ := fun i j => momentumNorm (grid i j - liquidRootMinus w) with hdM
  set aP : ℕ → ℕ → ℝ := fun i j => if dP i j < δ / cL then (dP i j)⁻¹ else 0 with haP
  set aM : ℕ → ℕ → ℝ := fun i j => if dM i j < δ / cL then (dM i j)⁻¹ else 0 with haM
  -- pointwise tail
  have hpt : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range m,
      ‖freeGreenKernelIntegrand w x (grid i j) - greenClip w δ x (grid i j)‖ ≤
        cL⁻¹ * (aP i j + aM i j) := by
    intro i hi j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hsq := pressureTaggedGrid_mem_square m hm τ₁ τ₂ hτ₁ hτ₂ i j hi' hj'
    rw [norm_integrand_sub_greenClip_eq w δ x _ hsq]
    exact htail δ hδ hδA _ hsq
      ((div_pos hc hmR).trans_le (hp i hi' j hj')) ((div_pos hc hmR).trans_le (hmn i hi' j hj'))
  have hsumP : ((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, aP i j ≤
      (2 / c + 12) / (m : ℝ) + 4 * (δ / cL) :=
    pressureTaggedGrid_tailSum_le m hm τ₁ τ₂ (liquidRootPlus w) c (δ / cL) hc
      (by positivity) hp
  have hsumM : ((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, aM i j ≤
      (2 / c + 12) / (m : ℝ) + 4 * (δ / cL) :=
    pressureTaggedGrid_tailSum_le m hm τ₁ τ₂ (liquidRootMinus w) c (δ / cL) hc
      (by positivity) hmn
  -- first term
  have hT1 : ‖(((m : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (freeGreenKernelIntegrand w x (grid i j) - greenClip w δ x (grid i j))‖ ≤
      2 * cL⁻¹ * ((2 / c + 12) / (m : ℝ) + 4 * (δ / cL)) := by
    rw [norm_smul, Real.norm_of_nonneg hr0]
    have h1 : ‖∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (freeGreenKernelIntegrand w x (grid i j) - greenClip w δ x (grid i j))‖ ≤
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          ‖freeGreenKernelIntegrand w x (grid i j) - greenClip w δ x (grid i j)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    have h2 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          ‖freeGreenKernelIntegrand w x (grid i j) - greenClip w δ x (grid i j)‖ ≤
        cL⁻¹ * ((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, aP i j) +
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, aM i j) := by
      calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, cL⁻¹ * (aP i j + aM i j) :=
            Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
        _ = _ := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hr0
    refine h3.trans ?_
    have e : ((m : ℝ) ^ 2)⁻¹ * (cL⁻¹ * ((∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, aP i j) +
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, aM i j)) =
        cL⁻¹ * (((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, aP i j +
          ((m : ℝ) ^ 2)⁻¹ * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, aM i j) := by ring
    rw [e]
    have : 0 ≤ cL⁻¹ := inv_nonneg.mpr hcL.le
    nlinarith
  -- second term
  have hT2 := taggedGrid_complex_quadrature_error (greenClip w δ x) (greenClipLip w δ x)
    (greenClipLip_nonneg w δ hδ x) (fun p q => greenClip_sub_le w δ hδ x p q) m hm τ₁ τ₂
    hτ₁ hτ₂
  -- decomposition
  have hdecomp : taggedGreenSum w m τ₁ τ₂ x - freeGreenKernel w x =
      ((((m : ℝ) ^ 2)⁻¹ : ℝ) • ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (freeGreenKernelIntegrand w x (grid i j) - greenClip w δ x (grid i j))) +
      ((((m : ℝ) ^ 2)⁻¹ : ℝ) • (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          greenClip w δ x (grid i j)) -
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
          ∫ k in momentumSquare, greenClip w δ x k ∂(volume.prod volume)) +
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ((∫ k in momentumSquare, greenClip w δ x k ∂(volume.prod volume)) -
          ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume)) := by
    rw [freeGreenKernel_eq_setIntegral]
    unfold taggedGreenSum
    simp only [Finset.sum_sub_distrib, smul_sub]
    abel
  rw [hdecomp]
  have hT3 : ‖(((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ((∫ k in momentumSquare, greenClip w δ x k ∂(volume.prod volume)) -
          ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume))‖ =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) *
        ‖(∫ k in momentumSquare, greenClip w δ x k ∂(volume.prod volume)) -
          ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hq0]
  refine norm_add₃_le.trans ?_
  rw [hT3]
  linarith [hT1, hT2]

/-- **Stage E (conditional form).** Along every strictly increasing sequence of sides for which all
four seam grids are at distance at least `c / m` from both liquid zeros, the tagged Green sums at
all four seams converge to the free Green kernel at every lattice point. The convergence follows
Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006 (arXiv:math-ph/0311005), §4.3, with the
sharp reciprocal tail of `pressureTaggedGrid_tailSum_le` in place of their sketch. -/
theorem taggedGreenSubsequenceLimit_holds (w : LiquidHoneycombWeights) :
    TaggedGreenSubsequenceLimit w := by
  obtain ⟨cL, cA, hcL, hcA, herr⟩ := taggedGreenSum_error_le w
  intro φ hφ c hc hsep τ₁ τ₂ hτ₁ hτ₂ x
  have hτ₁' : τ₁ ∈ Set.Icc (0 : ℝ) 1 := by rcases hτ₁ with rfl | rfl <;> norm_num
  have hτ₂' : τ₂ ∈ Set.Icc (0 : ℝ) 1 := by rcases hτ₂ with rfl | rfl <;> norm_num
  have hπ : 0 < Real.pi := Real.pi_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choice of the clipping level
  set q : ℝ := (((2 * Real.pi) ^ 2 : ℝ)⁻¹) with hq
  have hq0 : 0 < q := by positivity
  set l := nhdsWithin (0 : ℝ) (Set.Ioi 0) with hl
  have hI : Tendsto (fun δ : ℝ => q * ‖(∫ k in momentumSquare, greenClip w δ x k
        ∂(volume.prod volume)) -
      ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume)‖) l (𝓝 0) := by
    have h := (((greenClip_integral_tendsto w x).sub_const
      (∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume))).norm.const_mul q)
    simpa using h
  have h2 : ∀ᶠ δ in l, q * ‖(∫ k in momentumSquare, greenClip w δ x k ∂(volume.prod volume)) -
      ∫ k in momentumSquare, freeGreenKernelIntegrand w x k ∂(volume.prod volume)‖ < ε / 4 :=
    hI.eventually (gt_mem_nhds (by positivity))
  set η : ℝ := min cA (ε * cL ^ 2 / 32) with hη
  have hηpos : 0 < η := lt_min hcA (by positivity)
  have h3 : ∀ᶠ δ in l, δ ∈ Set.Ioo 0 η := Ioo_mem_nhdsGT hηpos
  obtain ⟨δ, hδI, hδ⟩ := (h2.and h3).exists
  have hδ0 : 0 < δ := hδ.1
  have hδA : δ ≤ cA := hδ.2.le.trans (min_le_left _ _)
  have hδε : δ ≤ ε * cL ^ 2 / 32 := hδ.2.le.trans (min_le_right _ _)
  -- the quadrature and tail constants
  set K : ℝ := 2 * cL⁻¹ * (2 / c + 12) + 8 * Real.pi * greenClipLip w δ x with hK
  have hmtend : Tendsto (fun j : ℕ => (((φ j + 3 : ℕ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => Nat.le_add_right (φ j) 3) hφ.tendsto_atTop)
  have hKj : ∀ᶠ j : ℕ in atTop, K / (((φ j + 3 : ℕ)) : ℝ) < ε / 4 :=
    (tendsto_const_nhds.div_atTop hmtend).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hKj] with j hj
  rw [dist_eq_norm]
  have hmpos : 0 < ((φ j + 3 : ℕ) : ℝ) := by positivity
  have hb := herr x δ hδ0 hδA (φ j + 3) (by omega) τ₁ τ₂ hτ₁' hτ₂' c hc
    (fun i hi i' hi' => (hsep j τ₁ τ₂ hτ₁ i i').1)
    (fun i hi i' hi' => (hsep j τ₁ τ₂ hτ₁ i i').2)
  refine lt_of_le_of_lt hb ?_
  have e : 2 * cL⁻¹ * ((2 / c + 12) / (((φ j + 3 : ℕ)) : ℝ) + 4 * (δ / cL)) +
      8 * Real.pi * greenClipLip w δ x / (((φ j + 3 : ℕ)) : ℝ) =
      K / (((φ j + 3 : ℕ)) : ℝ) + 8 * δ / cL ^ 2 := by
    rw [hK]
    field_simp
    ring
  have hδ' : 8 * δ / cL ^ 2 ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [e]
  linarith

/-- On sides with all four seam grids `c / m`-separated from both zeros, the four seam-twisted
Kasteleyn matrices are invertible. This discharges the hypothesis `hdet` of
`squareTorusPatternProbability_eq_fourSeam`. -/
theorem isUnit_det_seamKasteleynMatrix_of_separated (w : LiquidHoneycombWeights) (n : ℕ)
    (c : ℝ) (hc : 0 < c)
    (hsep : ∀ τ₁ τ₂ : ℝ, (τ₁ = 0 ∨ τ₁ = 1 / 2) → ∀ i i' : ℕ,
      c / ((n + 3 : ℕ) : ℝ) ≤
          momentumNorm (pressureTaggedGrid (n + 3) τ₁ τ₂ i i' - liquidRootPlus w) ∧
        c / ((n + 3 : ℕ) : ℝ) ≤
          momentumNorm (pressureTaggedGrid (n + 3) τ₁ τ₂ i i' - liquidRootMinus w)) :
    ∀ τ : Bool × Bool, IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix n w τ)) := by
  intro τ
  obtain ⟨τ₁, hτ₁, h1⟩ := pressureTaggedTwist_realizes_seam n τ.1
  obtain ⟨τ₂, hτ₂, h2⟩ := pressureTaggedTwist_realizes_seam n τ.2
  have hτ₁' : τ₁ ∈ Set.Icc (0 : ℝ) 1 := by rcases hτ₁ with rfl | rfl <;> norm_num
  have hτ₂' : τ₂ ∈ Set.Icc (0 : ℝ) 1 := by rcases hτ₂ with rfl | rfl <;> norm_num
  have hrw : squareTorusSeamKasteleynMatrix n w τ = squareTorusTwistedKasteleynMatrix n w
      (pressureTaggedTwist n τ₁) (pressureTaggedTwist n τ₂) := by
    simp only [squareTorusSeamKasteleynMatrix, h1, h2]
  rw [hrw, squareTorusTwistedDet_eq_taggedProduct, isUnit_iff_ne_zero]
  obtain ⟨A, B, -, -, henv⟩ := kasteleynReciprocal_le_two_root_envelope w
  have hmpos : 0 < ((n + 3 : ℕ) : ℝ) := by positivity
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  obtain ⟨hp, hm⟩ := hsep τ₁ τ₂ hτ₁ i.val j.val
  exact (henv _ (pressureTaggedGrid_mem_square (n + 3) (by omega) τ₁ τ₂ hτ₁' hτ₂' i.val j.val
      i.is_lt j.is_lt) ((div_pos hc hmpos).trans_le hp) ((div_pos hc hmpos).trans_le hm)).1

/-- **Stage E, packaged.** There is a strictly increasing sequence of torus parameters `n = φ j`
such that all four seam-twisted Kasteleyn matrices are invertible, and along which the tagged Green
sums at the four seams converge to the free Green kernel at every lattice point. Any further
subsequence has the same properties. -/
theorem exists_strictMono_seamGreen_limit (w : LiquidHoneycombWeights) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ j : ℕ, ∀ τ : Bool × Bool,
        IsUnit (Matrix.det (squareTorusSeamKasteleynMatrix (φ j) w τ))) ∧
      ∀ τ₁ τ₂ : ℝ, (τ₁ = 0 ∨ τ₁ = 1 / 2) → (τ₂ = 0 ∨ τ₂ = 1 / 2) → ∀ x : ℤ × ℤ,
        Tendsto (fun j => taggedGreenSum w (φ j + 3) τ₁ τ₂ x) atTop
          (𝓝 (freeGreenKernel w x)) := by
  obtain ⟨φ, hφ, c, hc, hsep⟩ := exists_strictMono_pressureTaggedGrid_separated w
  have hsep' : ∀ j : ℕ, ∀ τ₁ τ₂ : ℝ, (τ₁ = 0 ∨ τ₁ = 1 / 2) → ∀ i i' : ℕ,
      c / ((φ j + 3 : ℕ) : ℝ) ≤
          momentumNorm (pressureTaggedGrid (φ j + 3) τ₁ τ₂ i i' - liquidRootPlus w) ∧
        c / ((φ j + 3 : ℕ) : ℝ) ≤
          momentumNorm (pressureTaggedGrid (φ j + 3) τ₁ τ₂ i i' - liquidRootMinus w) :=
    fun j τ₁ τ₂ hτ₁ i i' => hsep j τ₁ τ₂ hτ₁ i i'
  exact ⟨φ, hφ, fun j => isUnit_det_seamKasteleynMatrix_of_separated w (φ j) c hc (hsep' j),
    taggedGreenSubsequenceLimit_holds w φ hφ c hc hsep'⟩

end TiltedIsing.Impl.Dimers

end
