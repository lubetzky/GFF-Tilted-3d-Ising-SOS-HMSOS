-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesMomentBudget
import Mathlib.Tactic

/-! # Dimensionless initial endpoint remainders (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]) -/

public section
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG

/-- The physical localized ordered amplitude at scale `u`, with its
nonroot factorial and degree-`k+1` engineering factor. -/
@[expose] noncomputable def initialEndpoint_dimensionlessRemainder
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k+1) → Fin 4) (q : RenormalizedPhysicalMomenta W α) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (u ^ (((k+1 : ℕ) : ℝ)/2 - 2) / (k.factorial : ℝ) *
    ‖infraredPhysicalRemainderFourier W k α q.quasi‖)

/-- At every positive scale below the initial scale, the actual localized
amplitude is bounded by its degree's budget with the Taylor and engineering
powers. Taking the scale to be any dyadic scale gives the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem initialEndpoint_dimensionlessRemainder_le
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (hs : s.val ≤ 1)
    (k : ℕ) (hn : 2 ≤ k+1 ∧ Even (k+1))
    (α : Fin (k+1) → Fin 4) (hb : InfraredBalancedLabels α)
    (q : RenormalizedPhysicalMomenta W α) (u : ℝ) (hu : 0 < u)
    (hq : ∀ i, momentumNorm (q.quasi i) ≤ u) :
    initialEndpoint_dimensionlessRemainder W k α q u ≤
      ENNReal.ofReal ((4 : ℝ)^(k+1) * ε.val^(k+1) *
        (u/s.val)^(((k+1 : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (k+1))) *
      initialEndpoint_degreeBudget W ε s κ (k+1) := by
  let n := k+1
  let r := initialEndpoint_subtractionOrder n
  have hr : r ≤ 2 := by unfold r initialEndpoint_subtractionOrder; split_ifs <;> omega
  have hTaylor : ‖infraredPhysicalRemainderFourier W k α q.quasi‖ ≤
      rgOrderedKernelSpatialMoment W.lattice k r * u^r := by
    by_cases h1 : k = 1
    · subst k
      simpa [r, n, initialEndpoint_subtractionOrder] using
        infraredPhysicalLocalization_quadraticGain W α hb q hu.le hq
    by_cases h3 : k = 3
    · subst k
      simpa [r, n, initialEndpoint_subtractionOrder] using
        infraredPhysicalLocalization_quarticGain W α q hu.le hq
    have h2 : k+1 ≠ 2 := by omega
    have h4 : k+1 ≠ 4 := by omega
    have hr0 : r = 0 := by simp [r, n, initialEndpoint_subtractionOrder, h2, h4]
    rw [hr0, pow_zero, mul_one]
    have hloc : infraredPhysicalLocalizationFourier W k α q.quasi = 0 := by
      have hfive : 4 ≤ k := by
        obtain ⟨m, hm⟩ := hn.2
        omega
      have aux (j : ℕ) (hj : 4 ≤ j) :
          ∀ (a : Fin (j+1) → Fin 4) (v : Fin (j+1) → ℝ × ℝ),
            infraredOrderedLocalizationFourier W.localResonantKernel j a v = 0 := by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [Nat.add_comm 4 l]
        intros
        rfl
      exact aux k hfive _ _
    rw [infraredPhysicalRemainderFourier, hloc, sub_zero]
    rw [W.physicalFourier_eq k α q]
    unfold RenormalizedQuasiparticleInteraction.fourier rgOrderedKernelFourier
      rgOrderedKernelSpatialMoment
    calc
      _ ≤ ∑' x : RGAnchoredPositionTuple k, ‖W.lattice.coefficient (k+1) α x.val‖ := by
        refine (norm_tsum_le_tsum_norm (W.fourier_summable k α q).norm).trans_eq ?_
        apply tsum_congr
        intro x
        simp [rgOrderedKernelFourierPhase, Complex.norm_exp]
      _ ≤ _ := by
        simp only [pow_zero, mul_one, tsum_fintype (f := fun a : Fin (k+1) → Fin 4 =>
          ∑' x : RGAnchoredPositionTuple k, ‖W.lattice.coefficient (k+1) a x.val‖)]
        exact Finset.single_le_sum
          (f := fun a => ∑' x : RGAnchoredPositionTuple k, ‖W.lattice.coefficient (k+1) a x.val‖)
          (fun a _ => tsum_nonneg fun x => norm_nonneg _) (Finset.mem_univ α)
  have hreserve : ((n : ℝ)^r) ≤ (4 : ℝ)^n := by
    have hn₀ : 0 ≤ (n : ℝ) := by positivity
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
    have hnexp : (n : ℝ) ≤ (2 : ℝ)^n := by
      exact_mod_cast (show n ≤ 2^n from Nat.le_of_lt Nat.lt_two_pow_self)
    calc
      _ ≤ (n : ℝ)^2 := pow_le_pow_right₀ hn₁ hr
      _ ≤ ((2 : ℝ)^n)^2 := pow_le_pow_left₀ hn₀ hnexp _
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  let e : ℝ := (n : ℝ)/2 - 2
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hε := ε.property.1
  have hs₀ := s.property
  have ha :
      (u^e / (k.factorial : ℝ) * u^r) * ((n : ℝ)/s.val)^r ≤
      (4 : ℝ)^n * ε.val^n * (u/s.val)^(e + (r : ℝ)) *
        (ε.val^(-(n : ℝ)) * s.val^e / (k.factorial : ℝ)) := by
    rw [Real.rpow_add (div_pos hu hs₀), Real.rpow_natCast,
      Real.div_rpow hu.le hs₀.le, Real.rpow_neg hε.le, Real.rpow_natCast,
      div_pow, div_pow]
    calc
      _ = (u^e / s.val^e * (u^r / s.val^r) *
          (s.val^e / (k.factorial : ℝ))) * (n : ℝ)^r := by
        field_simp
      _ ≤ (u^e / s.val^e * (u^r / s.val^r) *
          (s.val^e / (k.factorial : ℝ))) * (4 : ℝ)^n :=
        mul_le_mul_of_nonneg_left hreserve (by positivity)
      _ = _ := by field_simp
  have hm := initialEndpoint_spatialMoment_le_degreeSum W s κ hs k r hr
  unfold initialEndpoint_dimensionlessRemainder initialEndpoint_degreeBudget
  rw [dite_eq_left hn]
  change ENNReal.ofReal (u^e / (k.factorial : ℝ) * _) ≤
    ENNReal.ofReal ((4 : ℝ)^n * ε.val^n * (u/s.val)^(e + (r : ℝ))) *
      (ENNReal.ofReal (ε.val^(-(n : ℝ)) * s.val^e / (k.factorial : ℝ)) * _)
  calc
    _ ≤ ENNReal.ofReal (u^e / (k.factorial : ℝ) * u^r) *
        ENNReal.ofReal (rgOrderedKernelSpatialMoment W.lattice k r) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ u^e / (k.factorial : ℝ) * (rgOrderedKernelSpatialMoment W.lattice k r * u^r) :=
          mul_le_mul_of_nonneg_left hTaylor (by positivity)
        _ = _ := by ring
    _ ≤ ENNReal.ofReal (u^e / (k.factorial : ℝ) * u^r) *
        (ENNReal.ofReal (((n : ℝ)/s.val)^r) * _) := by
      apply mul_le_mul' le_rfl
      simpa only [n, Nat.cast_add, Nat.cast_one] using hm
    _ ≤ _ := by
      simp only [← mul_assoc]
      refine mul_le_mul' ?_ le_rfl
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ha

/-- Apply the original endpoint norm at a quarter of the prescribed
degree parameter to pay the factor four per field. -/
@[expose] noncomputable def initialEndpoint_reservedDegreeParameter
    (ε : ConditionalRGDegreeParameter) : ConditionalRGDegreeParameter :=
  ⟨ε.val / 4, by have := ε.property; constructor <;> linarith [this.1, this.2]⟩

/-- The stronger endpoint norm is exactly the weighted sum of the
original budgets. -/
theorem initialEndpoint_weightedDegreeBudget_sum
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) :
    (∑' n, (4 : ℝ≥0∞)^n * initialEndpoint_degreeBudget W ε s κ n) =
      conditionalRGInfraredEndpointNorm (initialEndpoint_reservedDegreeParameter ε) s κ W.kernel := by
  rw [← initialEndpoint_degreeBudget_sum]
  apply tsum_congr
  intro n
  unfold initialEndpoint_degreeBudget
  split_ifs with hn
  · have hε := ε.property.1
    have hs := s.property
    have hfactor :
        ((4 : ℝ)^n) * (ε.val ^ (-(n : ℝ)) * s.val ^ ((n : ℝ)/2 - 2) /
          (Nat.factorial (n-1) : ℝ)) =
        (ε.val / 4) ^ (-(n : ℝ)) * s.val ^ ((n : ℝ)/2 - 2) /
          (Nat.factorial (n-1) : ℝ) := by
      rw [Real.div_rpow hε.le (by norm_num), Real.rpow_neg hε.le,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast, Real.rpow_natCast]
      simp only [div_inv_eq_mul]
      ring
    have hcast : (4 : ℝ≥0∞)^n = ENNReal.ofReal ((4 : ℝ)^n) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [hcast, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact congrArg (fun z : ℝ => ENNReal.ofReal z *
      initialEndpoint_degreeSpatialSum W s κ n (by omega)) hfactor
  · simp

/-- The degree-uniform scale gain and summability in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
Here `u` ranges over all positive scales at most the chosen initial scale,
including every dyadic infrared scale. The same `b_n` occur in both bounds. -/
@[expose] noncomputable def InitialEndpointScaleGain
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (δ : ℝ) : Prop :=
  (∑' n, (4 : ℝ≥0∞)^n * initialEndpoint_degreeBudget W ε s κ n) ≤ ENNReal.ofReal δ ∧
  ∀ (k : ℕ), 2 ≤ k+1 → Even (k+1) →
    ∀ (α : Fin (k+1) → Fin 4), InfraredBalancedLabels α →
    ∀ (q : RenormalizedPhysicalMomenta W α) (u : ℝ), 0 < u → u ≤ s.val →
      (∀ i, momentumNorm (q.quasi i) ≤ u) →
      initialEndpoint_dimensionlessRemainder W k α q u ≤
        ENNReal.ofReal ((4 : ℝ)^(k+1) * ε.val^(k+1) *
          (u/s.val)^(((k+1 : ℕ) : ℝ)/2 - 2 + initialEndpoint_subtractionOrder (k+1))) *
        initialEndpoint_degreeBudget W ε s κ (k+1)

/-- The stronger first-step norm pays the weighted degree sum. The
pointwise decay uses the exact physical localization of the same interaction. -/
theorem initialEndpoint_scaleGain
    (W : RenormalizedQuasiparticleInteraction) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (δ : ℝ) (hs : s.val ≤ 1)
    (hW : conditionalRGInfraredEndpointNorm (initialEndpoint_reservedDegreeParameter ε)
      s κ W.kernel ≤ ENNReal.ofReal δ) :
    InitialEndpointScaleGain W ε s κ δ := by
  refine ⟨le_of_eq_of_le (initialEndpoint_weightedDegreeBudget_sum W ε s κ) hW, ?_⟩
  intro k hn he α hb q u hu _ hq
  exact initialEndpoint_dimensionlessRemainder_le W ε s κ hs k ⟨hn,he⟩ α hb q u hu hq

end TiltedIsing.Impl.RG
