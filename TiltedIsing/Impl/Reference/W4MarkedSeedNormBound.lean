-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedReadNormBound
public import TiltedIsing.Impl.Reference.W4MarkedSumsZeroSelected
public import TiltedIsing.Impl.Reference.MarkedUVPositionDegreeMass
import Mathlib.Tactic

/-! # The shell-zero marked seed norm bound of the selected endpoint

The marked seed `markedUVRaw` is the sum of the bare contact readout and the readouts of the
positive coupling orders. Its dimensionless norm is bounded by the degree-priced Steiner
masses of the source-pinned UV orders, through the marked analogue of
`referencePlanar_markRelative_mass_le` in `W4MarkedReadNormBound`. -/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference.GMT20Parameters

/-- The source factor of the marked seed (the expression used in `markedUVRaw`). -/
noncomputable def markedUVSeedSourceFactor (G : AdaptedInfraredCutoffData) : ℂ :=
  (((packet7InitialRadius G / 2 * (packet7C3Parameters G).sqrtDisc : ℝ)) : ℂ)⁻¹

/-- The order measures of `markedUVRaw`, for the coupling `u`, at coupling order `r + 1`. -/
noncomputable def markedUVOrderMeasures (G : AdaptedInfraredCutoffData) (w : ℤˣ) (u : ℂ)
    (r : ℕ) : MarkedMeasures := fun f β =>
  if hf : 2 ≤ f ∧ Even f then
    nativeUVMarkedMeasure u (markedUVSeedSourceFactor G)
      (fun f hf β => markedUVOrders G w f hf.1 β) ⟨⟨f, hf⟩, r, β⟩
  else 0

/-- The bare contact family of `markedUVRaw`: it is finite, pinned, and carries only the
Steiner mass of one Dirac mass of the degree two. -/
theorem markedUVRaw_decomp (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) :
    ∃ bare : MarkedMeasures,
      (∀ f β, IsFiniteMeasure (bare f β).variation ∧
        ∀ᵐ x ∂(bare f β).variation, x (.inr 0) = 0) ∧
      (∀ (κ : ℝ) f β, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(bare f β).variation ≤
        if f = 2 then ‖markedUVSeedSourceFactor G‖ₑ *
          referencePlanar_steinerWeight κ (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) else 0) ∧
      markedUVRaw G g w = (markedUVRead G bare).add
        (JetKernel.tsum fun r : ℕ => markedUVRead G
          (markedUVOrderMeasures G w (g / ((packet7C3Parameters G).discriminant : ℂ)) r)) := by
  unfold markedUVRaw
  refine ⟨_, ?_, ?_, rfl⟩
  · intro f β
    split
    · split_ifs
      · rw [VectorMeasure.variation_dirac]
        exact ⟨Measure.smul_finite _ enorm_ne_top, Measure.ae_smul_measure (by simp) _⟩
      · simp only [VectorMeasure.variation_zero]
        exact ⟨inferInstance, by simp⟩
    · simp only [VectorMeasure.variation_zero]
      exact ⟨inferInstance, by simp⟩
  · intro κ f β
    split
    · rename_i β'
      rw [if_pos rfl]
      by_cases hβ : β' = nativePositionLocalPairColors (decide (w = 1))
      · rw [if_pos hβ, VectorMeasure.variation_dirac, lintegral_smul_measure,
          lintegral_dirac' _ (referencePlanar_steinerWeight_measurable κ), smul_eq_mul]
        exact le_of_eq rfl
      · rw [if_neg hβ]
        simp only [VectorMeasure.variation_zero, lintegral_zero_measure]
        exact bot_le
    · simp only [VectorMeasure.variation_zero, lintegral_zero_measure]
      exact bot_le

theorem markedUVOrderMeasures_of_pos (G : AdaptedInfraredCutoffData) (w : ℤˣ) (u : ℂ) (r f : ℕ)
    (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
    markedUVOrderMeasures G w u r f β =
      (u ^ (r + 1) * markedUVSeedSourceFactor G) • markedUVOrders G w f hf.1 β (r + 1) := by
  unfold markedUVOrderMeasures
  rw [dif_pos hf]
  rfl

theorem markedUVOrderMeasures_of_neg (G : AdaptedInfraredCutoffData) (w : ℤˣ) (u : ℂ) (r f : ℕ)
    (hf : ¬ (2 ≤ f ∧ Even f)) (β : Fin f → Bool × Bool) :
    markedUVOrderMeasures G w u r f β = 0 := by
  unfold markedUVOrderMeasures
  rw [dif_neg hf]

theorem markedUVOrderMeasures_pinned (G : AdaptedInfraredCutoffData) (w : ℤˣ) (u : ℂ) (r f : ℕ)
    (β : Fin f → Bool × Bool) :
    IsFiniteMeasure (markedUVOrderMeasures G w u r f β).variation ∧
      ∀ᵐ x ∂(markedUVOrderMeasures G w u r f β).variation, x (.inr 0) = 0 := by
  by_cases hf : 2 ≤ f ∧ Even f
  · rw [markedUVOrderMeasures_of_pos G w u r f hf β, VectorMeasure.variation_smul]
    have := markedUVOrders_isFiniteMeasure G w f hf β r
    exact ⟨Measure.smul_finite _ enorm_ne_top,
      Measure.ae_smul_measure (markedUVOrders_source_pin_ae G w f hf β r) _⟩
  · rw [markedUVOrderMeasures_of_neg G w u r f hf β]
    simp only [VectorMeasure.variation_zero]
    exact ⟨inferInstance, by simp⟩

/-- The Steiner mass of a positive order measure is the coupling monomial and source factor
times the Steiner mass of the UV order. -/
theorem markedUVOrderMeasures_mass (G : AdaptedInfraredCutoffData) (w : ℤˣ) (u : ℂ) (r f : ℕ)
    (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) (κ : ℝ) :
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂(markedUVOrderMeasures G w u r f β).variation =
      ‖u ^ (r + 1) * markedUVSeedSourceFactor G‖ₑ *
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(markedUVOrders G w f hf.1 β (r + 1)).variation := by
  rw [markedUVOrderMeasures_of_pos G w u r f hf β, VectorMeasure.variation_smul,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  rfl

/-- The norm of the readout of a family of finite pinned marked measures is at most the
degree-weighted Steiner masses of the measures, with the sampler row constant to the power
`n + 3` and the square of the chart distortion at degree `n + 2`. -/
theorem markedUVRead_normAt_le_of_pinned (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures)
    (hfin : ∀ f β, IsFiniteMeasure (μ f β).variation)
    (hpin : ∀ f β, ∀ᵐ x ∂(μ f β).variation, x (.inr 0) = 0)
    (κ κBase κJet σ ρ L : ℝ) (hκ : 0 ≤ κ) (hκJet : 0 ≤ κJet) (hσ : 0 ≤ σ) (hL : 1 ≤ L)
    (hChart : ‖((nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm).toContinuousLinearMap‖ ≤ L)
    (hExponent : Real.sqrt L * κ ≤ κBase)
    (hJetExponent : κJet * Real.sqrt σ ≤ 2 * κ) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x
        (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0 (x - rgIntegerDisplacement z)‖ₑ) ≤ B) :
    (markedUVRead G μ).normAt κJet ρ σ ≤
      ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * σ ^ (((n : ℝ) + 2) / 2 - 2)) *
        (‖(packet7C3SeedPhysicalFactor G (n + 1 + 1) : ℂ)‖ₑ *
          (B ^ (n + 1 + 2) * ENNReal.ofReal (L ^ 2) *
            ∑ β : Fin (n + 1 + 1) → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight κBase x ∂(μ (n + 1 + 1) β).variation)) := by
  refine (markedUVRead_normAt_le G μ κJet ρ σ).trans
    (ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  have := hfin (n + 1 + 1) β
  exact markedUVSourcePositionRowOf_le_of_pinned G (n + 1) κ κBase κJet σ L hκ hκJet hσ hL
    hChart hExponent hJetExponent _ (markedUV_f54Kernel_measurable G) B hB hrow _
    (hpin (n + 1 + 1) β)

/-- The degree weight of the marked readout, `ρ^f σ^(f/2-2)` times the physical field factor
times the sampler row constant to the power `f + 1`, is at most a constant times `a^f`, as
soon as the price `a` dominates `ρ σ B₀ / s₀`. -/
theorem markedUV_degreeWeight_le (σ ρ B0 s0 a : ℝ) (hσ : 0 < σ) (hρ : 0 ≤ ρ) (hB0 : 0 ≤ B0)
    (hs0 : 0 < s0) (ha : ρ * σ * B0 / s0 ≤ a) (n : ℕ) :
    ENNReal.ofReal (ρ ^ (n + 2) * σ ^ (((n : ℝ) + 2) / 2 - 2)) *
        (‖((s0 ^ 2 * (Real.sqrt σ / s0) ^ (n + 1 + 1) : ℝ) : ℂ)‖ₑ *
          ENNReal.ofReal B0 ^ (n + 1 + 2)) ≤
      ENNReal.ofReal (B0 * s0 ^ 2 / σ ^ 2) * ENNReal.ofReal (a ^ (n + 1 + 1)) := by
  have hq : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  have hfac : 0 ≤ s0 ^ 2 * (Real.sqrt σ / s0) ^ (n + 1 + 1) := by positivity
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hfac, ← ENNReal.ofReal_pow hB0,
    ← ENNReal.ofReal_mul hfac, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hrpow : σ ^ (((n : ℝ) + 2) / 2 - 2) = (Real.sqrt σ) ^ (n + 2) / σ ^ 2 := by
    rw [Real.rpow_sub hσ, show (((n : ℝ) + 2) / 2) = (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_mul hσ.le, Real.rpow_natCast]
    rw [← Real.sqrt_eq_rpow, Real.rpow_two]
  rw [hrpow]
  have hσq : σ = Real.sqrt σ ^ 2 := (Real.sq_sqrt hσ.le).symm
  have heq : ρ ^ (n + 2) * (Real.sqrt σ ^ (n + 2) / σ ^ 2) *
      (s0 ^ 2 * (Real.sqrt σ / s0) ^ (n + 1 + 1) * B0 ^ (n + 1 + 2)) =
      B0 * s0 ^ 2 / σ ^ 2 * (ρ * σ * B0 / s0) ^ (n + 1 + 1) := by
    generalize Real.sqrt σ = q at hσq hq ⊢
    subst hσq
    field_simp
    ring
  rw [heq]
  gcongr

/-- The readout of a family concentrated in the degree two has the norm of its degree-two
term. -/
theorem markedUVRead_normAt_le_of_degreeTwo (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures)
    (hfin : ∀ f β, IsFiniteMeasure (μ f β).variation)
    (hpin : ∀ f β, ∀ᵐ x ∂(μ f β).variation, x (.inr 0) = 0)
    (κ κBase κJet σ ρ L : ℝ) (hκ : 0 ≤ κ) (hκJet : 0 ≤ κJet) (hσ : 0 ≤ σ) (hL : 1 ≤ L)
    (hChart : ‖((nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm).toContinuousLinearMap‖ ≤ L)
    (hExponent : Real.sqrt L * κ ≤ κBase)
    (hJetExponent : κJet * Real.sqrt σ ≤ 2 * κ) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x
        (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0 (x - rgIntegerDisplacement z)‖ₑ) ≤ B)
    (K : ℝ≥0∞) (hK : ∀ f β, ∫⁻ x, referencePlanar_steinerWeight κBase x ∂(μ f β).variation ≤
      if f = 2 then K else 0) :
    (markedUVRead G μ).normAt κJet ρ σ ≤
      ENNReal.ofReal (ρ ^ (0 + 2) * σ ^ ((((0 : ℕ) : ℝ) + 2) / 2 - 2)) *
        (‖(packet7C3SeedPhysicalFactor G (0 + 1 + 1) : ℂ)‖ₑ *
          (B ^ (0 + 1 + 2) * ENNReal.ofReal (L ^ 2) *
            ((Fintype.card (Fin (0 + 1 + 1) → Bool × Bool) : ℝ≥0∞) * K))) := by
  refine (markedUVRead_normAt_le_of_pinned G μ hfin hpin κ κBase κJet σ ρ L hκ hκJet hσ hL
    hChart hExponent hJetExponent B hB hrow).trans ?_
  calc _ ≤ ∑' n : ℕ, if n = 0 then ENNReal.ofReal (ρ ^ (0 + 2) * σ ^ ((((0 : ℕ) : ℝ) + 2) / 2 - 2)) *
        (‖(packet7C3SeedPhysicalFactor G (0 + 1 + 1) : ℂ)‖ₑ *
          (B ^ (0 + 1 + 2) * ENNReal.ofReal (L ^ 2) *
            ((Fintype.card (Fin (0 + 1 + 1) → Bool × Bool) : ℝ≥0∞) * K))) else 0 := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        by_cases hn : n = 0
        · subst hn
          rw [if_pos rfl]
          refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
          calc _ ≤ ∑ β : Fin (0 + 1 + 1) → Bool × Bool, K :=
                Finset.sum_le_sum fun β _ => (hK _ β).trans (le_of_eq (if_pos rfl))
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        · rw [if_neg hn]
          have h0 : ∑ β : Fin (n + 1 + 1) → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight κBase x ∂(μ (n + 1 + 1) β).variation = 0 := by
            refine Finset.sum_eq_zero fun β _ => le_antisymm ((hK _ β).trans ?_) bot_le
            rw [if_neg (by omega)]
          rw [h0, mul_zero, mul_zero, mul_zero]
    _ = _ := tsum_ite_eq _ _

/-- One degree of one coupling order: the readout bound, with the physical factor and the
degree weight, is at most the priced Steiner mass of the UV order, times the coupling
monomial and a constant. -/
theorem markedUVOrderMeasures_term_le (G : AdaptedInfraredCutoffData) (w : ℤˣ) (u : ℂ)
    (r n : ℕ) (κBase ρ L B0 a : ℝ) (hρ : 0 ≤ ρ) (hB0 : 0 ≤ B0)
    (ha : ρ * infraredScale G.shell 0 * B0 / (packet7InitialRadius G / 2) ≤ a) :
    ENNReal.ofReal (ρ ^ (n + 2) * infraredScale G.shell 0 ^ (((n : ℝ) + 2) / 2 - 2)) *
        (‖(packet7C3SeedPhysicalFactor G (n + 1 + 1) : ℂ)‖ₑ *
          (ENNReal.ofReal B0 ^ (n + 1 + 2) * ENNReal.ofReal (L ^ 2) *
            ∑ β : Fin (n + 1 + 1) → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
                (markedUVOrderMeasures G w u r (n + 1 + 1) β).variation)) ≤
      ENNReal.ofReal (‖u‖ ^ (r + 1)) *
        (ENNReal.ofReal (B0 * (packet7InitialRadius G / 2) ^ 2 / infraredScale G.shell 0 ^ 2) *
          ENNReal.ofReal (L ^ 2) * ‖markedUVSeedSourceFactor G‖ₑ *
          (if hf : 2 ≤ n + 1 + 1 ∧ Even (n + 1 + 1) then
            ENNReal.ofReal (a ^ (n + 1 + 1)) * ∑ β : Fin (n + 1 + 1) → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
                (markedUVOrders G w (n + 1 + 1) hf.1 β (r + 1)).variation
          else 0)) := by
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have hs0 : 0 < packet7InitialRadius G / 2 := packet7C3PositionScale_pos G
  by_cases hf : 2 ≤ n + 1 + 1 ∧ Even (n + 1 + 1)
  · rw [dif_pos hf]
    have hmass : ∑ β : Fin (n + 1 + 1) → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
          (markedUVOrderMeasures G w u r (n + 1 + 1) β).variation =
        ENNReal.ofReal (‖u‖ ^ (r + 1)) * ‖markedUVSeedSourceFactor G‖ₑ *
          ∑ β : Fin (n + 1 + 1) → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
              (markedUVOrders G w (n + 1 + 1) hf.1 β (r + 1)).variation := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [markedUVOrderMeasures_mass G w u r _ hf β, enorm_mul, enorm_pow, ← ofReal_norm]
      simp only [ofReal_norm, ENNReal.ofReal_pow (norm_nonneg u)]
    have hw := markedUV_degreeWeight_le (infraredScale G.shell 0) ρ B0
      (packet7InitialRadius G / 2) a hσ hρ hB0 hs0 ha n
    rw [hmass]
    calc _ = (ENNReal.ofReal (ρ ^ (n + 2) * infraredScale G.shell 0 ^ (((n : ℝ) + 2) / 2 - 2)) *
          (‖(packet7C3SeedPhysicalFactor G (n + 1 + 1) : ℂ)‖ₑ * ENNReal.ofReal B0 ^ (n + 1 + 2))) *
          (ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (‖u‖ ^ (r + 1)) * ‖markedUVSeedSourceFactor G‖ₑ *
            ∑ β : Fin (n + 1 + 1) → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
                (markedUVOrders G w (n + 1 + 1) hf.1 β (r + 1)).variation)) := by ring
      _ ≤ (ENNReal.ofReal (B0 * (packet7InitialRadius G / 2) ^ 2 / infraredScale G.shell 0 ^ 2) *
          ENNReal.ofReal (a ^ (n + 1 + 1))) *
          (ENNReal.ofReal (L ^ 2) * (ENNReal.ofReal (‖u‖ ^ (r + 1)) * ‖markedUVSeedSourceFactor G‖ₑ *
            ∑ β : Fin (n + 1 + 1) → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
                (markedUVOrders G w (n + 1 + 1) hf.1 β (r + 1)).variation)) :=
        mul_le_mul' hw le_rfl
      _ = _ := by ring
  · rw [dif_neg hf]
    have hzero : ∑ β : Fin (n + 1 + 1) → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
          (markedUVOrderMeasures G w u r (n + 1 + 1) β).variation = 0 := by
      refine Finset.sum_eq_zero fun β _ => ?_
      rw [markedUVOrderMeasures_of_neg G w u r _ hf β]
      simp only [VectorMeasure.variation_zero, lintegral_zero_measure]
    rw [hzero]
    simp

/-- The readouts of all positive coupling orders have total norm bounded by the degree-priced
Steiner mass of the source-pinned UV orders. -/
theorem markedUVOrders_normAt_tsum_le (G : AdaptedInfraredCutoffData) (w : ℤˣ) (u : ℂ)
    (κ κBase κJet ρ L B0 a C : ℝ) (hκ : 0 ≤ κ) (hκJet : 0 ≤ κJet) (hL : 1 ≤ L)
    (hChart : ‖((nativeUVC3PositionEquiv (packet7C3Parameters G)
      (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm).toContinuousLinearMap‖ ≤ L)
    (hExponent : Real.sqrt L * κ ≤ κBase)
    (hJetExponent : κJet * Real.sqrt (infraredScale G.shell 0) ≤ 2 * κ)
    (hB0 : 0 ≤ B0) (hρ : 0 ≤ ρ)
    (hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x
        (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0 (x - rgIntegerDisplacement z)‖ₑ) ≤
        ENNReal.ofReal B0)
    (ha : ρ * infraredScale G.shell 0 * B0 / (packet7InitialRadius G / 2) ≤ a)
    (hMass : (∑' r : ℕ, ENNReal.ofReal (‖u‖ ^ (r + 1)) *
        ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (a ^ f) * ∑ β : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
              (markedUVOrders G w f hf.1 β (r + 1)).variation
        else 0) ≤ ENNReal.ofReal (C * ‖u‖)) :
    (∑' r : ℕ, (markedUVRead G (markedUVOrderMeasures G w u r)).normAt κJet ρ
        (infraredScale G.shell 0)) ≤
      ENNReal.ofReal (B0 * (packet7InitialRadius G / 2) ^ 2 / infraredScale G.shell 0 ^ 2) *
        ENNReal.ofReal (L ^ 2) * ‖markedUVSeedSourceFactor G‖ₑ * ENNReal.ofReal (C * ‖u‖) := by
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  let K : ℝ≥0∞ := ENNReal.ofReal (B0 * (packet7InitialRadius G / 2) ^ 2 /
    infraredScale G.shell 0 ^ 2) * ENNReal.ofReal (L ^ 2) * ‖markedUVSeedSourceFactor G‖ₑ
  let gr (r f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f ∧ Even f then
    ENNReal.ofReal (a ^ f) * ∑ β : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κBase x ∂
        (markedUVOrders G w f hf.1 β (r + 1)).variation else 0
  have hper (r : ℕ) : (markedUVRead G (markedUVOrderMeasures G w u r)).normAt κJet ρ
      (infraredScale G.shell 0) ≤ ENNReal.ofReal (‖u‖ ^ (r + 1)) * (K * ∑' f, gr r f) := by
    refine (markedUVRead_normAt_le_of_pinned G (markedUVOrderMeasures G w u r) (fun f β =>
      (markedUVOrderMeasures_pinned G w u r f β).1) (fun f β =>
      (markedUVOrderMeasures_pinned G w u r f β).2) κ κBase κJet _ ρ L hκ hκJet hσ.le hL
      hChart hExponent hJetExponent _ ENNReal.ofReal_ne_top hrow).trans ?_
    calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (‖u‖ ^ (r + 1)) * (K * gr r (n + 1 + 1)) :=
          ENNReal.tsum_le_tsum fun n =>
            markedUVOrderMeasures_term_le G w u r n κBase ρ L B0 a hρ hB0 ha
      _ = ENNReal.ofReal (‖u‖ ^ (r + 1)) * (K * ∑' n : ℕ, gr r (n + 1 + 1)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => n + 1 + 1)
            (fun a b h => by simpa using h) (gr r)))
  calc _ ≤ ∑' r : ℕ, ENNReal.ofReal (‖u‖ ^ (r + 1)) * (K * ∑' f, gr r f) :=
        ENNReal.tsum_le_tsum hper
    _ = K * ∑' r : ℕ, ENNReal.ofReal (‖u‖ ^ (r + 1)) * ∑' f, gr r f := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun r => ?_
        ring
    _ ≤ K * ENNReal.ofReal (C * ‖u‖) := mul_le_mul' le_rfl hMass

/-- The marked seed of any adapted infrared datum has a finite norm at shell zero, uniformly
on a coupling disc and for all Steiner exponents below a threshold, at every degree weight. -/
theorem markedUVRaw_normAt_bound (G : AdaptedInfraredCutoffData) (w : ℤˣ) (ρ : ℝ)
    (hρ : 0 < ρ) :
    ∃ η r M : ℝ, 0 < η ∧ 0 < r ∧ 0 ≤ M ∧
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ η → ∀ g ∈ ball (0 : ℂ) r,
        (markedUVRaw G g w).normAt κ ρ (infraredScale G.shell 0) ≤ ENNReal.ofReal M := by
  classical
  have hσ : 0 < infraredScale G.shell 0 := div_pos G.shell.dStar.property (by positivity)
  have hs0 : 0 < packet7InitialRadius G / 2 := packet7C3PositionScale_pos G
  have hdisc : 0 < (packet7C3Parameters G).discriminant := (packet7C3Parameters G).discriminant_pos'
  obtain ⟨CS, cS, hCS, hcS, hrowS⟩ := markedUV_f54Sampler_row_bound G
  let σ := infraredScale G.shell 0
  let B0 : ℝ := (2 + 48 / (cS * Real.sqrt σ / 2) ^ 4) * CS
  have hB0 : 0 ≤ B0 := by positivity
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G)
    (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm
  let L : ℝ := max 1 ‖e.toContinuousLinearMap‖
  have hL : 1 ≤ L := le_max_left _ _
  have hChart : ‖e.toContinuousLinearMap‖ ≤ L := le_max_right _ _
  let a : ℝ := max 1 (ρ * σ * B0 / (packet7InitialRadius G / 2))
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha : ρ * σ * B0 / (packet7InitialRadius G / 2) ≤ a := le_max_right _ _
  obtain ⟨κm, d, Cm, hκm, hd, hCm, hMass⟩ :=
    markedUVOrders_jointPlaneMass_degreePriced_on_compact G w a ha1
  let κBase : ℝ := κm / 2
  let K : ℝ≥0∞ := ‖markedUVSeedSourceFactor G‖ₑ *
    referencePlanar_steinerWeight κBase (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
  let T0 : ℝ≥0∞ := ENNReal.ofReal (ρ ^ (0 + 2) * σ ^ ((((0 : ℕ) : ℝ) + 2) / 2 - 2)) *
        (‖(packet7C3SeedPhysicalFactor G (0 + 1 + 1) : ℂ)‖ₑ *
          (ENNReal.ofReal B0 ^ (0 + 1 + 2) * ENNReal.ofReal (L ^ 2) *
            ((Fintype.card (Fin (0 + 1 + 1) → Bool × Bool) : ℝ≥0∞) * K)))
  let Ko : ℝ≥0∞ := ENNReal.ofReal (B0 * (packet7InitialRadius G / 2) ^ 2 / σ ^ 2) *
        ENNReal.ofReal (L ^ 2) * ‖markedUVSeedSourceFactor G‖ₑ
  have hK : K ≠ ⊤ := by
    refine ENNReal.mul_ne_top enorm_ne_top ?_
    exact ENNReal.ofReal_ne_top
  have hT0 : T0 ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top (by simp) hK)))
  have hKo : Ko ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) enorm_ne_top
  have hKd : Ko * ENNReal.ofReal (Cm * d) ≠ ⊤ :=
    ENNReal.mul_ne_top hKo ENNReal.ofReal_ne_top
  refine ⟨min (cS / 2) (κm / (Real.sqrt L * Real.sqrt σ)), d * (packet7C3Parameters G).discriminant,
    T0.toReal + (Ko * ENNReal.ofReal (Cm * d)).toReal, lt_min (by positivity) (by positivity),
    by positivity, by positivity, ?_⟩
  intro κ hκ0 hκη g hg
  have hu : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ≤ d := by
    have hgn : ‖g‖ < d * (packet7C3Parameters G).discriminant := mem_ball_zero_iff.mp hg
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hdisc.le, div_le_iff₀ hdisc]
    exact hgn.le
  let κSt : ℝ := κ * Real.sqrt σ / 2
  have hκSt : 0 ≤ κSt := by positivity
  have hκc : κ ≤ cS / 2 := hκη.trans (min_le_left _ _)
  have hκm' : κ * (Real.sqrt L * Real.sqrt σ) ≤ κm := by
    have := hκη.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hrow : ∀ x : ℝ × ℝ, (∑' z : ℤ × ℤ,
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κSt x (rgIntegerDisplacement z)) *
        ‖(jetF54SamplingKernel G).kernel G.shell 0 (x - rgIntegerDisplacement z)‖ₑ) ≤
        ENNReal.ofReal B0 := fun x => hrowS κSt hκSt (by
          have := Real.sqrt_nonneg σ
          show κ * Real.sqrt σ / 2 ≤ cS * Real.sqrt σ / 4
          nlinarith) x
  have hExp : Real.sqrt L * κSt ≤ κBase := by
    show Real.sqrt L * (κ * Real.sqrt σ / 2) ≤ κm / 2
    nlinarith
  have hJet : κ * Real.sqrt σ ≤ 2 * κSt := le_of_eq (by show _ = 2 * (κ * Real.sqrt σ / 2); ring)
  obtain ⟨bare, hbare, hbmass, heq⟩ := markedUVRaw_decomp G g w
  rw [heq]
  have hbareBound := markedUVRead_normAt_le_of_degreeTwo G bare (fun f β => (hbare f β).1)
    (fun f β => (hbare f β).2) κSt κBase κ σ ρ L hκSt hκ0 hσ.le hL hChart hExp hJet
    (ENNReal.ofReal B0) ENNReal.ofReal_ne_top hrow K (fun f β => hbmass κBase f β)
  have hordBound := markedUVOrders_normAt_tsum_le G w (g / ((packet7C3Parameters G).discriminant : ℂ))
    κSt κBase κ ρ L B0 a Cm hκSt hκ0 hL hChart hExp hJet hB0 hρ.le hrow ha (hMass _ hu)
  refine (JetKernel.add_normAt_le _ _ κ ρ σ hσ.le).trans ?_
  refine (add_le_add hbareBound ((JetKernel.tsum_normAt_le _ κ ρ σ).trans hordBound)).trans ?_
  have hmono : Ko * ENNReal.ofReal (Cm * ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖) ≤
      Ko * ENNReal.ofReal (Cm * d) :=
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by nlinarith))
  refine (add_le_add le_rfl hmono).trans ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hT0, ENNReal.ofReal_toReal hKd]

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- The marked seed norm bound of the shell-zero marked sums, proved for every selected chart,
every sign and every degree weight. -/
theorem packet7W4_markedSeedNormBound (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) : MarkedSeedNormBound P i w :=
  fun ρ hρ => markedUVRaw_normAt_bound (packet7C3SelectedChart P i) w ρ hρ

/-- The shell-zero marked sums of the selected physical endpoints, unconditionally. -/
theorem packet7W4_markedSums_zero_selected (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) :
    ∃ r > 0, ∀ g ∈ ball (0 : ℂ) r,
      MarkedSums (packet7C3SelectedChart P i)
        (fun z => selectedOrdinaryUVEndpoint P i z)
        (packet7C3SelectedMarkedUVEndpoint (packet7C3SelectedChart P i)) g w 0 :=
  packet7W4_markedSums_zero_selected_of_markedSeedNormBound P i w
    (packet7W4_markedSeedNormBound P i w)

end TiltedIsing.Impl.Reference.Packet7R1
