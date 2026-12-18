-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryJoinedReserve
public import TiltedIsing.Impl.RG.RouteBOrdinarySeedFixedRate
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentBudget

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

private theorem routeB_fixed_degreeSum_mono_price {a A : ℝ} (ha : 0 ≤ a) (hA : a ≤ A)
    (rows : ℕ → ℝ≥0∞) :
    (∑' f : ℕ, ENNReal.ofReal a^f * rows f) ≤ ∑' f : ℕ, ENNReal.ofReal A^f * rows f :=
  ENNReal.tsum_le_tsum fun f => mul_le_mul' (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hA) _) le_rfl

private theorem routeB_fixed_joined_le_add_variation
    (G : AdaptedInfraredCutoffData) (κ d τ η L C c : ℝ)
    (hd : 0 ≤ d) (hτ : 0 ≤ τ) (hL : 1 ≤ L)
    (hEta : Real.sqrt L * τ ≤ η)
    (hMap : ‖(nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
      (packet7C3PositionScale_pos G)).symm.toContinuousLinearMap‖ ≤ L)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (ζ : ℂ)
    (hJoin :
      let s := infraredScale G.shell 0
      let B := ENNReal.ofReal ((2 + 48 / (c * Real.sqrt s / 2)^4) * C)
      let μ := referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)
      let X := packet7C3SampledOrdinarySeed G ν ζ
      wickJoinedNormAt X κ d s ≤ X.normAt κ d s +
        ∑' n : ℕ, ENNReal.ofReal ((2*d)^(n+2) * s^((n+2 : ℝ)/2-2)) *
          ∑ l : Fin (n+2) → Fin 4, B^(n+2) *
            ∫⁻ x, referencePlanar_steinerWeight τ x ∂(μ (n+1) l).variation) :
    let s := infraredScale G.shell 0
    let X := packet7C3SampledOrdinarySeed G ν ζ
    wickJoinedNormAt X κ d s ≤ X.normAt κ d s +
      (ENNReal.ofReal (s^(-2 : ℝ)) * ENNReal.ofReal (L^2)) *
      (∑' f, (ENNReal.ofReal (2*d*Real.sqrt s) *
          ENNReal.ofReal ((2 + 48/(c * Real.sqrt s/2)^4)*C))^f *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight η x ∂(ν f α).variation) := by
  exact hJoin.trans (add_le_add le_rfl (routeB_ordinaryPhysicalJoinedDegreeBudget_le G ν _
    hd hτ hL hEta hMap))

/-- Choose one spatial rate cap before the member and absorb both the
trimmed norm and the high-degree joined norm into one planar degree price. -/
theorem routeB_sampledOrdinarySeed_joinedNorm_fixedRate_of_caps
    (σ T L η κ τ : ℝ) (hσ : 0 < σ) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hκ : 0 < κ) (hτ : 0 ≤ τ)
    (hcap : κ ≤ (@packet7C3PhaseFree_endpointMark_normAt_le_of_variation
      coefficientRgReferenceSampler).choose_spec.choose)
    (hlocal : κ * Real.sqrt σ ≤ (@packet7C3PhaseFree_endpointMark_normAt_le_of_variation
      coefficientRgReferenceSampler).choose_spec.choose_spec.choose_spec.choose * Real.sqrt σ / 4)
    (hweight : Real.sqrt (max 1 (T / σ)) * (κ * Real.sqrt σ) ≤ η)
    (hjoin : τ ≤ (@routeB_ordinaryTrim_joinedNormAt_le_variation
      coefficientRgReferenceSampler).choose_spec.choose * Real.sqrt σ / 4)
    (hrate : κ * Real.sqrt σ ≤ 2 * τ) (heta : Real.sqrt L * τ ≤ η) :
    ∀ d : ℝ, 0 < d →
      ∃ a > 0, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
        ∀ (G : AdaptedInfraredCutoffData), infraredScale G.shell 0 = σ →
          ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ T →
          ‖(nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
            (packet7C3PositionScale_pos G)).symm.toContinuousLinearMap‖ ≤ L →
          ∀ (ν : (f : ℕ) → (Fin f → Bool × Bool) →
            VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (ζ : ℂ), ‖ζ-1‖ ≤ 1/2 →
          ‖ζ⁻¹‖ ≤ 2 →
          (∀ α, ν 0 α = 0) → (∀ f α, IsFiniteMeasure (ν f α).variation) →
          (∀ f (hf : 2 ≤ f) α, ∀ᵐ x ∂(ν f α).variation, x (.inl ⟨0, by omega⟩) = 0) →
          wickJoinedNormAt (packet7C3SampledOrdinarySeed G ν ζ) κ d σ ≤
            M * ∑' f, ENNReal.ofReal a^f *
              ∑ α, ∫⁻ x, referencePlanar_steinerWeight η x ∂(ν f α).variation := by
  obtain ⟨a₀, ha₀, C₀, hC₀, hTrim⟩ :=
    routeB_sampledOrdinarySeed_norm_fixedRate_of_caps σ T κ η hσ hT hκ hcap hlocal hweight
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  let j := @routeB_ordinaryTrim_joinedNormAt_le_variation coefficientRgReferenceSampler
  let C := j.choose
  let c := j.choose_spec.choose
  obtain ⟨hC, hc, hJoin⟩ := j.choose_spec.choose_spec
  intro d hd
  let B := (2 + 48 / (c * Real.sqrt σ / 2)^4)*C
  have hB : 0 < B := by positivity
  let a₁ := 2*d*Real.sqrt σ*B
  have ha₁ : 0 < a₁ := by positivity
  let a := max (a₀ d) a₁
  let M := ENNReal.ofReal C₀ + (ENNReal.ofReal (σ^(-2 : ℝ)) * ENNReal.ofReal (L^2))
  refine ⟨a, (ha₀ d hd).trans_le (le_max_left ..), M, by dsimp [M]; finiteness, ?_⟩
  intro G hs hT' hMap ν ζ hζ hInv hZero hFin hPin
  have hτcap : τ ≤ c * Real.sqrt (infraredScale G.shell 0) / 4 := by
    rw [hs]
    exact hjoin
  have hRate : κ * Real.sqrt (infraredScale G.shell 0) ≤ 2*τ := by
    rw [hs]
    exact hrate
  have hEta : Real.sqrt L * τ ≤ η := heta
  let μ := referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)
  obtain ⟨hFin', hPin'⟩ := routeB_ordinaryPhysicalSupports G ν hFin hPin
  have h := hJoin G.shell (coefficientRgReferenceSampler_valid G 0) hκ.le hτ hd.le
    hτcap hRate G.shell.p 0 ζ μ hInv hFin' hPin'
  let X := packet7C3SampledOrdinarySeed G ν ζ
  have hW := routeB_fixed_joined_le_add_variation G κ d τ η L C c
    hd.le hτ hL hEta hMap ν ζ h
  dsimp only at hW
  rw [hs] at hW
  have hPrice : ENNReal.ofReal (2*d*Real.sqrt σ) * ENNReal.ofReal B = ENNReal.ofReal a₁ :=
    (ENNReal.ofReal_mul (by positivity)).symm
  change wickJoinedNormAt X κ d σ ≤ X.normAt κ d σ +
    (ENNReal.ofReal (σ^(-2 : ℝ)) * ENNReal.ofReal (L^2)) *
      (∑' f, (ENNReal.ofReal (2*d*Real.sqrt σ) * ENNReal.ofReal B)^f *
        ∑ α, ∫⁻ x, referencePlanar_steinerWeight η x ∂(ν f α).variation) at hW
  rw [hPrice] at hW
  let rows (f : ℕ) := ∑ α, ∫⁻ x, referencePlanar_steinerWeight η x ∂(ν f α).variation
  have hLow : X.normAt κ d σ ≤ ENNReal.ofReal C₀ * ∑' f, ENNReal.ofReal a^f * rows f :=
    (item4_normAt_le_of_weights X le_rfl hd.le le_rfl hσ).trans
      ((hTrim d hd G hs hT' ν hZero hFin hPin ζ hζ).2.trans
        (mul_le_mul' le_rfl (by
          simpa only [ENNReal.ofReal_pow (ha₀ d hd).le, rows]
            using routeB_fixed_degreeSum_mono_price (ha₀ d hd).le (le_max_left (a₀ d) a₁) rows)))
  have hDegree : (∑' f, ENNReal.ofReal a₁^f * rows f) ≤
      ∑' f, ENNReal.ofReal a^f * rows f :=
    routeB_fixed_degreeSum_mono_price ha₁.le (le_max_right (a₀ d) a₁) rows
  let M₁ : ℝ≥0∞ := ENNReal.ofReal (σ^(-2 : ℝ)) * ENNReal.ofReal (L^2)
  let Q : ℝ≥0∞ := ∑' f, ENNReal.ofReal a^f * rows f
  have hHigh : M₁ * (∑' f, ENNReal.ofReal a₁^f * rows f) ≤ M₁ * Q :=
    mul_le_mul' le_rfl hDegree
  have hTotal : X.normAt κ d σ + M₁ * (∑' f, ENNReal.ofReal a₁^f * rows f) ≤
      ENNReal.ofReal C₀ * Q + M₁ * Q := add_le_add hLow hHigh
  calc
    _ ≤ X.normAt κ d σ + M₁ * (∑' f, ENNReal.ofReal a₁^f * rows f) := hW
    _ ≤ ENNReal.ofReal C₀ * Q + M₁ * Q := hTotal
    _ = M * Q := (add_mul ..).symm

end TiltedIsing.Impl.RG.Packet3
