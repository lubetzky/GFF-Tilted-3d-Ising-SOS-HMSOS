-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryUVBudget
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CanonicalPaths
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentBudget

/-! # Common spatial and degree reserve for the restored ordinary endpoint -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow.TwoRun

/-- The restored local quartic has its exact degree-four price in the
joined initial norm. -/
theorem routeBRestoredInitialOrdinaryQuartic_joinedNorm_le
    (A : AdaptedInfraredCutoffData) (g : ℝ)
    (X : Item5PrescribedExpansion (physicalKernelChart A false)) (κ d : ℝ) :
    let G := physicalNativeShellChart A
    let s := infraredScale G.shell 0
    wickJoinedNormAt (routeBRestoreInitialOrdinaryQuartic A g X).ordinary κ d s ≤
      ENNReal.ofReal (d^4 * ‖packet7C3Quartic G g 0‖) + wickJoinedNormAt X.ordinary κ d s := by
  intro G s
  let p := (physicalKernelChart A false).p
  have hl : JetKernel.localize p s ⟨0, 0, packet7C3Quartic G g 0⟩ =
      jetLocalQuartic p (packet7C3Quartic G g 0) := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  change wickJoinedNormAt ((JetKernel.localize p s ⟨0, 0, packet7C3Quartic G g 0⟩).add X.ordinary)
    κ d s ≤ _
  rw [hl]
  have hs : 0 < s := div_pos G.shell.dStar.property (pow_pos (by norm_num) 0)
  exact (wickJoinedNormAt_add_le _ _ _ _ _).trans
    (add_le_add (wickJoinedNormAt_jetLocalQuartic_le p _ κ d s hs) le_rfl)

private theorem routeB_degreeSum_mono_price {a A : ℝ} (ha : 0 ≤ a) (hA : a ≤ A)
    (rows : ℕ → ℝ≥0∞) :
    (∑' f : ℕ, ENNReal.ofReal a^f * rows f) ≤ ∑' f : ℕ, ENNReal.ofReal A^f * rows f :=
  ENNReal.tsum_le_tsum fun f => mul_le_mul' (pow_le_pow_left₀ bot_le (ENNReal.ofReal_le_ofReal hA) _) le_rfl

private theorem routeB_sampledOrdinarySeed_joined_le_add_variation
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
theorem routeB_sampledOrdinarySeed_joinedNorm_uniform
    (σ T L η : ℝ) (hσ : 0 < σ) (hT : 1 ≤ T) (hL : 1 ≤ L) (hη : 0 < η) :
    ∃ cap > 0, ∀ κ d : ℝ, 0 < κ → κ ≤ cap → 0 < d →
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
  obtain ⟨a₀, ha₀, hNorm⟩ := packet7C3SampledOrdinarySeed_norm_le_withSpatialReserve σ T hσ hT
  obtain ⟨κ₀, C₀, hκ₀, hC₀, hTrim⟩ := hNorm η hη
  letI : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨C, c, hC, hc, hJoin⟩ := routeB_ordinaryTrim_joinedNormAt_le_variation
  let τ := min (c * Real.sqrt σ / 4) (η / Real.sqrt L)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity [zero_lt_one.trans_le hL])
  let cap := min κ₀ (2*τ / Real.sqrt σ)
  refine ⟨cap, lt_min hκ₀ (by positivity), ?_⟩
  intro κ d hκ hκcap hd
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
    exact min_le_left ..
  have hRate : κ * Real.sqrt (infraredScale G.shell 0) ≤ 2*τ := by
    rw [hs]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hσ)).mp (hκcap.trans (min_le_right ..))
  have hEta : Real.sqrt L * τ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity [zero_lt_one.trans_le hL])).mp (min_le_right ..)
  let μ := referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)
  obtain ⟨hFin', hPin'⟩ := routeB_ordinaryPhysicalSupports G ν hFin hPin
  have h := hJoin G.shell (coefficientRgReferenceSampler_valid G 0) hκ.le hτ.le hd.le
    hτcap hRate G.shell.p 0 ζ μ hInv hFin' hPin'
  let X := packet7C3SampledOrdinarySeed G ν ζ
  have hW := routeB_sampledOrdinarySeed_joined_le_add_variation G κ d τ η L C c
    hd.le hτ.le hL hEta hMap ν ζ h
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
    (item4_normAt_le_of_weights X (hκcap.trans (min_le_left ..)) hd.le le_rfl hσ).trans
      ((hTrim d hd G hs hT' ν hZero hFin hPin ζ hζ).2.trans
        (mul_le_mul' le_rfl (by
          simpa only [ENNReal.ofReal_pow (ha₀ d hd).le, rows]
            using routeB_degreeSum_mono_price (ha₀ d hd).le (le_max_left (a₀ d) a₁) rows)))
  have hDegree : (∑' f, ENNReal.ofReal a₁^f * rows f) ≤
      ∑' f, ENNReal.ofReal a^f * rows f :=
    routeB_degreeSum_mono_price ha₁.le (le_max_right (a₀ d) a₁) rows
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
