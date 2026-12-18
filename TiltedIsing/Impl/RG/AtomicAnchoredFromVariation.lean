-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicAnchoredFromSignedRows
import Mathlib.Tactic

/-! # Signed period limits from anchored coefficient variation -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- A translated pair of Schwartz profiles gives a bounded measurable test
of the ordered relative position. -/
theorem packet8_anchoredSchwartzTest_bounded_measurable
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)) :
    let T (u : ReferenceSamplingPlane) := ∫ z, J₁ (z + u) * J₂ z
    Measurable T ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖T u‖ ≤ C := by
  intro T
  let Jneg := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane) J₁
  let H := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) J₂ Jneg
  have hEq : T = fun u => H (-u) := by
    funext u
    symm
    rw [SchwartzMap.convolution_apply]
    apply integral_congr_ae
    filter_upwards with z
    have hz : -(-u - z) = z + u := by abel
    change J₂ z * J₁ (-(-u - z)) = _
    rw [hz, mul_comm]
  rw [hEq]
  exact ⟨H.continuous.measurable.comp measurable_neg, SchwartzMap.seminorm ℝ 0 0 H,
    apply_nonneg _ _, fun u => H.norm_le_seminorm ℝ (-u)⟩

/-- Total variation convergence admits uniformly bounded moving tests,
including tests with the periodic translation restored before integration. -/
theorem packet8_signedPair_tendsto_of_variation
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → VectorMeasure X ℂ) (ν : VectorMeasure X ℂ) [IsFiniteMeasure ν.variation]
    (T : ι → X → ℂ) (T₀ : X → ℂ) (C : ℝ)
    (hFinite : ∀ᶠ L in l, IsFiniteMeasure (μ L).variation)
    (hVar : Tendsto (fun L => (μ L - ν).variation Set.univ) l (𝓝 0))
    (hT : ∀ᶠ L in l, Measurable (T L) ∧ ∀ x, ‖T L x‖ ≤ C)
    (hLim : ∀ x, Tendsto (fun L => T L x) l (𝓝 (T₀ x))) :
    Tendsto (fun L => ∫ᵛ x, T L x ∂[ContinuousLinearMap.mul ℝ ℂ; μ L]) l
      (𝓝 (∫ᵛ x, T₀ x ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hBase : Tendsto (fun L => ∫ᵛ x, T L x ∂[B; ν]) l
      (𝓝 (∫ᵛ x, T₀ x ∂[B; ν])) :=
    VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (hT.mono fun _ h => h.1.aestronglyMeasurable)
      ⟨C, hT.mono fun _ h => ae_of_all _ h.2⟩ (Eventually.of_forall hLim)
  have hReal : Tendsto (fun L => ((μ L - ν).variation Set.univ).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hVar
  have hZero : Tendsto (fun L => ∫ᵛ x, T L x ∂[B; μ L - ν]) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun L => C * ‖B‖ * ((μ L - ν).variation Set.univ).toReal)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hFinite, hT] with L hF hTL
      let := hF
      let : IsFiniteMeasure (μ L - ν).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
      exact VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hTL.2)
    · simpa only [mul_zero] using hReal.const_mul (C * ‖B‖)
  have h := hZero.add hBase
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hFinite, hT] with L hF ⟨hm, hb⟩
  let := hF
  have hμ : (μ L).Integrable (T L) := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  have hν : ν.Integrable (T L) := Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hb)
  rw [VectorMeasure.integral_sub_vectorMeasure hμ hν, sub_add_cancel]

/-- Identify the anchored member limits from convergence of the signed
coefficients and a finite-period readout. The latter keeps the ordered
chirality labels and allows the test to vary with the period. -/
theorem packet8_memberAnchoredLimitsOn_of_signedVariation
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {X : Type*} [MeasurableSpace X] {R cap : ℝ} (hR : 0 < R) (hcap : 0 < cap)
    (hRows : ∀ i (g : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R →
      ∀ r, 0 < r → r ≤ cap →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      ∃ (μ : ℕ → Bool → Bool → ℝ → VectorMeasure X ℂ)
        (ν : ℕ → Bool → Bool → VectorMeasure X ℂ) (d : X → ReferenceSamplingPlane),
        Measurable d ∧
        (∀ j a b, IsFiniteMeasure (ν j a b).variation) ∧
        (∀ j a b, ∀ᶠ L : ℝ in atTop, IsFiniteMeasure (μ j a b L).variation) ∧
        (∀ j a b, Tendsto (fun L => (μ j a b L - ν j a b).variation Set.univ) atTop (𝓝 0)) ∧
        ∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
          ∃ (T : ℝ → X → ℂ) (C : ℝ),
            (∀ᶠ L in atTop, Measurable (T L) ∧ ∀ x, ‖T L x‖ ≤ C) ∧
            (∀ x, Tendsto (fun L => T L x) atTop (𝓝 (∫ z, J₁ (z + d x) * J₂ z))) ∧
            ∀ᶠ L in atTop,
              packet9ShellScalarAt D g
                (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j L =
              ∫ᵛ x, T L x ∂[ContinuousLinearMap.mul ℝ ℂ; μ j a b L]) :
    Packet8AtomicMemberAnchoredLimitsOn P := by
  apply packet8_memberAnchoredLimitsOn_of_signedRowLimits P (X := X) hR hcap
  intro i g hg r hr hc
  obtain ⟨μ, ν, d, hd, hν, hμ, hv, hRead⟩ := hRows i g hg r hr hc
  refine ⟨ν, d, hν, hd, ?_⟩
  intro j a b ψ J₁ J₂ hTest
  obtain ⟨T, C, hT, hLim, hEq⟩ := hRead j a b ψ J₁ J₂ hTest
  let := hν j a b
  exact (packet8_signedPair_tendsto_of_variation (μ j a b) (ν j a b) T _
    C (hμ j a b) (hv j a b) hT hLim).congr' (hEq.mono fun _ h => h.symm)

/-- The anchored limit fixes the value of the plane shell on
the same ordered chirality pair. -/
theorem packet8_planeShell_eq_anchoredTest
    {D : AdaptedInfraredCutoffData} {g r : ℝ}
    {μ : ℕ → Bool → Bool → Measure ReferenceSamplingPlane}
    {f : ℕ → Bool → Bool → ReferenceSamplingPlane → ℂ}
    (h : Packet8AtomicAnchored D g r μ f)
    (j : ℕ) (a b : Bool) (ψ : ℝ × ℝ → ℝ)
    (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
    (hTest : Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂) :
    packet9PlaneShell D g
      (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j =
      ∫ u, f j a b u * (∫ z, J₁ (z + u) * J₂ z) ∂(μ j a b) := by
  let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
  have hLim : Tendsto (packet9ShellScalarAt D g J j) atTop
      (𝓝 (∫ u, f j a b u * (∫ z, J₁ (z + u) * J₂ z) ∂(μ j a b))) :=
    h.2.2 j a b ψ J₁ J₂ hTest
  exact (packet9PlaneShell_eq_limUnder D g J j).trans hLim.limUnder_eq

end TiltedIsing.Impl.RG.Weak51
