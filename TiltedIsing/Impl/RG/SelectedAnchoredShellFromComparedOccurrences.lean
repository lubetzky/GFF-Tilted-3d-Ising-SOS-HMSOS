-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicMemberAnchoredLimitsOn
public import TiltedIsing.Impl.RG.SelectedTwoSourcePeriodicCorrelation
import TiltedIsing.Impl.RG.SelectedTwoSourceHistorySum
import TiltedIsing.Impl.RG.AtomicAnchoredFromSignedRows

/-! # Anchored shell tests from the cutoff-limit periodic read -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference

/-- The cutoff-limit periodic read supplies the selected anchored shell
when its difference from the native read vanishes in the physical period.
The signed plane measures and their densities are fixed before the tests. -/
theorem packet8_selectedAnchoredShell_of_comparedOccurrences
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {O : Type*} [Countable O] {R : ℝ≥0} (hR : 0 < R) {cap : ℝ} (hcap : 0 < cap)
    (hRows : ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      ∃ (A : ℕ → Bool → Bool → ℝ → O → VM 0 2) (B : ℕ → Bool → Bool → O → VM 0 2)
        (m : ℕ → Bool → Bool → O → ℝ≥0∞),
        (∀ j a b, (∑' o, m j a b o) ≠ ⊤) ∧
        (∀ j a b o, (B j a b o).variation univ ≤ m j a b o) ∧
        (∀ j a b, ∀ᶠ L : ℝ in atTop, ∀ o, (A j a b L o).variation univ ≤ m j a b o) ∧
        (∀ j a b o, Tendsto (fun L => VectorMeasure.etvDist (A j a b L o) (B j a b o))
          atTop (𝓝 0)) ∧
        ∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall cap) ψ J₁ J₂ →
          let s := packet7InitialRadius D / 2
          let Q := packet7C3Parameters D
          let φ (p : ℝ × ℝ) := packet8ProfileFourier J₁ (Q.chart p) *
            packet8ProfileFourier J₂ (-Q.chart p)
          let T (L : ℝ) (x : Pos 0 2) :=
            packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1))
          ∃ read : ℝ → ℂ,
            (∀ᶠ L in atTop, HasSum (fun o => (s : ℂ)^2 *
              ∫ᵛ x, T L x ∂[ContinuousLinearMap.mul ℝ ℂ; A j a b L o]) (read L)) ∧
            Tendsto (fun L => packet9ShellScalarAt D g
              (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j L - read L)
              atTop (𝓝 0)) :
    ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart P.hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f := by
  classical
  refine ⟨R, hR, cap, hcap, ?_⟩
  intro i g hg D
  obtain ⟨A, B, m, hm, hB, hA, hlim, hread⟩ := hRows i g hg
  choose μ ν hμ hν hVar _ _ _ hTest using fun j a b =>
    packet8_signedHistorySums_of_eventualMajorant (A j a b) (B j a b) (m j a b)
      (hm j a b) (hB j a b) (hA j a b) (hlim j a b)
  let s := packet7InitialRadius D / 2
  let ν' j a b := s^2 • ν j a b
  have hν' (j : ℕ) (a b : Bool) : IsFiniteMeasure (ν' j a b).variation := by
    let := hν j a b
    refine ⟨?_⟩
    change (s^2 • ν j a b).variation univ < ⊤
    rw [VectorMeasure.variation_smul, Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hd : Measurable (displacement D) :=
    (physical D).continuous.measurable.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  have hRows' (j : ℕ) (a b : Bool) (ψ : (ℝ × ℝ) → ℝ)
      (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
      (hJ : Packet8WardTestProfiles (packet8NativeBall cap) ψ J₁ J₂) :
      Tendsto (packet9ShellScalarAt D g
        (packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂) j) atTop
        (𝓝 (∫ᵛ x, (∫ z, J₁ (z + displacement D x) * J₂ z)
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν' j a b])) := by
    obtain ⟨hT, C, _, hBound⟩ := packet8_selectedPeriodicCorrelation_tendsto D hJ
    obtain ⟨read, hRead, hCompare⟩ := hread j a b ψ J₁ J₂ hJ
    let := hν j a b
    have h := (packet8_signedPair_tendsto_of_variation (μ j a b) (ν j a b) _ _ C
      (.of_forall (hμ j a b)) (hVar j a b) hBound hT).const_mul ((s : ℂ)^2)
    have hAux : Tendsto read atTop _ := h.congr' (by
      filter_upwards [hBound, hTest j a b, hRead] with L hL hsum hReadL
      exact ((hsum _ hL.1 C hL.2).mul_left ((s : ℂ)^2)).unique hReadL)
    have hNative := (hCompare.add hAux).congr (fun _ => sub_add_cancel _ _)
    simpa only [zero_add, ν', VectorMeasure.integral_smul_vectorMeasure,
      Complex.real_smul, Complex.ofReal_pow] using hNative
  obtain ⟨η, f, hCap⟩ := packet8_atomicAnchored_of_signedRowLimits ν' hν' (displacement D) hd hRows'
  refine ⟨η, f, fun r _ hr => ⟨hCap.1, hCap.2.1, ?_⟩⟩
  intro j a b ψ J₁ J₂ hJ
  have hsub : packet8NativeBall r \ {0} ⊆ packet8NativeBall cap \ {0} :=
    fun _ h => ⟨Metric.ball_subset_ball hr h.1, h.2⟩
  exact hCap.2.2 j a b ψ J₁ J₂
    ⟨hJ.1, hJ.2.1, hJ.2.2.1.trans hsub, hJ.2.2.2.1, hJ.2.2.2.2.1, hJ.2.2.2.2.2.1,
      hJ.2.2.2.2.2.2.trans hsub⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
