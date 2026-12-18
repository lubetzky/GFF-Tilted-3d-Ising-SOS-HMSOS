-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.RG.RouteBReferenceReceiverScalar
import TiltedIsing.Impl.RG.AtomicAnchoredFromVariation
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Signed scalar sums in the UV-first order -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference

local notation "PairPos" => ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)
local notation "PairMeasure" => VectorMeasure PairPos ℂ

private theorem tendsto_signedOccurrenceSum_of_variation
    {ι I X : Type*} [MeasurableSpace X] {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → I → VectorMeasure X ℂ) (ν : I → VectorMeasure X ℂ)
    (T : ι → I → X → ℂ) (T₀ : I → X → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ i in l, ∀ o, Measurable (T i o) ∧ ∀ x, ‖T i o x‖ ≤ C)
    (hLim : ∀ o x, Tendsto (fun i => T i o x) l (𝓝 (T₀ o x)))
    (p : I → ℝ≥0∞) (hp : (∑' o, p o) ≠ ⊤)
    (hμ : ∀ᶠ i in l, ∀ o, (μ i o).variation univ ≤ p o)
    (hν : ∀ o, (ν o).variation univ ≤ p o)
    (hVar : ∀ o, Tendsto (fun i => VectorMeasure.etvDist (μ i o) (ν o)) l (𝓝 0)) :
    Tendsto (fun i => ∑' o, ∫ᵛ x, T i o x ∂[ContinuousLinearMap.mul ℝ ℂ; μ i o])
      l (𝓝 (∑' o, ∫ᵛ x, T₀ o x ∂[ContinuousLinearMap.mul ℝ ℂ; ν o])) := by
  have hpo (o : I) : p o ≠ ⊤ := ne_top_of_le_ne_top hp (ENNReal.le_tsum o)
  let B := ContinuousLinearMap.mul ℝ ℂ
  apply tendsto_tsum_of_dominated_convergence ((ENNReal.summable_toReal hp).mul_left (C * ‖B‖))
  · intro o
    let : IsFiniteMeasure (ν o).variation :=
      ⟨(hν o).trans_lt (lt_top_iff_ne_top.mpr (hpo o))⟩
    apply packet8_signedPair_tendsto_of_variation (fun i => μ i o) (ν o) (fun i => T i o) (T₀ o) C _ (hVar o) (hT.mono fun _ h => h o) (hLim o)
    exact hμ.mono fun i hi => ⟨(hi o).trans_lt (lt_top_iff_ne_top.mpr (hpo o))⟩
  · filter_upwards [hT, hμ] with i hi hmass
    intro o
    let : IsFiniteMeasure (μ i o).variation :=
      ⟨(hmass o).trans_lt (lt_top_iff_ne_top.mpr (hpo o))⟩
    apply (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ (hi o).2)).trans
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hpo o) (hmass o))
      (mul_nonneg hC (norm_nonneg _))

/-- A finite-cutoff signed scalar production identity yields the UV-first
limit on the selected occurrence family. Both limits keep the same
ordered source colours and the same signed histories (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem routeBScalarUVFirst_tendsto_of_windowReadout_and_variation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (U : Window → SelectedPlaneWords) (V : SelectedPlaneWords)
    (period : ℝ → SelectedP180ScalarOccurrence → PairMeasure)
    (T : ℝ → (Fin 2 → Fin 3) → PairPos → ℂ) (G : (Fin 2 → Fin 3) → PairPos → ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ L : ℝ in atTop, ∀ col, Measurable (T L col) ∧ ∀ x, ‖T L col x‖ ≤ C)
    (hTest : ∀ col x, Tendsto (fun L => T L col x) atTop (𝓝 (G col x)))
    (price : SelectedP180ScalarOccurrence → ℝ≥0∞) (hp : (∑' o, price o) ≠ ⊤) :
    let NRow (L : ℝ) (hL : 0 < L) (N : ℕ) (o : SelectedP180ScalarOccurrence) :=
      selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩) o
    let PRow (o : SelectedP180ScalarOccurrence) :=
      selectedP180PlaneOccurrenceTerm D g j V o.1 (.inr 1) o.2
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let read (T : PairPos → ℂ) (μ : PairMeasure) :=
      ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
    let scale : ℂ := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    (∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L),
      ∀ᶠ N : ℕ in atTop, (∀ o, (NRow L hL N o).variation univ ≤ price o) ∧
        gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j) =
          scale * ∑' o, read (T L o.1) (NRow L hL N o)) →
    (∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) o,
      Tendsto (fun N => VectorMeasure.etvDist (NRow L hL N o) (period L o)) atTop (𝓝 0)) →
    (∀ᶠ L : ℝ in atTop, ∀ o, (period L o).variation univ ≤ price o) →
    (∀ o, (PRow o).variation univ ≤ price o ∧
      Tendsto (fun L => VectorMeasure.etvDist (period L o) (PRow o)) atTop (𝓝 0)) →
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
        (𝓝 (scale * ∑' o, read (T L o.1) (period L o)))) ∧
    Tendsto (fun L : ℝ => if hL : 0 < L then
      limUnder atTop (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j))
      else 0) atTop (𝓝 (scale * ∑' o, read (G o.1) (PRow o))) := by
  intro NRow PRow F read scale hCut hCutVar hPeriod hPlane
  have hFixed : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
        (𝓝 (scale * ∑' o, read (T L o.1) (period L o))) := by
    filter_upwards [hT, hCut, hCutVar, hPeriod] with L hTL hN hVar hBound
    intro hL
    have hN' := tendsto_signedOccurrenceSum_of_variation (NRow L hL) (period L)
      (fun _ o => T L o.1) (fun o => T L o.1) hC (Eventually.of_forall fun _ o => hTL o.1)
      (fun _ _ => tendsto_const_nhds) price hp ((hN hL).mono fun _ h => h.1) hBound (hVar hL)
    exact (hN'.const_mul scale).congr' ((hN hL).mono fun _ h => h.2.symm)
  refine ⟨hFixed, ?_⟩
  have hP := tendsto_signedOccurrenceSum_of_variation period PRow (fun L o => T L o.1)
    (fun o => G o.1) hC (hT.mono fun _ h o => h o.1) (fun o => hTest o.1) price hp
    hPeriod (fun o => (hPlane o).1) (fun o => (hPlane o).2)
  apply (hP.const_mul scale).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), hFixed] with L hL hLlim
  rw [dite_eq_left hL, (hLlim hL).limUnder_eq]

/-- The scalar readout of the finite-period germ agrees with the
UV-first limit whenever the finite-period coordinate jets converge. -/
theorem routeBPlaneShell_eq_of_fixedPeriod_and_uvFirst
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : ℂ) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
        (𝓝 (packet9ShellScalarAt D g J j L))) →
    Tendsto (fun L : ℝ => if hL : 0 < L then
      limUnder atTop (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j))
      else 0) atTop (𝓝 a) →
    Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 a) ∧ packet9PlaneShell D g J j = a := by
  intro F hUV hSum
  have hP : Tendsto (packet9ShellScalarAt D g J j) atTop (𝓝 a) := by
    apply hSum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ), hUV] with L hL h
    rw [dite_eq_left hL, (h hL).limUnder_eq]
  exact ⟨hP, hP.limUnder_eq⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
