-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.RG.SelectedTwoSourcePeriodicCorrelation
public import TiltedIsing.Impl.RG.FiniteWindowTransportedPlaneLimits
public import TiltedIsing.Impl.Reference.C3WardSpatialSource
import all TiltedIsing.Impl.RG.RouteBReferenceScalarWindowLimit
import Mathlib.Tactic

/-! # Signed occurrence rows for ordered lists of reference sources -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock

/-- All chirality choices, source colours, allocated slots and compatible Wick histories for
a scalar shell with `m` labelled insertions. -/
abbrev Packet9MarkedOccurrence (m : ℕ) :=
  (Fin m → Bool) × ((Fin m → Fin 3) ×
    (Σ d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg),
      JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily d).blackVertex
        (selectedPlaneOccurrenceFamily d).whiteVertex))

/-- Restore the one common source translation on the square torus. Each insertion uses its
normalized Fourier coefficients and its own ordered displacement from the pinned source. -/
@[expose] noncomputable def packet9MarkedPeriodTest
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (χ : Fin m → Bool)
    (L : ℝ) (x : Pos 0 m) : ℂ :=
  if hL : 0 < L then
    let T := packet7InitialRadius D / 2 * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    ∫ z : ReferenceUVSquareTorus T, ∏ i : Fin m, ∑' q : ℤ × ℤ,
      packet7C3WardPeriodizedFourier D L (packet8ProfileFourier (J i (χ i))) q *
        referenceUV_densityPhase T (-q)
          (z + referenceUV_toSquareTorus T (x (.inr i) - x (.inr anchor)))
  else 0

/-- Encode either native density chirality in the incoming word's source-colour slot. -/
@[expose] def packet9MarkedChiralityColour (χ : Bool) : Fin 3 :=
  if χ then 1 else 0

/-- Test only the occurrences whose incoming word colours encode the corresponding source
profile chiralities. Each ordered list contributes once to the chirality sum. -/
@[expose] noncomputable def packet9MarkedOccurrenceTest
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (L : ℝ) (o : Packet9MarkedOccurrence m) (x : Pos 0 m) : ℂ :=
  if o.2.1 = packet9MarkedChiralityColour ∘ o.1 then
    packet9MarkedPeriodTest D anchor J o.1 L x
  else 0

/-- A uniform bound for the profile tests also bounds the corresponding chirality-selected
occurrence tests. -/
theorem packet9MarkedOccurrenceTest_bounded_measurable
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (L C : ℝ) (hC : 0 ≤ C)
    (hTest : ∀ χ, Measurable (packet9MarkedPeriodTest D anchor J χ L) ∧
      ∀ x, ‖packet9MarkedPeriodTest D anchor J χ L x‖ ≤ C)
    (o : Packet9MarkedOccurrence m) :
    Measurable (packet9MarkedOccurrenceTest D anchor J L o) ∧
      ∀ x, ‖packet9MarkedOccurrenceTest D anchor J L o x‖ ≤ C := by
  by_cases h : o.2.1 = packet9MarkedChiralityColour ∘ o.1
  · have he : packet9MarkedOccurrenceTest D anchor J L o =
        packet9MarkedPeriodTest D anchor J o.1 L := funext fun x => by
        simp only [packet9MarkedOccurrenceTest, ite_eq_left h]
    rw [he]
    exact hTest o.1
  · have he : packet9MarkedOccurrenceTest D anchor J L o = fun _ => 0 :=
      funext fun x => by simp only [packet9MarkedOccurrenceTest, ite_eq_right h]
    rw [he]
    exact ⟨measurable_const, fun _ => by simpa only [norm_zero] using hC⟩

/-- The placed scalar Wick occurrence on the period-`L` run, at its cutoff-limit ratio. -/
@[expose] noncomputable def packet9MarkedPeriodOccurrence
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m) (j : ℕ)
    (z : ℝ → ℂ) (period : ℝ) (U : SelectedPlaneWords)
    (o : Packet9MarkedOccurrence m) : VM 0 m :=
  if h : 0 < period then
    letI : Fact (0 < packet7InitialRadius D / 2 * period) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) h⟩
    let d := o.2.2.1
    nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z period) j period)
      (selectedPlaneOccurrenceFamily d) d.pick o.2.2.2 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots (.inr anchor)
      (fun i => selectedPlaneVertexInput d U o.2.1 i) (selectedPlaneOccurrenceFactor d)
  else 0

/-- The plane occurrence uses the same cut legs, ordered sources and Wick history at the native
ratio, on the plane incoming words. -/
@[expose] noncomputable def packet9MarkedPlaneOccurrence
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m) (j : ℕ)
    (U : SelectedPlaneWords) (o : Packet9MarkedOccurrence m) : VM 0 m :=
  let d := o.2.2.1
  nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
    (selectedPlaneOccurrenceFamily d) d.pick o.2.2.2 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun i k => selectedPlaneDirections (d.legs i k)) d.sourceSlots (.inr anchor)
    (fun i => selectedPlaneVertexInput d U o.2.1 i) (selectedPlaneOccurrenceFactor d)

/-- The cutoff-free scalar shell at the period-dependent ratios, before differentiation. -/
@[expose] noncomputable def packet9MarkedCutoffFreeShell
    (D : AdaptedInfraredCutoffData) (g : ℝ) (Z : ℕ → ℝ → ℂ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ) (L : ℝ) :
    (Fin m → ℂ) → ℂ :=
  gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian (g : ℂ) (fun k => Z k L)
    (packet9BareProfileFourier J (packet9InitialDensity D g)) j L

/-- At each positive source order, the period and plane rows use incoming word tables chosen
before the profile list. Their common summable variation price allows the period limit of the
signed mixed derivative to be taken on the original occurrence index (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
@[expose] def P267OccurrenceRowsM (D : AdaptedInfraredCutoffData) (g : ℝ)
    (Z : ℕ → ℝ → ℂ) : Prop :=
  ∀ (m : ℕ) (hm : 0 < m),
    ∃ (U : ℕ → (Fin m → Bool) → ℝ → SelectedPlaneWords)
      (V : ℕ → (Fin m → Bool) → SelectedPlaneWords)
      (price : ℕ → Packet9MarkedOccurrence m → ℝ≥0∞),
    let anchor : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    let A j L (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPeriodOccurrence D anchor j (Z j) L (U j o.1 L) o
    let B j (o : Packet9MarkedOccurrence m) :=
      packet9MarkedPlaneOccurrence D g anchor j (V j o.1) o
    (∀ j, (∑' o, price j o) ≠ ⊤) ∧
    (∀ j o, (B j o).variation univ ≤ price j o) ∧
    (∀ j, ∀ᶠ L : ℝ in atTop, ∀ o, (A j L o).variation univ ≤ price j o) ∧
    (∀ j o, Tendsto (fun L => VectorMeasure.etvDist (A j L o) (B j o)) atTop (𝓝 0)) ∧
    ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ),
      Packet9FourierSupportedIn r J → ∀ j, ∀ᶠ L in atTop,
        AnalyticAt ℂ (packet9MarkedCutoffFreeShell D g Z J j L) 0 ∧
        HasSum (fun o => ∫ᵛ x, packet9MarkedOccurrenceTest D anchor J L o x
          ∂[ContinuousLinearMap.mul ℝ ℂ; A j L o])
          (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g Z J j L))

/-- Dominated convergence on the signed occurrences gives the all-order plane limits once
the occurrence comparison and the convergence of the periodic product tests are available.
The uniform ratio ball puts the resulting limits at the native ratios. -/
theorem packet9PlaneShellLimits_of_occurrenceRowsM_and_testLimits
    (D : AdaptedInfraredCutoffData) (g : ℝ) (Z : ℕ → ℝ → ℂ) {m : ℕ} (hm : 0 < m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ}
    (hJ : Packet9FourierSupportedIn r J)
    (hZ : ∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    (hBall : ∀ j, ∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B)
    (hRows : P267OccurrenceRowsM D g Z) :
    let anchor : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    ∀ (T₀ : (Fin m → Bool) → Pos 0 m → ℂ) (C : ℝ), 0 ≤ C →
      (∀ᶠ L : ℝ in atTop, ∀ χ, Measurable (packet9MarkedPeriodTest D anchor J χ L) ∧
        ∀ x, ‖packet9MarkedPeriodTest D anchor J χ L x‖ ≤ C) →
      (∀ χ x, Tendsto (fun L => packet9MarkedPeriodTest D anchor J χ L x) atTop (𝓝 (T₀ χ x))) →
      Packet9PlaneShellLimits D g J := by
  intro anchor T₀ C hC hTest hTestLimit
  obtain ⟨U, V, p, hp, hB, hA, hVar, hRead⟩ := hRows m hm
  apply packet9PlaneShellLimits_of_readLimits D g J Z hZ hBall
  intro j
  let A L (o : Packet9MarkedOccurrence m) :=
    packet9MarkedPeriodOccurrence D anchor j (Z j) L (U j o.1 L) o
  let B (o : Packet9MarkedOccurrence m) :=
    packet9MarkedPlaneOccurrence D g anchor j (V j o.1) o
  let test₀ (o : Packet9MarkedOccurrence m) (x : Pos 0 m) :=
    if o.2.1 = packet9MarkedChiralityColour ∘ o.1 then T₀ o.1 x else 0
  have hBound : ∀ᶠ L in atTop, ∀ o,
      Measurable (packet9MarkedOccurrenceTest D anchor J L o) ∧
        ∀ x, ‖packet9MarkedOccurrenceTest D anchor J L o x‖ ≤ C := by
    exact hTest.mono fun L hL => packet9MarkedOccurrenceTest_bounded_measurable D anchor J L C hC hL
  have hLimit (o : Packet9MarkedOccurrence m) (x : Pos 0 m) :
      Tendsto (fun L => packet9MarkedOccurrenceTest D anchor J L o x) atTop
        (𝓝 (test₀ o x)) := by
    by_cases h : o.2.1 = packet9MarkedChiralityColour ∘ o.1
    · simpa only [packet9MarkedOccurrenceTest, test₀, ite_eq_left h] using hTestLimit o.1 x
    · simp only [packet9MarkedOccurrenceTest, test₀, ite_eq_right h]
      exact tendsto_const_nhds
  have hSum := tendsto_signedOccurrenceSum_of_variation A B
    (fun L => packet9MarkedOccurrenceTest D anchor J L) test₀ hC hBound hLimit
    (p j) (hp j) (hA j) (hB j) (hVar j)
  refine ⟨_, hSum.congr' ?_⟩
  filter_upwards [hRead J r hJ j] with L hL
  exact hL.2.tsum_eq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
