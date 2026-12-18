-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedSignedColourExit
public import TiltedIsing.Impl.RG.RouteBSelectedColourWindowRead
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary

/-! # The Route B scalar exit from the marked windows on one signed prefix -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- At a physical window the colour read uses the UV mode inclusion,
the scalar regularity for every pair of test profiles, and the
zero-source logarithmic price on the same ordinary history. -/
@[expose] def RouteBScalarWindowRegularity (w : Window) (g : ℝ) (j : ℕ) : Prop :=
  let r := packet7InitialRadius w.D
  let Q := packet7C3Parameters w.D
  let z := zAt w g j
  let X₀ := substitute (gmt20NativeShellInput Q r w.L z
    (logNormalized (packet9PilotAmplitudeHistory w g
      (Fin.elim0 : Fin 0 → Bool → 𝓢(Pl, ℂ)) 0 j)))
  irModes r w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L ∧
  (∀ J : Fin 2 → Bool → 𝓢(Pl, ℂ), ScalarHistoryRegularity w g
    (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) ∧
  Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance r w.L j z) X₀ n)‖)

/-- One cutoff majorant for the physical window rows and its cutoff-free
period rows. The ordered sector reads use the same finite-window words. -/
@[expose] def RouteBColourWindowCutoff (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (c : Fin 3 → Bool → ℂ) (U : Window → SelectedPlaneWords)
    (A : ℝ → SelectedP180ScalarOccurrence → VM 0 2) (m : SelectedP180ScalarOccurrence → ℝ≥0∞) :
    Prop :=
  let row (w : Window) := selectedP180FiniteWindowOccurrenceTerm w g j (U w)
  ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ o, (A L o).variation univ ≤ m o) ∧
      (∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        (∀ o, (row w o).variation univ ≤ m o) ∧
        P267ConservingSectorJetsAt w g j (U w) c ∧
        ∀ f n β col, Even f → 0 < f → n ≤ 2 → IsFiniteMeasure (U w f n β col).variation) ∧
      ∀ o, Tendsto (fun N => VectorMeasure.etvDist
        (row ⟨D,L,hL,N⟩ o) (A L o)) atTop (𝓝 0)

private theorem routeB_markedWindow_cutoffRead
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (c : Fin 3 → Bool → ℂ) (U : Window → SelectedPlaneWords)
    (A : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (m : SelectedP180ScalarOccurrence → ℝ≥0∞) (hMass : (∑' o, m o) ≠ ⊤)
    (hCut : RouteBColourWindowCutoff D g j c U A m)
    (hGuards : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j)
    (a : Profiles 2) {ρ : ℝ} (ha : ∀ h, Packet9SourceBandTest ρ (a h)) :
    let r := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let F := packet9BareProfileFourier (coupled c a) (packet9InitialDensity D g)
    let T (L : ℝ) (col : Colour) (x : Pos 0 2) := packet8PeriodicShellTest (r / 2) L
      (fun q => packet8ProfileFourier (a 0 (col 0)) (Q.chart q) *
        packet8ProfileFourier (a 1 (col 1)) (-Q.chart q)) (x (.inr 0) - x (.inr 1))
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      let w : Window := ⟨D,L,hL,N⟩
      HasSum (fun o : SelectedP180ScalarOccurrence => ((r / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ x, T L o.1 x ∂[Bmul; selectedP180FiniteWindowOccurrenceTerm w g j (U w) o])
        (gmt20MixedDerivative (shell w g F j)) := by
  intro r Q F T
  filter_upwards [hCut,hGuards,packet8_fixedShell_eventually_lt_jointStop D j]
    with L hCutL hGuardL hStop hpos
  filter_upwards [(hCutL hpos).2.1,hGuardL hpos] with N hRows hGuard
  let w : Window := ⟨D,L,hpos,N⟩
  letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos D) hpos⟩
  obtain ⟨hModes,hReg,hVac⟩ := hGuard
  have hRowMass : (∑' o, (selectedP180FiniteWindowOccurrenceTerm w g j (U w) o).variation univ) ≠ ⊤ :=
    ne_top_of_le_ne_top hMass (ENNReal.tsum_le_tsum hRows.1)
  exact routeB_colourWindowRead_of_sectorJets_and_bandTests w g j (hStop hpos N) (U w) c a ha
    hRows.2.1 hModes hRows.2.2 hReg hVac hRowMass

private theorem routeB_markedWindow_periodRead
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (c : Fin 3 → Bool → ℂ) (U : Window → SelectedPlaneWords)
    (A : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (m : SelectedP180ScalarOccurrence → ℝ≥0∞) (hMass : (∑' o, m o) ≠ ⊤)
    (hCut : RouteBColourWindowCutoff D g j c U A m)
    (hGuards : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j)
    (a : Profiles 2) {ρ : ℝ} (ha : ∀ h, Packet9SourceBandTest ρ (a h))
    (Z : ℕ → ℝ → ℂ) :
    let r := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let F := packet9BareProfileFourier (coupled c a) (packet9InitialDensity D g)
    let read L := gmt20MixedDerivative (gmt20SignedShellScalar Q packet7C3UVProfile r
      packet7Gaussian (g : ℂ) (fun k => Z k L) F j L)
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop (𝓝 (read L))) →
    ∀ᶠ L in atTop, read L = ((r / 2 : ℝ) : ℂ)^2 *
      ∑' o : SelectedP180ScalarOccurrence, ∫ᵛ x, packet8PeriodicShellTest (r / 2) L
        (fun q => packet8ProfileFourier (a 0 (o.1 0)) (Q.chart q) *
          packet8ProfileFourier (a 1 (o.1 1)) (-Q.chart q)) (x (.inr 0) - x (.inr 1))
        ∂[Bmul; A L o] := by
  classical
  intro r Q F read hUV
  let T (L : ℝ) (col : Colour) (x : Pos 0 2) := packet8PeriodicShellTest (r / 2) L
    (fun q => packet8ProfileFourier (a 0 (col 0)) (Q.chart q) *
      packet8ProfileFourier (a 1 (col 1)) (-Q.chart q)) (x (.inr 0) - x (.inr 1))
  choose C hC hT using fun col : Colour => (routeB_periodicCorrelation_tendsto_of_bandTests D
    (a 0 (col 0)) (a 1 (col 1)) (ha 0 (col 0)).1).2
  let C₀ := ∑ col, C col
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun col _ => hC col
  have hTests : ∀ᶠ L in atTop, ∀ col, Measurable (T L col) ∧ ∀ x, ‖T L col x‖ ≤ C₀ := by
    filter_upwards [eventually_all.mpr hT] with L hL col
    exact ⟨(hL col).1, fun x => ((hL col).2 x).trans
      (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ col))⟩
  have hRead := routeB_signedColourRead_eventually_eq_of_cutoff D g j (coupled c a) Z U A
    T hC₀ hTests
  have hWindow := routeB_markedWindow_cutoffRead D g j c U A m hMass hCut hGuards a ha
  refine hRead ?_ ?_ ?_
  · filter_upwards [hCut] with L hL hpos
    obtain ⟨hA, hRows, hLim⟩ := hL hpos
    exact ⟨m, hMass, hA, hRows.mono (fun _ h => h.1), hLim⟩
  · exact hWindow
  · exact hUV

/-- The marked window tables, their signed cutoff prefix and the
period ratio ball yield the receiver's scalar exit. The signed
setwise row identification is made on the supplied receiver state. -/
theorem routeB_receiverScalarExit_of_markedWindows
    (D : AdaptedInfraredCutoffData) (g ρ : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    (Z : ℕ → ℝ → ℂ) (U : ℕ → Window → SelectedPlaneWords)
    (A : ℕ → ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (B : ℕ → SelectedP180ScalarOccurrence → VM 0 2)
    (m : ℕ → SelectedP180ScalarOccurrence → ℝ≥0∞)
    (hMass : ∀ j, (∑' o, m j o) ≠ ⊤)
    (hB : ∀ j o, (B j o).variation univ ≤ m j o)
    (hVar : ∀ j o, Tendsto (fun L => VectorMeasure.etvDist (A j L o) (B j o)) atTop (𝓝 0))
    (hState : ∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory => B j ⟨col,o⟩ E)
        (V j 0 2 Fin.elim0 col E))
    (hZ : ∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) :
    let r := packet7InitialRadius D
    let Q := packet7C3Parameters D
    (∀ j, RouteBColourWindowCutoff D g j c (U j) (A j) (m j)) →
    (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j) →
    (∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j,
      let J := coupled c a
      let F := packet9BareProfileFourier J (packet9InitialDensity D g)
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
          (𝓝 (gmt20MixedDerivative (gmt20SignedShellScalar Q packet7C3UVProfile r
            packet7Gaussian (g : ℂ) (fun k => Z k L) F j L)))) ∧
      ∃ δ C, Packet9SignedShellUniformRatioBall D g J j δ C) →
    ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
      let J := coupled c a
      Packet9PlaneShellLimits D g J ∧
      ∀ j, let μ := V j 0 2 Fin.elim0
        (∀ col, IsFiniteMeasure (μ col).variation) ∧
        packet9PlaneShell D g J j = ((r / 2 : ℝ) : ℂ)^2 *
          ∑ col : Colour, ∫ᵛ x,
            (∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z) ∂[Bmul; μ col] := by
  intro r Q hCut hGuards hPrefix
  have hA j : ∀ᶠ L : ℝ in atTop, ∀ o, (A j L o).variation univ ≤ m j o := by
    filter_upwards [hCut j, eventually_gt_atTop (0 : ℝ)] with L hL hpos
    exact (hL hpos).1
  refine routeB_receiverScalarExit_of_signedColourRows D g ρ c V Z A B m hMass hA hB hVar hState hZ ?_
  intro a ha j
  obtain ⟨hUV, hBall⟩ := hPrefix a ha j
  refine ⟨?_, hBall⟩
  exact routeB_markedWindow_periodRead D g j c (U j) (A j) (m j) (hMass j)
    (hCut j) (hGuards j) a ha Z hUV

/-- Compare the complete signed colour sums on the same measurable set.
The resulting sum is the scalar sector of the state used by the
Taylor-localized receiver. -/
theorem routeB_markedPlaneRows_hasSum_of_groupedReceiverRows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    (B : ℕ → SelectedP180ScalarOccurrence → VM 0 2)
    (m : ℕ → SelectedP180ScalarOccurrence → ℝ≥0∞)
    (hMass : ∀ j, (∑' o, m j o) ≠ ⊤) (hB : ∀ j o, (B j o).variation univ ≤ m j o) :
    let R j := receiverWords D g c j (V j)
    let P j col o := selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o
    (∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory => P j col o E)
        (V j 0 2 Fin.elim0 col E)) →
    (∀ j E, MeasurableSet E → ∀ col : Colour,
      (∑' o : SelectedP180ShapeHistory, B j ⟨col,o⟩ E) =
        ∑' o : SelectedP180ShapeHistory, P j col o E) →
    ∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory => B j ⟨col,o⟩ E)
        (V j 0 2 Fin.elim0 col E) := by
  intro R P hStep hGroup j E hE col
  have hCol : (∑' o : SelectedP180ShapeHistory, m j ⟨col,o⟩) ≠ ⊤ :=
    ne_top_of_le_ne_top (hMass j) (ENNReal.tsum_comp_le_tsum_of_injective
      (@sigma_mk_injective Colour (fun _ => SelectedP180ShapeHistory) col) (m j))
  have hSum : Summable (fun o : SelectedP180ShapeHistory => B j ⟨col,o⟩ E) := by
    apply Summable.of_enorm
    refine ne_top_of_le_ne_top hCol (ENNReal.tsum_le_tsum fun o => ?_)
    exact (VectorMeasure.enorm_measure_le_variation _ E).trans
      ((measure_mono (subset_univ E)).trans (hB j ⟨col,o⟩))
  have he := (hGroup j E hE col).trans (hStep j E hE col).tsum_eq
  rw [← he]
  exact hSum.hasSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
