-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedTwoSourcePeriodicCorrelation
public import TiltedIsing.Impl.RG.RouteBReferenceReceiverScalar
import all TiltedIsing.Impl.RG.RouteBReferenceScalarWindowLimit
import TiltedIsing.Impl.RG.SelectedTwoSourceHistorySum
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence

/-! # Signed cutoff and period exits for the ordered Route B colours -/

public section

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The periodic read for a pair of band tests tends to the ordered
physical correlation. Each slot carries its own Fourier weight. -/
theorem routeB_periodicCorrelation_tendsto_of_bandTests
    (D : AdaptedInfraredCutoffData) (J₁ J₂ : 𝓢(Pl, ℂ))
    (h₁ : HasCompactSupport (𝓕 (J₁ : Pl → ℂ))) :
    let s := packet7InitialRadius D / 2
    let Q := packet7C3Parameters D
    let φ (p : ℝ × ℝ) := packet8ProfileFourier J₁ (Q.chart p) *
      packet8ProfileFourier J₂ (-Q.chart p)
    let T (L : ℝ) (x : Pos 0 2) :=
      packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1))
    (∀ x, Tendsto (fun L => T L x) atTop
      (𝓝 (∫ z : Pl, J₁ (z + displacement D x) * J₂ z))) ∧
    ∃ C ≥ (0 : ℝ), ∀ᶠ L : ℝ in atTop, Measurable (T L) ∧ ∀ x, ‖T L x‖ ≤ C := by
  intro s Q φ T
  let e : (ℝ × ℝ) ≃ₜ Pl := Q.chartCLE.toHomeomorph.trans
    (packet8Coords.symm.toHomeomorph.trans
      (Homeomorph.smulOfNeZero _ (show ((2 * Real.pi : ℝ)⁻¹) ≠ 0 by positivity)))
  have he (p : ℝ × ℝ) : e p = (2 * Real.pi)⁻¹ • packet8Coords.symm (Q.chart p) := rfl
  have hfirst (p : ℝ × ℝ) : packet8ProfileFourier J₁ (Q.chart p) =
      𝓕 (J₁ : Pl → ℂ) (e p) := rfl
  have hsecond (p : ℝ × ℝ) : packet8ProfileFourier J₂ (-Q.chart p) =
      𝓕 (J₂ : Pl → ℂ) (-e p) := by
    rw [he, ← smul_neg, ← map_neg]
    rfl
  have hφ : φ = fun p => 𝓕 (J₁ : Pl → ℂ) (e p) * 𝓕 (J₂ : Pl → ℂ) (-e p) :=
    funext fun p => congrArg₂ (· * ·) (hfirst p) (hsecond p)
  have hφc : Continuous φ := by
    rw [hφ]
    simp only [← SchwartzMap.fourier_coe]
    exact ((𝓕 J₁).continuous.comp e.continuous).mul
      ((𝓕 J₂).continuous.comp e.continuous.neg)
  have hφs : HasCompactSupport φ := by
    rw [hφ]
    exact (h₁.comp_homeomorph e).mul_right
  obtain ⟨hc, ht, C, hC, hbound⟩ := packet8PeriodicShellTest_tendsto s φ hφc hφs
  refine ⟨fun x => ?_, C, hC, ?_⟩
  · rw [displacement, ← packet8_orderedCorrelation_chartInverse D J₁ J₂]
    exact ht (x (.inr 0) - x (.inr 1))
  · filter_upwards [eventually_ge_atTop (1 : ℝ), hbound] with L hL hB
    exact ⟨(hc L hL).measurable.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)),
      fun x => hB _⟩

/-- A finite-window colour read determines the scalar at the cutoff-free
prefix. The real-period comparison takes place after this identification. -/
theorem routeB_signedColourRead_eventually_eq_of_cutoff
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (J : Fin 2 → Bool → 𝓢(Pl, ℂ)) (Z : ℕ → ℝ → ℂ)
    (U : Window → SelectedPlaneWords) (A : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (T : ℝ → Colour → Pos 0 2 → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ᶠ L in atTop, ∀ col, Measurable (T L col) ∧ ∀ x, ‖T L col x‖ ≤ C) :
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let s := packet7InitialRadius D / 2
    let read L := gmt20MixedDerivative
      (gmt20SignedShellScalar (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian (g : ℂ) (fun k => Z k L) F j L)
    let row (L : ℝ) (hL : 0 < L) (N : ℕ) : SelectedP180ScalarOccurrence → VM 0 2 :=
      selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U ⟨D,L,hL,N⟩)
    (∀ᶠ L in atTop, ∀ hL : 0 < L, ∃ e : SelectedP180ScalarOccurrence → ℝ≥0∞,
      (∑' o, e o) ≠ ⊤ ∧ (∀ o, (A L o).variation univ ≤ e o) ∧
      (∀ᶠ N in atTop, ∀ o, (row L hL N o).variation univ ≤ e o) ∧
      (∀ o, Tendsto (fun N => VectorMeasure.etvDist (row L hL N o) (A L o)) atTop (𝓝 0))) →
    (∀ᶠ L in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      HasSum (fun o : SelectedP180ScalarOccurrence =>
        (s : ℂ)^2 * ∫ᵛ x, T L o.1 x ∂[Bmul; row L hL N o])
        (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j))) →
    (∀ᶠ L in atTop, ∀ hL : 0 < L, Tendsto
      (fun N : ℕ => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop (𝓝 (read L))) →
    ∀ᶠ L in atTop, read L = (s : ℂ)^2 *
      ∑' o : SelectedP180ScalarOccurrence, ∫ᵛ x, T L o.1 x ∂[Bmul; A L o] := by
  intro F s read row hCut hRead hPrefix
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT, hCut, hRead, hPrefix]
    with L hL hTL hCutL hReadL hPrefixL
  obtain ⟨e, he, hA, hRow, hVar⟩ := hCutL hL
  have hc := tendsto_signedOccurrenceSum_of_variation (row L hL) (A L)
    (fun _ o => T L o.1) (fun o => T L o.1) hC
    (.of_forall fun _ o => hTL o.1) (fun _ _ => tendsto_const_nhds)
    e he hRow hA hVar
  exact tendsto_nhds_unique (hPrefixL hL)
    ((hc.const_mul ((s : ℂ)^2)).congr'
      ((hReadL hL).mono fun N hN => by simpa only [tsum_mul_left] using hN.tsum_eq))

/-- The signed cutoff-free colour sum and the vanishing period defect
give the Route B receiver's scalar exit. The setwise identity identifies
the sum of the limiting rows with the scalar sector of the supplied state. -/
theorem routeB_receiverScalarExit_of_signedColourRows
    (D : AdaptedInfraredCutoffData) (g ρ : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    (Z : ℕ → ℝ → ℂ)
    (A : ℕ → ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (B : ℕ → SelectedP180ScalarOccurrence → VM 0 2)
    (m : ℕ → SelectedP180ScalarOccurrence → ℝ≥0∞)
    (hMass : ∀ j, (∑' o, m j o) ≠ ⊤)
    (hA : ∀ j, ∀ᶠ L in atTop, ∀ o, (A j L o).variation univ ≤ m j o)
    (hB : ∀ j o, (B j o).variation univ ≤ m j o)
    (hVar : ∀ j o, Tendsto (fun L => VectorMeasure.etvDist (A j L o) (B j o)) atTop (𝓝 0))
    (hState : ∀ j E, MeasurableSet E → ∀ col : Colour,
      HasSum (fun o : SelectedP180ShapeHistory => B j ⟨col,o⟩ E)
        (V j 0 2 Fin.elim0 col E))
    (hZ : ∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) :
    let s := packet7InitialRadius D / 2
    let Q := packet7C3Parameters D
    let read (a : Profiles 2) (j : ℕ) (L : ℝ) := gmt20MixedDerivative
      (gmt20SignedShellScalar Q packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian
        (g : ℂ) (fun k => Z k L)
        (packet9BareProfileFourier (coupled c a) (packet9InitialDensity D g)) j L)
    let T (a : Profiles 2) (L : ℝ) (col : Colour) (x : Pos 0 2) :=
      packet8PeriodicShellTest s L
        (fun p => packet8ProfileFourier (a 0 (col 0)) (Q.chart p) *
          packet8ProfileFourier (a 1 (col 1)) (-Q.chart p)) (x (.inr 0) - x (.inr 1))
    (∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) → ∀ j,
      (∀ᶠ L in atTop, read a j L = (s : ℂ)^2 *
        ∑' o : SelectedP180ScalarOccurrence, ∫ᵛ x, T a L o.1 x ∂[Bmul; A j L o]) ∧
      ∃ δ C, Packet9SignedShellUniformRatioBall D g (coupled c a) j δ C) →
    ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
      let J := coupled c a
      Packet9PlaneShellLimits D g J ∧
      ∀ j, let μ := V j 0 2 Fin.elim0
        (∀ col, IsFiniteMeasure (μ col).variation) ∧
        packet9PlaneShell D g J j = (s : ℂ)^2 *
          ∑ col : Colour, ∫ᵛ x,
            (∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z) ∂[Bmul; μ col] := by
  classical
  intro s Q read T hRead a ha J
  let G (col : Colour) (x : Pos 0 2) :=
    ∫ z : Pl, a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
  have htest (col : Colour) := routeB_periodicCorrelation_tendsto_of_bandTests D
    (a 0 (col 0)) (a 1 (col 1)) (ha 0 (col 0)).1
  choose C hC hbound using fun col => (htest col).2
  let C₀ := ∑ col, C col
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun col _ => hC col
  have hT : ∀ᶠ L in atTop, ∀ col, Measurable (T a L col) ∧ ∀ x, ‖T a L col x‖ ≤ C₀ := by
    filter_upwards [eventually_all.mpr hbound] with L hL col
    exact ⟨(hL col).1, fun x => ((hL col).2 x).trans
      (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ col))⟩
  have hG (col : Colour) : Measurable (G col) :=
    (pairKernel_bdd (a 0 (col 0)) (a 1 (col 1))).1.measurable.comp
      (measurable_displacement D)
  have hGb (col : Colour) (x : Pos 0 2) : ‖G col x‖ ≤ C₀ :=
    le_of_tendsto ((htest col).1 x).norm (hT.mono fun _ h => (h col).2 x)
  have hExit j : (∀ col, IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation) ∧
      Tendsto (packet9ShellScalarAt D g J j) atTop
        (𝓝 ((s : ℂ)^2 * ∑ col, ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col])) := by
    letI : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
    have hCol (col : Colour) : (∑' o : SelectedP180ShapeHistory, m j ⟨col,o⟩) ≠ ⊤ :=
      ne_top_of_le_ne_top (hMass j) (ENNReal.tsum_comp_le_tsum_of_injective
        (@sigma_mk_injective Colour (fun _ => SelectedP180ShapeHistory) col) (m j))
    have hMeasure (col : Colour) : IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation ∧
        HasSum (fun o : SelectedP180ShapeHistory => ∫ᵛ x, G col x ∂[Bmul; B j ⟨col,o⟩])
          (∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col]) := by
      let b (o : SelectedP180ShapeHistory) := B j ⟨col,o⟩
      obtain ⟨_, μ, _, hμ, _, hSet, _, hTest, _⟩ :=
        packet8_signedHistorySums_of_eventualMajorant (fun _ => b) b
          (fun o => m j ⟨col,o⟩) (hCol col) (fun o => hB j ⟨col,o⟩)
          (.of_forall fun _ o => hB j ⟨col,o⟩)
          (fun o => by simpa only [VectorMeasure.etvDist_self] using
            (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) atTop (𝓝 0)))
      have hEq : μ = V j 0 2 Fin.elim0 col := by
        ext E hE : 1
        exact (hSet E).unique (hState j E hE col)
      rw [hEq] at hμ hTest
      exact ⟨hμ, hTest _ (hG col) C₀ (hGb col)⟩
    refine ⟨fun col => (hMeasure col).1, ?_⟩
    have hSum := selectedP180OccurrenceColourReadoutSum
      (fun o col (_ : Pl) => ∫ᵛ x, G col x ∂[Bmul; B j ⟨col,o⟩])
      (fun col _ => ∫ᵛ x, G col x ∂[Bmul; V j 0 2 Fin.elim0 col])
      (0 : Pl) (fun col => (hMeasure col).2)
    obtain ⟨hReadJ, δ, C', hBall⟩ := hRead a ha j
    have hLim := tendsto_signedOccurrenceSum_of_variation (A j) (B j)
      (fun L o => T a L o.1) (fun o => G o.1) hC₀ (hT.mono fun _ h o => h o.1)
      (fun o x => (htest o.1).1 x) (m j) (hMass j) (hA j) (hB j) (hVar j)
    rw [hSum.tsum_eq] at hLim
    have hReadLim := (hLim.const_mul ((s : ℂ)^2)).congr' (hReadJ.mono fun _ h => h.symm)
    have hDiff := packet9SignedShell_ratioDifference_tendsto_of_uniformBall D g J j Z
      (fun k _ => hZ k) hBall
    change Tendsto (fun L => packet9ShellScalarAt D g J j L - read a j L) atTop (𝓝 0) at hDiff
    simpa only [zero_add, sub_add_cancel] using hDiff.add hReadLim
  refine ⟨fun j => ?_, fun j => ⟨(hExit j).1, ?_⟩⟩
  · rw [packet9PlaneShell_eq_limUnder]
    exact tendsto_nhds_limUnder ⟨_, (hExit j).2⟩
  · exact (packet9PlaneShell_eq_limUnder D g J j).trans (hExit j).2.limUnder_eq

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
