-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedColourProfileOrder
public import TiltedIsing.Impl.RG.RouteBSelectedTwoMarkLogOrders
public import TiltedIsing.Impl.RG.RouteBSelectedOrderVariation
public import TiltedIsing.Impl.RG.RouteBSelectedSignedColourExit

/-! # Successive limits of the physical two-mark logarithmic orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

/-- The physical two-mark words give a common order majorant and the
successive cutoff and period limits on the admitted colour-resolved tests. -/
theorem routeB_physicalLogOrderLimits_of_markedWindows
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (c : Fin 3 → Bool → ℂ)
    (U : Window → SelectedPlaneWords) (A : ℝ → SelectedP180ScalarOccurrence → VM 0 2)
    (Y : SelectedPlaneWords) (m : SelectedP180ScalarOccurrence → ℝ≥0∞)
    (hMass : (∑' o, m o) ≠ ⊤)
    (hCut : RouteBColourWindowCutoff D g j c U A m)
    (hGuards : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j)
    (a : Profiles 2) {ρ : ℝ} (ha : ∀ i, Packet9SourceBandTest ρ (a i)) :
    let s := packet7InitialRadius D / 2
    let P := packet7C3Parameters D
    let F := packet9BareProfileFourier (coupled c a) (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let Row (o : SelectedP180ScalarOccurrence) :=
      selectedP180PlaneOccurrenceTerm D g j Y o.1 (.inr 1) o.2
    let I (n : ℕ) := {o : SelectedP180ScalarOccurrence // o.2.1.r + 1 = n}
    let G (col : Colour) (x : Pos 0 2) := ∫ z : Pl,
      a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
    let T (L : ℝ) (col : Colour) (x : Pos 0 2) := packet8PeriodicShellTest s L
      (fun q => packet8ProfileFourier (a 0 (col 0)) (P.chart q) *
        packet8ProfileFourier (a 1 (col 1)) (-P.chart q)) (x (.inr 0) - x (.inr 1))
    let periodOrder (L : ℝ) (n : ℕ) := (s : ℂ)^2 *
      ∑' o : I n, ∫ᵛ x, T L o.val.1 x ∂[Bmul; A L o.val]
    (∀ o, (Row o).variation univ ≤ m o) →
    (∀ o, Tendsto (fun L => VectorMeasure.etvDist (A L o) (Row o)) atTop (𝓝 0)) →
    ∃ bound : ℕ → ℝ, Summable bound ∧
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        (∀ᶠ N : ℕ in atTop,
          HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
          ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
        ∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
      (∀ᶠ L : ℝ in atTop, ∀ n, ‖periodOrder L n‖ ≤ bound n) ∧
      ∀ n, Tendsto (fun L => periodOrder L n) atTop
        (𝓝 ((s : ℂ)^2 * ∑' o : I n, ∫ᵛ x, G o.val.1 x ∂[Bmul; Row o.val])) := by
  classical
  intro s P F logOrder Row I G T periodOrder hRows hVar
  let order (o : SelectedP180ScalarOccurrence) := o.2.1.r + 1
  let scale : ℂ := (s : ℂ)^2
  have hProfile (col : Colour) := routeB_periodicCorrelation_tendsto_of_bandTests D
    (a 0 (col 0)) (a 1 (col 1)) (ha 0 (col 0)).1
  choose C hC hT using fun col => (hProfile col).2
  let C₀ := ∑ col, C col
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun col _ => hC col
  have hTests : ∀ᶠ L : ℝ in atTop, ∀ col, Measurable (T L col) ∧ ∀ x, ‖T L col x‖ ≤ C₀ := by
    filter_upwards [eventually_all.mpr hT] with L hL col
    exact ⟨(hL col).1, fun x => ((hL col).2 x).trans
      (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ col))⟩
  let bound (n : ℕ) := ∑' o : I n, (C₀ * ‖Bmul‖) * (m o.val).toReal
  have hPeriodMass : ∀ᶠ L : ℝ in atTop, ∀ o, (A L o).variation univ ≤ m o := by
    filter_upwards [hCut,eventually_gt_atTop (0 : ℝ)] with L hL hp
    exact (hL hp).1
  obtain ⟨hBound, hPeriodBound, hPeriod⟩ := routeB_testedOrderSums_tendsto_of_variation
    order A Row (fun L o => T L o.1) (fun o => G o.1) hC₀
    (hTests.mono fun _ h o => h o.1) (fun o => (hProfile o.1).1) m hMass hPeriodMass hRows hVar
  refine ⟨fun n => ‖scale‖ * bound n, hBound.mul_left _, ?_, ?_, ?_⟩
  · filter_upwards [hCut,hGuards,hTests,packet8_fixedShell_eventually_lt_jointStop D j]
      with L hL hR hT hStop hpos
    let NRow (N : ℕ) (o : SelectedP180ScalarOccurrence) :=
      selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hpos,N⟩ g j (U ⟨D,L,hpos,N⟩) o
    let S (N n : ℕ) := ∑' o : I n, ∫ᵛ x, T L o.val.1 x ∂[Bmul; NRow N o.val]
    have hLog : ∀ᶠ N : ℕ in atTop, ∀ n, logOrder L hpos N n = scale * S N n := by
      filter_upwards [(hL hpos).2.1,hR hpos] with N hN hGuard n
      let w : Window := ⟨D,L,hpos,N⟩
      letI : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
        ⟨mul_pos (packet7InitialRadius_half_pos D) hpos⟩
      cases n with
      | zero =>
        have : IsEmpty (I 0) := ⟨fun o => Nat.succ_ne_zero _ o.property⟩
        simp only [S, tsum_empty, mul_zero]
        have hZero : routeBWindowShellLogOrder w g F j 0 = fun _ => 0 := by
          funext t
          simp [routeBWindowShellLogOrder, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
        change gmt20MixedDerivative (routeBWindowShellLogOrder w g F j 0) = 0
        rw [hZero]
        simp [gmt20MixedDerivative]
      | succ r =>
        have hRowMass : (∑' o, (NRow N o).variation univ) ≠ ⊤ :=
          ne_top_of_le_ne_top hMass (ENNReal.tsum_le_tsum hN.1)
        have hRead := routeB_colourProfileOrder_hasSum_of_sectorJets_and_bandTests
          w g j r (hStop hpos N) (U w) c a ha hN.2.1 hGuard.1 hN.2.2 hGuard.2.1 hRowMass
        simpa only [S, ← tsum_mul_left] using hRead.tsum_eq.symm
    obtain ⟨_, hNBound, hNLim⟩ := routeB_testedOrderSums_tendsto_of_variation
      order NRow (A L) (fun _ o => T L o.1) (fun o => T L o.1) hC₀
      (.of_forall fun _ o => hT o.1) (fun _ _ => tendsto_const_nhds)
      m hMass ((hL hpos).2.1.mono fun _ h => h.1) (hL hpos).1 (hL hpos).2.2
    refine ⟨?_, fun n => ((hNLim n).const_mul scale).congr' (hLog.mono fun _ h => (h n).symm)⟩
    filter_upwards [hLog,hNBound,hR hpos] with N hEq hN hGuard
    refine ⟨routeB_twoMarkWindow_hasSum_logOrders_of_scalarRegularity ⟨D,L,hpos,N⟩ g j
      (hStop hpos N) (coupled c a) hGuard, fun n => ?_⟩
    rw [hEq n, norm_mul]
    exact mul_le_mul_of_nonneg_left (hN n) (norm_nonneg _)
  · filter_upwards [hPeriodBound] with L hL n
    change ‖scale * _‖ ≤ ‖scale‖ * bound n
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hL n) (norm_nonneg _)
  · exact fun n => (hPeriod n).const_mul scale

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
