-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalFixedPeriodLogOrders
public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsUpTo
import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrencePricedCutoff
import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceVariation
import all TiltedIsing.Impl.RG.O4ReferenceLaterShellSeriesCutoffs
import all TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorOnIncoming
import all TiltedIsing.Impl.RG.FiniteWindowShellReadout

/-! # Fixed-period physical logarithmic orders from the bounded marked rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The joint-stop, retained-mode, history and ordinary-vacuum guards
on the same window, at the specified bound on source degree. -/
@[expose] def RouteBMarkedScalarWindowRegularity (w : Window) (g : ℝ) (j m : ℕ) : Prop :=
  let c := packet7InitialRadius w.D
  let P := packet7C3Parameters w.D
  let z := zAt w g j
  let X₀ := substitute (gmt20NativeShellInput P c w.L z
    (logNormalized (packet9PilotAmplitudeHistory w g
      (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))
  j < jointStop w ∧
    irModes c w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L ∧
    (∀ J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ), ScalarHistoryRegularity w g
      (packet9BareProfileFourier J (packet9InitialDensity w.D g)) (jointStop w)) ∧
    Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c w.L j z) X₀ n)‖)

/-- The bounded marked-row producer supplies the actual fixed-period
UV logarithmic orders with one summable order price. The period and plane
words come from the same selected prepared rows before the profiles.
The plane history variation and the per-word spatial mass use those same words. -/
theorem routeB_selectedFixedPeriodLogOrdersWithPlaneWordMass_of_markedRowsUpTo
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (j m : ℕ) (hm : 0 < m) (κ κ' ρ B : ℝ) (Z : ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      C ≤ B → 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ →
      ‖nativeStepRatio D g j‖ < 1/4 → Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z L))) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
        RouteBMarkedScalarWindowRegularity ⟨D,L,hL,N⟩ g j m) →
      P267MarkedRowsUpTo D g κ κ' ρ B j m
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) →
      ∃ (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
      (∑' o : Packet9MarkedOccurrence m,
        (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j Y o).variation univ) < ⊤ ∧
      (∀ f n, Even f → 2 ≤ f → n ≤ m → ∀ β col,
        (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^j)⁻¹ • x)
          ∂(Y f n β col).variation) < ⊤) ∧
      ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ),
        Packet9FourierSupportedIn band J →
        let anchor : Fin m := ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩
        let F := packet9BareProfileFourier J (packet9InitialDensity D g)
        let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
          gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
        let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j Z V
        ∃ bound : ℕ → ℝ, Summable bound ∧
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
            (∀ᶠ N in atTop,
              HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
              ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
            (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
            ∀ n, ‖periodOrder L n‖ ≤ bound n) ∧
          ∀ n, Tendsto (fun L => periodOrder L n) atTop
            (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n)) := by
  classical
  obtain ⟨C,hC,hUV⟩ := packet9MarkedOccurrence_cutoff_of_pricedWords P
  refine ⟨C,hC,?_⟩
  intro i g j m hm κ κ' ρ B Z D hCB hWide hNative hZ hCut hReg hRows
  obtain ⟨hκ,hκ',hρ,_,δ,M,U,V,Y,hδ,hM,hActivity,hSmall,hPlane,hWin,hDiff⟩ := hRows
  let anchor : Fin m := ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩
  let R : ℝ := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D / 2 * L
  let p (o : Packet9MarkedOccurrence m) := packet9MarkedOccurrenceEnvelope C j M o.2.1 o.2.2.1
  have hp : (∑' o, p o) ≠ ⊤ := by
    change (∑' o : (Fin m → Bool) × _, p o) ≠ ⊤
    rw [ENNReal.tsum_prod', tsum_fintype]
    refine (ENNReal.sum_lt_top.mpr fun χ _ => ?_).ne
    exact packet9MarkedOccurrenceEnvelope_tsum_lt_top C ρ δ j M hC.le hρ hδ hWide
      (fun p => (hM p).ne) hActivity
      ((mul_le_mul' (ENNReal.ofReal_le_ofReal hCB) le_rfl).trans_lt hSmall)
  have hR : 0 < R := by dsimp [R]; positivity
  have hZeroMass (L η : ℝ) (hη : 0 ≤ η) [Fact (0 < R*T L)]
      (A : SelectedPlaneWords) (q : PlaneInputIndex) (hf : 0 < q.1) :
      torusReceivingWordMass (T L) 0 j A q ≤ torusReceivingWordMass (T L) η j A q := by
    obtain ⟨f,n,β,col⟩ := q
    letI : Nonempty (Slots f n) := ⟨.inl ⟨0,hf⟩⟩
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hη (R • x)
  have hSide := ((tendsto_const_mul_atTop_of_pos hR).mpr tendsto_id).eventually_ge_atTop 1
  have hRatio := hZ.norm.eventually (eventually_lt_nhds
    (hNative.trans (by norm_num : (1/4 : ℝ) < 1/2)))
  let period (L : ℝ) (o : Packet9MarkedOccurrence m) :=
    packet9MarkedPeriodOccurrence D anchor j Z L (V L) o
  let plane (o : Packet9MarkedOccurrence m) := packet9MarkedPlaneOccurrence D g anchor j Y o
  let row (L : ℝ) (hL : 0 < L) (N : ℕ) (o : Packet9MarkedOccurrence m) :=
    let w : Window := ⟨D,L,hL,N⟩
    packet9MarkedPeriodOccurrence D anchor j (fun _ => zAt w g j) L (U w) o
  have hEvent : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      (∀ o, (period L o).variation univ ≤ p o) ∧
      (∀ᶠ N in atTop, (∀ o, (row L hL N o).variation univ ≤ p o) ∧
        RouteBMarkedLogWindowReady ⟨D,L,hL,N⟩ g j m (U ⟨D,L,hL,N⟩)) ∧
      ∀ o, Tendsto (fun N => VectorMeasure.etvDist (row L hL N o) (period L o)) atTop (𝓝 0) := by
    filter_upwards [hSide,hRatio,hCut,hWin,hReg] with L hSideL hRat hCutL hWinL hRegL hPos
    let w (N : ℕ) : Window := ⟨D,L,hPos,N⟩
    let : Fact (0 < R*T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hPos)⟩
    obtain ⟨hV,hU,hLim⟩ := hWinL hPos
    have hκ₀ : 0 ≤ κ' := (hκ.trans hκ').le
    have hU' := hU.mono fun N hN (χ : Fin m → Bool) (q : PlaneInputIndex)
        (hq : Even q.1 ∧ 0 < q.1 ∧ q.2.1 ≤ m) =>
      (hZeroMass L κ' hκ₀ (U (w N)) q hq.2.1).trans (hN.1 q hq)
    have hV' (_ : Fin m → Bool) (q : PlaneInputIndex) (hq : Even q.1 ∧ 0 < q.1 ∧ q.2.1 ≤ m) :=
      (hZeroMass L κ' hκ₀ (V L) q hq.2.1).trans (hV q hq)
    obtain ⟨hRows,hPeriod,hVar⟩ := hUV i g j L hPos anchor (fun _ N => U (w N))
      (fun _ => V L) (fun _ => M) (Z L) hSideL hRat (hCutL hPos)
      (fun _ => hM) hU' hV' (fun _ => hLim)
    refine ⟨hPeriod, ?_, hVar⟩
    filter_upwards [hRows,hU,hRegL hPos] with N hPrice hUN hGuards
    obtain ⟨hStop,hModes,hRegN,hVac⟩ := hGuards
    refine ⟨hPrice,hStop,hModes,hRegN,hVac,?_,hUN.2⟩
    intro f n legs col hEven hf hn
    exact wordFinite_of_torusMass (T L) R κ' hκ₀ hf _
      ((hUN.1 ⟨f,n,legs,col⟩ ⟨hEven,hf,hn⟩).trans_lt (hM _))
  have hPeriod : ∀ᶠ L : ℝ in atTop, ∀ o, (period L o).variation univ ≤ p o := by
    filter_upwards [hEvent, eventually_gt_atTop (0 : ℝ)] with L hL hPos
    exact (hL hPos).1
  have hVariation (o : Packet9MarkedOccurrence m) :
      Tendsto (fun L => VectorMeasure.etvDist (period L o) (plane o)) atTop (𝓝 0) := by
    let d := o.2.2.1
    let word (k : Fin (d.r + 1)) := inputTuple o.2.1 d.r ⟨d,rfl⟩ k
    have hActive (k : Fin (d.r + 1)) :
        Even (word k).1 ∧ 0 < (word k).1 ∧ (word k).2.1 ≤ m := by
      exact ⟨d.fields_even k,d.fields_positive k,by
        change d.sources k ≤ m
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _
          (d.sourceSlots_ordered k).injective⟩
    let E := ∑ k, M (word k)
    have hE : E ≠ ⊤ := (ENNReal.sum_lt_top.mpr fun k _ => hM (word k)).ne
    let diff (L : ℝ) (k : Fin (d.r + 1)) := if hL : 0 < L then
      letI : Fact (0 < R * T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∫⁻ y, referenceUV_torusSteinerWeight (R * T L) 0 (R • y)
        ∂(selectedPlaneVertexInput d (V L) o.2.1 k -
          selectedPlaneVertexInput d Y o.2.1 k).variation
      else 0
    have hDiff₀ (k : Fin (d.r + 1)) : Tendsto (fun L => diff L k) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hDiff (word k) (hActive k)) (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      letI : Fact (0 < R * T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      letI : Nonempty (Slots (d.fields k) (d.sources k)) := ⟨.inl ⟨0,d.fields_positive k⟩⟩
      simp only [diff, dite_eq_left hL, torusReceivingWordMass, word, inputTuple,
        Fin.cast_eq_self, selectedPlaneVertexInput, R, T, D]
      exact lintegral_mono fun y => referenceTorus_torusSteinerWeight_mono _ hκ.le _
    let ε (L : ℝ) := ∑ k, diff L k
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun k _ => hDiff₀ k)
    have hY (k : Fin (d.r + 1)) :
        (∫⁻ y, referencePlanar_steinerWeight 0 (R • y)
          ∂(selectedPlaneVertexInput d Y o.2.1 k).variation) ≤ M (word k) := by
      letI : Nonempty (Slots (d.fields k) (d.sources k)) := ⟨.inl ⟨0,d.fields_positive k⟩⟩
      exact (lintegral_mono fun y => referencePlanar_steinerWeight_mono_parameter κ' 0
        (hκ.trans hκ').le (R • y)).trans (hPlane (word k) (hActive k))
    refine packet9MarkedOccurrence_variation_tendsto_of_preparedWordVariation P i g j
      anchor o V Y Z E hE ε hε hNative hZ (fun k => (hY k).trans_lt (hM (word k))) ?_
    filter_upwards [hWin] with L hL
    intro hPos k
    letI : Nonempty (Slots (d.fields k) (d.sources k)) := ⟨.inl ⟨0,d.fields_positive k⟩⟩
    letI : Fact (0 < R * T L) := ⟨mul_pos hR (mul_pos (packet7InitialRadius_half_pos D) hPos)⟩
    have hEk : M (word k) ≤ E :=
      Finset.single_le_sum (f := fun l => M (word l)) (fun _ _ => zero_le) (Finset.mem_univ k)
    have hεk : diff L k ≤ ε L :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)
    refine ⟨(lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar
      (R * T L) 0 le_rfl (R • y)).trans ((hY k).trans hEk), ?_, ?_⟩
    · exact (lintegral_mono fun y => referenceTorus_torusSteinerWeight_mono (R*T L)
        (hκ.trans hκ').le (R • y)).trans (((hL hPos).1 (word k) (hActive k)).trans hEk)
    · simpa only [diff, dite_eq_left hPos, d, T, R, D] using hεk
  have hPlanePrice (o : Packet9MarkedOccurrence m) : (plane o).variation univ ≤ p o :=
    o4Variation_univ_le_of_tendsto atTop (fun L => period L o) (plane o) (p o)
      (hVariation o) (hPeriod.mono fun _ h => h o)
  refine ⟨V,Y,(ENNReal.tsum_le_tsum hPlanePrice).trans_lt (lt_top_iff_ne_top.mpr hp),?_,?_⟩
  · intro f n he hf hn β col
    exact (hPlane ⟨f,n,β,col⟩ ⟨he,zero_lt_two.trans_le hf,hn⟩).trans_lt (hM _)
  intro J band hJ
  obtain ⟨bound,hBound,hFixed⟩ := routeB_fixedPeriodLogOrders_of_pricedWindows D g j hm
    J hJ anchor (fun _ => Z) U V p hp hEvent
  obtain ⟨_,_,_,hLimit⟩ := routeB_markedTestedPeriodOrders_tendsto_of_variation D g anchor
    J hJ j Z V Y p hp hPeriod hPlanePrice hVariation
  exact ⟨bound,hBound,hFixed,hLimit⟩

/-- The bounded marked-row producer supplies the actual fixed-period
UV logarithmic orders with one summable order price. The period and plane
words come from the same selected prepared rows before the profiles.
The plane history variation is retained on those words. -/
theorem routeB_selectedFixedPeriodLogOrdersWithPlaneVariation_of_markedRowsUpTo
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (j m : ℕ) (hm : 0 < m) (κ κ' ρ B : ℝ) (Z : ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      C ≤ B → 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ →
      ‖nativeStepRatio D g j‖ < 1/4 → Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z L))) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
        RouteBMarkedScalarWindowRegularity ⟨D,L,hL,N⟩ g j m) →
      P267MarkedRowsUpTo D g κ κ' ρ B j m
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) →
      ∃ (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
      (∑' o : Packet9MarkedOccurrence m,
        (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j Y o).variation univ) < ⊤ ∧
      ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ),
        Packet9FourierSupportedIn band J →
        let anchor : Fin m := ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩
        let F := packet9BareProfileFourier J (packet9InitialDensity D g)
        let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
          gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
        let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j Z V
        ∃ bound : ℕ → ℝ, Summable bound ∧
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
            (∀ᶠ N in atTop,
              HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
              ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
            (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
            ∀ n, ‖periodOrder L n‖ ≤ bound n) ∧
          ∀ n, Tendsto (fun L => periodOrder L n) atTop
            (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n)) := by
  obtain ⟨C,hC,hRead⟩ := routeB_selectedFixedPeriodLogOrdersWithPlaneWordMass_of_markedRowsUpTo P
  refine ⟨C,hC,?_⟩
  intro i g j m hm κ κ' ρ B Z D hCB hWide hNative hZ hCut hReg hRows
  obtain ⟨V,Y,hVariation,_,hRead⟩ :=
    hRead i g j m hm κ κ' ρ B Z hCB hWide hNative hZ hCut hReg hRows
  exact ⟨V,Y,hVariation,hRead⟩

/-- The bounded marked-row producer supplies the actual fixed-period
UV logarithmic orders with one summable order price. The period and plane
words come from the same selected prepared rows before the profiles. -/
theorem routeB_selectedFixedPeriodLogOrders_of_markedRowsUpTo
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
      (j m : ℕ) (hm : 0 < m) (κ κ' ρ B : ℝ) (Z : ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      C ≤ B → 32 * Real.sqrt (384 / Real.pi^2) ≤ ρ →
      ‖nativeStepRatio D g j‖ < 1/4 → Tendsto Z atTop (𝓝 (nativeStepRatio D g j)) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z L))) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
        RouteBMarkedScalarWindowRegularity ⟨D,L,hL,N⟩ g j m) →
      P267MarkedRowsUpTo D g κ κ' ρ B j m
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) →
      ∃ (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords),
      ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (band : ℝ),
        Packet9FourierSupportedIn band J →
        let anchor : Fin m := ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩
        let F := packet9BareProfileFourier J (packet9InitialDensity D g)
        let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
          gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
        let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j Z V
        ∃ bound : ℕ → ℝ, Summable bound ∧
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
            (∀ᶠ N in atTop,
              HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
              ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
            (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
            ∀ n, ‖periodOrder L n‖ ≤ bound n) ∧
          ∀ n, Tendsto (fun L => periodOrder L n) atTop
            (𝓝 (routeBMarkedTestedPlaneOrder D g anchor J j Y n)) := by
  obtain ⟨C,hC,hRead⟩ := routeB_selectedFixedPeriodLogOrdersWithPlaneVariation_of_markedRowsUpTo P
  refine ⟨C,hC,?_⟩
  intro i g j m hm κ κ' ρ B Z D hCB hWide hNative hZ hCut hReg hRows
  obtain ⟨V,Y,_,hRead⟩ := hRead i g j m hm κ κ' ρ B Z hCB hWide hNative hZ hCut hReg hRows
  exact ⟨V,Y,hRead⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
