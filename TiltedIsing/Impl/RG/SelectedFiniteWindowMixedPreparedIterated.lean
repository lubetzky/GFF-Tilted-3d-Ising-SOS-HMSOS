-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedPreparedCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMixedFibrePeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorIterated
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.JointStepGuards

/-! # The same ordered two-mark words through cutoff and period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The raw two-mark plane cut retains the order of both source slots,
including when both slots are allocated to one vertex. -/
@[expose] noncomputable def finiteWindowMixedPreparedRawPlaneAtRatio
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℂ)
    (col : Fin 2 → Fin 3) (Y : SelectedPlaneWords) (p : Σ r, FiniteWindowMixedCutIndex r) :
    VM (finiteWindowGroupedCut p.2.2.1 p.2.2.2).degree 2 :=
  let σ : Fin 2 → Fin (p.1+1) := ![p.2.1.2,p.2.1.1]
  (finiteWindowGroupedCut p.2.2.1 p.2.2.2).coefficient (nativePositionShellGeometryPAtRatio D j z) 0
    (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2) (finiteWindowAllocationSlots σ)
    (fun k => Y (p.2.2.1 k).1.val (finiteWindowAllocationDegree σ k) (p.2.2.1 k).2
      (fun v => col ((finiteWindowAllocationSlots σ).symm ⟨k,v⟩)))
    (fun _ => 1) ((p.1+1 : ℂ)⁻¹)

/-- The two-mark successor uses one retained-cut price through both
limits. The cutoff-free signed table is the physical table in the
period comparison, including the allocations with both marks at one
vertex. -/
theorem finiteWindowMixedPreparedIterated_withPlaneReads_of_wordPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ κ' ρ : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 0 < ρ →
      ∀ (U : {L : ℝ // 0 < L} → ℕ → SelectedPlaneWords) (V : {L : ℝ // 0 < L} → SelectedPlaneWords)
        (Y : SelectedPlaneWords) (col : Fin 2 → Fin 3) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D/2*L.val,mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let w (L : Side) (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let I := Σ r, FiniteWindowMixedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
      let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
      let label := finiteWindowMixedPreparedCutLabel col
      let raw (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        fun z => finiteWindowMixedPreparedRawAtRatio D L.val j z col
      let signed := finiteWindowMixedPreparedSignedRows col
      let vin (A : SelectedPlaneWords) (p : PlaneInputIndex) := A p.1 p.2.1 p.2.2.1 p.2.2.2
      let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ 2
      let mass (κ : ℝ) (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x) ∂μ.variation
      let outMass (κ : ℝ) (L : Side) (q : SectorWord 2) (μ : VM q.1 2) :=
        letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
        nativeJetMass (T L).val κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) μ
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201) →
      (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) →
      (∀ L p, active p → IsFiniteMeasure (vin (V L) p).variation) →
      (∀ p, active p → (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(vin Y p).variation) < ⊤) →
      (∀ p, active p → ∃ e, e < ⊤ ∧ ∀ᶠ L in l, mass κ L (vin (V L) p) ≤ e ∧ mass κ L (vin Y p) ≤ e) →
      (∀ p, active p → Tendsto (fun L => mass κ L (vin (V L) p - vin Y p)) l (𝓝 0)) →
      (∀ᶠ L in l, (∀ᶠ N : ℕ in atTop, ∀ p, active p → IsFiniteMeasure (vin (U L N) p).variation) ∧
        ∀ p, active p → Tendsto (fun N => VectorMeasure.etvDist (vin (U L N) p) (vin (V L) p)) atTop (𝓝 0)) →
      ∀ e : I → ℝ≥0∞, (∑' p, e p) < ⊤ →
      (∀ᶠ L in l, ∀ᶠ N : ℕ in atTop, ∀ p,
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        nativeJetMass (T L).val κ' (3*ρ/4) R R (dirs p) (raw L (zAt (w L N) g j) (U L N) p) ≤ e p) →
      ∃ (u : Side → ℕ → ∀ q : SectorWord 2, VM q.1 2)
        (v : Side → ∀ q : SectorWord 2, VM q.1 2) (y : ∀ q : SectorWord 2, VM q.1 2)
        (E : SectorWord 2 → ℝ≥0∞), (∑' q, E q) < ⊤ ∧
        (∀ᶠ L in l,
          signed (Z (j+1) L.val) (raw L (Z j L.val) (V L)) (v L) ∧
          (∀ q, 0 < q.1 → outMass κ' L q (v L q) ≤ E q) ∧
          (∀ᶠ N : ℕ in atTop, signed (zAt (w L N) g (j+1)) (raw L (zAt (w L N) g j) (U L N)) (u L N) ∧
            ∀ q, 0 < q.1 → outMass κ' L q (u L N q) ≤ E q) ∧
          ∀ q, 0 < q.1 → Tendsto (fun N => VectorMeasure.etvDist (u L N q) (v L q)) atTop (𝓝 0)) ∧
        (∀ q, nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ' ρ (R/2) (R/2)
          (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => y q) ≤ E q) ∧
        (finiteWindowMixedPreparedSignedRows col (nativeStepRatio D g (j+1))
          (finiteWindowMixedPreparedRawPlaneAtRatio D j (nativeStepRatio D g j) col Y) y) ∧
        ∀ q, Tendsto (fun L =>
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ ((R/2) • x)
            ∂(v L q - y q).variation) l (𝓝 0) := by
  classical
  obtain ⟨κ₀,hκ₀,HVolume⟩ := finiteWindowMixedFibre_period_of_pricedWords P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ κ' ρ hκ hReserve hκcap hρ U V Y col Z D Side l T w R hR I K dirs label raw signed
    vin active mass outMass hNative hPeriod hCut hFinite hY hBounds hDiff hCutWords e he hPrice
  have haIn : 0 < 3*ρ/4 := by positivity
  have hκ' := hκ.trans hReserve
  have hL : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  haveI : l.NeBot := comap_val_atTop_neBot
  have HGuard := hL.eventually (MarkedSuccessor.cutoff_guards_of_ratioPassages D g j Z hNative hPeriod hCut)
  let E₀ (q : SectorWord 2) := ∑' p : label ⁻¹' {q}, (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ')) * e p.val
  have hE₀ : (∑' q, E₀ q) < ⊤ := by
    simp only [E₀,ENNReal.tsum_fiberwise _ label,ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by finiteness) he
  let Good (L : Side) (u : ℕ → ∀ q : SectorWord 2, VM q.1 2) (v : ∀ q : SectorWord 2, VM q.1 2) :=
    (∀ p, letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
      nativeJetMass (T L).val κ' (3*ρ/4) R R (dirs p) (raw L (Z j L.val) (V L) p) ≤ e p) ∧
    signed (Z (j+1) L.val) (raw L (Z j L.val) (V L)) v ∧
    (∀ q, 0 < q.1 → outMass κ' L q (v q) ≤ E₀ q) ∧
    (∀ᶠ N : ℕ in atTop, signed (zAt (w L N) g (j+1)) (raw L (zAt (w L N) g j) (U L N)) (u N) ∧
      ∀ q, 0 < q.1 → outMass κ' L q (u N q) ≤ E₀ q) ∧
    ∀ q, 0 < q.1 → Tendsto (fun N => VectorMeasure.etvDist (u N q) (v q)) atTop (𝓝 0)
  have hGood : ∀ᶠ L in l, ∃ S : (ℕ → ∀ q : SectorWord 2, VM q.1 2) × (∀ q : SectorWord 2, VM q.1 2),
      Good L S.1 S.2 := by
    filter_upwards [HGuard,hCutWords,hPrice] with L hG hW hP
    obtain ⟨hz,hzCut,hZ,hZCut,hDiv⟩ := hG L.property
    have hPr : ∀ᶠ N : ℕ in atTop, ρ * Real.sqrt (‖(1+zAt (w L N) g (j+1))⁻¹‖/2) ≤ 3*ρ/4 ∧
        ∀ p, letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
          nativeJetMass (T L).val κ' (3*ρ/4) R R (dirs p) (raw L (zAt (w L N) g j) (U L N) p) ≤ e p :=
      (hDiv.and hP).mono fun _ hN =>
        ⟨MarkedSuccessor.fullDegreePrice_of_smallDisc hρ.le hN.1.2,hN.2⟩
    have hFiniteL : ∀ᶠ N : ℕ in atTop, ∀ f m β χ, Even f → 0 < f → m ≤ 2 →
        IsFiniteMeasure (U L N f m β χ).variation :=
      hW.1.mono fun _ hN f m β χ hf hf₀ hm => hN ⟨f,m,β,χ⟩ ⟨hf,hf₀,hm⟩
    have hCutL (f m : ℕ) (β : Fin f → SelectedPlaneLeg) (χ : Fin m → Fin 3)
        (hf : Even f) (hf₀ : 0 < f) (hm : m ≤ 2) :
        Tendsto (fun N => VectorMeasure.etvDist (U L N f m β χ) (V L f m β χ)) atTop (𝓝 0) :=
      hW.2 ⟨f,m,β,χ⟩ ⟨hf,hf₀,hm⟩
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    have hPr' : ∀ᶠ N : ℕ in atTop, ρ * Real.sqrt (‖(1+zAt (w L N) g (j+1))⁻¹‖/2) ≤ 3*ρ/4 ∧
        ∀ p : I, nativeJetMass (T L).val κ' (3*ρ/4) R R (dirs p)
          (finiteWindowMixedPreparedRawAtRatio D L.val j (zAt (w L N) g j) col (U L N) p) ≤ e p := hPr
    obtain ⟨hRaw,u,v,hU,hV,hVPrice,hUPrice,hLim⟩ := finiteWindowMixedPreparedCutoff_of_allocatedWords D L.val
      L.property g j κ' ρ (3*ρ/4) hκ' hρ haIn (Z j L.val) (Z (j+1) L.val) hz hZ (U L) (V L) col e he
      hzCut hZCut hFiniteL hCutL hPr'
    refine ⟨⟨u,v⟩,hRaw,hV,hVPrice,(hU.and hUPrice),?_⟩
    intro q hq
    letI : Nonempty (Slots q.1 2) := ⟨.inl ⟨0,hq⟩⟩
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hLim q hq) (fun _ => bot_le) fun N => ?_
    rw [VectorMeasure.etvDist,← lintegral_one]
    exact lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le ((R/2)*(T L).val) κ' hκ'.le ((R/2) • x)
  let Tables := (ℕ → ∀ q : SectorWord 2, VM q.1 2) × (∀ q : SectorWord 2, VM q.1 2)
  let S (L : Side) : Tables := if h : ∃ S : Tables, Good L S.1 S.2 then h.choose else 0
  have hS : ∀ᶠ L in l, Good L (S L).1 (S L).2 := hGood.mono fun L h => by
    have hh : ∃ S : Tables, Good L S.1 S.2 := h
    rw [show S L = hh.choose from dite_eq_left hh]
    exact hh.choose_spec
  let z (j : ℕ) := nativeStepRatio D (g : ℂ) j
  have hInv : ∀ᶠ L in l, ‖(1+Z (j+1) L.val)⁻¹‖ ≤ 9/8 := by
    have hNorm := (hPeriod (j+1)).norm.eventually
      (Iio_mem_nhds ((hNative (j+1)).trans_lt (by norm_num : (1:ℝ)/201 < 1/17)))
    exact (hL.eventually hNorm).mono fun L hL => (norm_inv_one_add_le_of_small hL.le).trans (by norm_num)
  have hp (p : I) (k : Fin (p.1+1)) :
      active (finiteWindowAllocatedInputIndex col (![p.2.1.2,p.2.1.1] : Fin 2 → Fin (p.1+1)) k (p.2.2.1 k)) := by
    refine ⟨(p.2.2.1 k).1.property.1,(p.2.2.1 k).1.property.2,?_⟩
    let σ : Fin 2 → Fin (p.1+1) := ![p.2.1.2,p.2.1.1]
    change finiteWindowAllocationDegree σ k ≤ 2
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : {a : Fin 2 // σ a = k} → Fin 2) Subtype.val_injective
  have hY' (p : PlaneInputIndex) (hp : active p) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(vin Y p).variation) < ⊤ := by
    letI : Nonempty (Slots p.1 p.2.1) := ⟨.inl ⟨0,hp.2.1⟩⟩
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hReserve.le (R • x)).trans_lt (hY p hp)
  have hCaps (p : I) : ∃ cap : ℝ≥0∞, cap < ⊤ ∧ ∀ᶠ L in l, ∀ k : Fin (p.1+1),
      let q := finiteWindowAllocatedInputIndex col (![p.2.1.2,p.2.1.1] : Fin 2 → Fin (p.1+1)) k (p.2.2.1 k)
      mass κ L (vin (V L) q) ≤ cap ∧ mass κ L (vin Y q) ≤ cap := by
    choose cap hCap hCapBound using fun k : Fin (p.1+1) => hBounds _ (hp p k)
    refine ⟨∑ k, cap k,ENNReal.sum_lt_top.mpr fun k _ => hCap k,?_⟩
    filter_upwards [eventually_all.mpr hCapBound] with L hL k
    have hk : cap k ≤ ∑ k, cap k := Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)
    exact ⟨(hL k).1.trans hk,(hL k).2.trans hk⟩
  obtain ⟨y,E₁,hE₁,hSigned,hVPrice,hYPrice,hLim⟩ := HVolume i (g : ℂ) j κ κ' ρ (3*ρ/4)
    hκ hReserve hκcap hρ haIn V Y col (Z j) (z j) (fun L : Side => Z (j+1) L.val) (z (j+1))
    ((hNative j).trans (by norm_num)) ((hNative j).trans_lt (by norm_num)) (hPeriod j)
    (ne_zero_of_norm_sub_one_lt_one (by simpa only [add_sub_cancel_left] using (hNative (j+1)).trans_lt (by norm_num)))
    ((hPeriod (j+1)).comp hL) (fun L p k => hFinite L _ (hp p k)) (fun p k => hY' _ (hp p k))
    (fun p k => hY _ (hp p k)) hCaps (fun p k => hDiff _ (hp p k)) e he
    ((hS.and hInv).mono fun L hL => ⟨MarkedSuccessor.fullDegreePrice_of_smallDisc hρ.le hL.2,hL.1.1⟩)
    (fun L => (S L).2) (hS.mono fun L hL => hL.2.1)
  refine ⟨fun L => (S L).1,fun L => (S L).2,y,fun q => E₀ q + E₁ q,?_,?_,?_,hSigned,hLim⟩
  · rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hE₀,hE₁⟩
  · filter_upwards [hS] with L hL
    obtain ⟨_,hV,hP,hU,hLim⟩ := hL
    refine ⟨hV,fun q hq => (hP q hq).trans le_self_add,?_,hLim⟩
    exact hU.mono fun _ hN => ⟨hN.1,fun q hq => (hN.2 q hq).trans le_self_add⟩
  · exact fun q => (hYPrice q).trans le_add_self

/-- Project the cutoff and period estimates from the signed plane construction. -/
theorem finiteWindowMixedPreparedIterated_of_wordPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ κ' ρ : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 0 < ρ →
      ∀ (U : {L : ℝ // 0 < L} → ℕ → SelectedPlaneWords) (V : {L : ℝ // 0 < L} → SelectedPlaneWords)
        (Y : SelectedPlaneWords) (col : Fin 2 → Fin 3) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D/2*L.val,mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let w (L : Side) (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let I := Σ r, FiniteWindowMixedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
      let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
      let label := finiteWindowMixedPreparedCutLabel col
      let raw (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        fun z => finiteWindowMixedPreparedRawAtRatio D L.val j z col
      let signed := finiteWindowMixedPreparedSignedRows col
      let vin (A : SelectedPlaneWords) (p : PlaneInputIndex) := A p.1 p.2.1 p.2.2.1 p.2.2.2
      let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ 2
      let mass (κ : ℝ) (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x) ∂μ.variation
      let outMass (κ : ℝ) (L : Side) (q : SectorWord 2) (μ : VM q.1 2) :=
        letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
        nativeJetMass (T L).val κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) μ
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201) →
      (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) →
      (∀ L p, active p → IsFiniteMeasure (vin (V L) p).variation) →
      (∀ p, active p → (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(vin Y p).variation) < ⊤) →
      (∀ p, active p → ∃ e, e < ⊤ ∧ ∀ᶠ L in l, mass κ L (vin (V L) p) ≤ e ∧ mass κ L (vin Y p) ≤ e) →
      (∀ p, active p → Tendsto (fun L => mass κ L (vin (V L) p - vin Y p)) l (𝓝 0)) →
      (∀ᶠ L in l, (∀ᶠ N : ℕ in atTop, ∀ p, active p → IsFiniteMeasure (vin (U L N) p).variation) ∧
        ∀ p, active p → Tendsto (fun N => VectorMeasure.etvDist (vin (U L N) p) (vin (V L) p)) atTop (𝓝 0)) →
      ∀ e : I → ℝ≥0∞, (∑' p, e p) < ⊤ →
      (∀ᶠ L in l, ∀ᶠ N : ℕ in atTop, ∀ p,
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        nativeJetMass (T L).val κ' (3*ρ/4) R R (dirs p) (raw L (zAt (w L N) g j) (U L N) p) ≤ e p) →
      ∃ (u : Side → ℕ → ∀ q : SectorWord 2, VM q.1 2)
        (v : Side → ∀ q : SectorWord 2, VM q.1 2) (y : ∀ q : SectorWord 2, VM q.1 2)
        (E : SectorWord 2 → ℝ≥0∞), (∑' q, E q) < ⊤ ∧
        (∀ᶠ L in l,
          signed (Z (j+1) L.val) (raw L (Z j L.val) (V L)) (v L) ∧
          (∀ q, 0 < q.1 → outMass κ' L q (v L q) ≤ E q) ∧
          (∀ᶠ N : ℕ in atTop, signed (zAt (w L N) g (j+1)) (raw L (zAt (w L N) g j) (U L N)) (u L N) ∧
            ∀ q, 0 < q.1 → outMass κ' L q (u L N q) ≤ E q) ∧
          ∀ q, 0 < q.1 → Tendsto (fun N => VectorMeasure.etvDist (u L N q) (v L q)) atTop (𝓝 0)) ∧
        (∀ q, nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ' ρ (R/2) (R/2)
          (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => y q) ≤ E q) ∧
        ∀ q, Tendsto (fun L =>
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ ((R/2) • x)
            ∂(v L q - y q).variation) l (𝓝 0) := by
  obtain ⟨κ₀, hκ₀, H⟩ := finiteWindowMixedPreparedIterated_withPlaneReads_of_wordPassages P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j κ κ' ρ hκ hReserve hκcap hρ U V Y col Z D Side l T w R hR I K dirs label raw signed
    vin active mass outMass hNative hPeriod hCut hFinite hY hBounds hDiff hCutWords e he hPrice
  obtain ⟨u, v, y, E, hE, hV, hY, _, hPer⟩ := H i g j κ κ' ρ hκ hReserve hκcap hρ
    U V Y col Z hNative hPeriod hCut hFinite hY hBounds hDiff hCutWords e he hPrice
  exact ⟨u, v, y, E, hE, hV, hY, hPer⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
