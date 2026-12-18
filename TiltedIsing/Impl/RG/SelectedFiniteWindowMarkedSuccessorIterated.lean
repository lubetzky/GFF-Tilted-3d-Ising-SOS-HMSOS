-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorPlaneWords
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorCutoff
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorSigned
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedAtomicFibre
import TiltedIsing.Impl.Reference.JointStepGuards

/-! # Alignment of the one-mark cutoff and physical-period successors -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A cutoff-free table already selected for the period passage is also
the fixed-period cutoff limit. A setwise signed sum determines the entire
fibre, including its atom at coincident displacement. -/
theorem cutoff_tendsto_of_signedPeriodWords
    (T κ R ρ a : ℝ) (hT : 0 < T) (hκ : 0 < κ) (hR : 0 < R) (hρ : 0 < ρ) (ha : 0 < a)
    (G : ℕ → NativePositionShellGeometry) (G₀ : NativePositionShellGeometry)
    (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (z : ℕ → ℂ) (z₀ : ℂ) (hz : Tendsto z atTop (𝓝 z₀)) (hζ₀ : 1+z₀ ≠ 0)
    (e : Cut → ℝ≥0∞) (he : (∑' p, e p) < ⊤)
    (hRaw : ∀ p, Tendsto (fun N => VectorMeasure.etvDist (raw (G N) (U N) col p)
      (raw G₀ V col p)) atTop (𝓝 0))
    (E : Row → ℝ≥0∞) (hE : (∑' p, E p) < ⊤)
    (u : ℕ → ∀ q : SectorWord 1, VM q.1 1) (v : ∀ q : SectorWord 1, VM q.1 1) :
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let H := nativePositionTrimGeometryT T R hR
    let A (N : ℕ) := row (G N) H (1+z N) (U N) col
    let B := row G₀ H (1+z₀) V col
    let signed (Y : ∀ p : Row, VM (degree p) 1) (w : ∀ q : SectorWord 1, VM q.1 1) :=
      ∀ q F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
          (show label col p.val = q from p.property)) (Y p.val)) F) (w q F)
    (∀ᶠ N in atTop, ‖(1+z N)⁻¹‖ₑ ≤ 2 ∧
      ∀ p, nativeJetMass T κ a R R ((cut p).directions (inputDirs p)) (raw (G N) (U N) col p) ≤ e p) →
    (∀ᶠ N in atTop, ∀ p, nativeJetMass T κ ρ (R/2) (R/2)
      (selectedPlaneDirections ∘ (label col p).2.1) (A N p) ≤ E p) →
    (∀ᶠ N in atTop, signed (A N) (u N)) → signed B v →
    (∀ᶠ N in atTop, ∀ q, 0 < q.1 →
      nativeJetMass T κ ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (u N q) ≤
        ∑' p : label col ⁻¹' {q}, E p.val) ∧
    ∀ q, 0 < q.1 → Tendsto (fun N => ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ ((R/2) • x)
      ∂(u N q - v q).variation) atTop (𝓝 0) := by
  classical
  intro H A B signed hPrice hRowPrice hu hv
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let bounded (N : ℕ) := ‖(1+z N)⁻¹‖ₑ ≤ 2 ∧
    ∀ p, nativeJetMass T κ a R R ((cut p).directions (inputDirs p)) (raw (G N) (U N) col p) ≤ e p
  obtain ⟨N₀,hN₀⟩ := hPrice.exists
  let index (N : ℕ) := if bounded N then N else N₀
  have hIndex : index =ᶠ[atTop] id := hPrice.mono fun N hN => ite_eq_left hN
  have hBounded (N : ℕ) : bounded (index N) := by
    by_cases h : bounded N
    · simpa only [index,ite_eq_left h] using h
    · simpa only [index,ite_eq_right h] using hN₀
  have hIndexLim : Tendsto index atTop atTop := tendsto_id.congr' hIndex.symm
  have hFinite (N : ℕ) (p : Cut) : IsFiniteMeasure (raw (G (index N)) (U (index N)) col p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
      (cut p).degree_pos ((cut p).directions (inputDirs p)) _
      (((hBounded N).2 p).trans_lt ((ENNReal.le_tsum p).trans_lt he))
  have hFixed (p : Cut) : IsFiniteMeasure (raw G₀ V col p).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a R R hκ.le ha hR
      (cut p).degree_pos ((cut p).directions (inputDirs p)) _
      ((rawPrice_le_of_cutoff T κ R a G G₀ U V col e (hPrice.mono fun _ h => h.2) hRaw p).trans_lt
        ((ENNReal.le_tsum p).trans_lt he))
  have hRows := row_cutoff_tendsto_of_rawLimits T κ R a hT hκ hR ha (G ∘ index) G₀
    (U ∘ index) V col (z ∘ index) z₀ (hz.comp hIndexLim) hζ₀ e he hFinite hFixed
    (fun p => (hRaw p).comp hIndexLim) (Eventually.of_forall hBounded)
  have hLim (p : Row) : Tendsto (fun N => VectorMeasure.etvDist (A N p) (B p)) atTop (𝓝 0) :=
    (hRows p).congr' (hIndex.mono fun N hN => by simp only [Function.comp_apply,hN,id_eq]; rfl)
  obtain ⟨v',hv',_,_,huMass,hVar⟩ := finiteWindowPreparedFibre_cutoff_of_rowLimits T κ ρ (R/2)
    hκ.le hρ (half_pos hR) (label col) (fun p => (word p).1.property.2)
    A B u E hE hu hRowPrice hLim
  have hEq : v' = v := by
    funext q
    apply VectorMeasure.ext
    intro F hF
    exact (hv' q F hF).unique (hv q F hF)
  exact ⟨huMass,hEq ▸ hVar⟩

/-- The finite-cutoff signed table and the plane comparison use one
cutoff-free physical table. One finite price bounds all three on their
respective tails, including the restored contact fibres. -/
theorem exists_iteratedWords_of_cutoffPrices
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ κ' ρ aIn : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 0 < ρ → 0 < aIn →
      ∀ (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords)
        (col : Fin 1 → Fin 3) (z : ℝ → ℂ) (z₀ : ℂ)
        (a : {L : ℝ // 0 < L} → ℂ) (a₀ : ℂ),
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D/2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let alloc (p : Cut) : Fin 1 → Fin (p.1+1) := fun _ => p.2.1
      let word (Y : SelectedPlaneWords) (p : Cut) (k : Fin (p.1+1)) :=
        Y (p.2.2.1 k).1.val (finiteWindowAllocationDegree (alloc p) k) (p.2.2.1 k).2
          (fun v => col ((finiteWindowAllocationSlots (alloc p)).symm ⟨k,v⟩))
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x) ∂μ.variation
      let G (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        selectedTorusGeometryAtRatio D (z L.val) j L.val
      let H (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        nativePositionTrimGeometryT (T L).val R hR
      let G₀ := nativePositionShellGeometryPAtRatio D j z₀
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z₀‖ < 1/4 → Tendsto z atTop (𝓝 z₀) →
      1+a₀ ≠ 0 → Tendsto a l (𝓝 a₀) →
      (∀ L p k, IsFiniteMeasure (word (U L) p k).variation) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p, ∃ cap : ℝ≥0∞, cap < ⊤ ∧ ∀ᶠ L in l, ∀ k,
        mass L (word (U L) p k) ≤ cap ∧ mass L (word V p k) ≤ cap) →
      (∀ p k, Tendsto (fun L => mass L (word (U L) p k - word V p k)) l (𝓝 0)) →
      let A (L : Side) := row (G L) (H L) (1+a L) (U L) col
      let B := row G₀ nativePositionTrimGeometryP (1+a₀) V col
      let signed (Y : ∀ p : Row, VM (degree p) 1) (y : ∀ q : SectorWord 1, VM q.1 1) :=
        ∀ q F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {q} =>
          (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
            (show label col p.val = q from p.property)) (Y p.val)) F) (y q F)
      ∀ (Ufinite : Side → ℕ → SelectedPlaneWords)
        (e : Cut → ℝ≥0∞), (∑' p, e p) < ⊤ →
      (∀ᶠ L in l,
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        let w (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
        let Gfinite (N : ℕ) := selectedTorusGeometryAtRatio D (zAt (w N) g j) j L.val
        ‖z L.val‖ < 1/2 ∧ Tendsto (fun N => zAt (w N) g j) atTop (𝓝 (z L.val)) ∧
        1+a L ≠ 0 ∧ Tendsto (fun N => zAt (w N) g (j+1)) atTop (𝓝 (a L)) ∧
        (∀ᶠ N : ℕ in atTop,
          ρ * Real.sqrt (‖(1 + zAt (w N) g (j+1))⁻¹‖/2) ≤ aIn ∧
          ‖(1 + zAt (w N) g (j+1))⁻¹‖ₑ ≤ 2 ∧
          ∀ p, nativeJetMass (T L).val κ' aIn R R ((cut p).directions (inputDirs p))
            (raw (Gfinite N) (Ufinite L N) col p) ≤ e p) ∧
        ∀ p, (∀ᶠ N in atTop, ∀ k, IsFiniteMeasure (word (Ufinite L N) p k).variation) ∧
          ∀ k, Tendsto (fun N => VectorMeasure.etvDist (word (Ufinite L N) p k) (word (U L) p k))
            atTop (𝓝 0)) →
      ∃ (ufinite : Side → ℕ → ∀ q : SectorWord 1, VM q.1 1)
        (u : Side → ∀ q : SectorWord 1, VM q.1 1) (v : ∀ q : SectorWord 1, VM q.1 1)
        (E : SectorWord 1 → ℝ≥0∞),
        (∑' q, E q) < ⊤ ∧ (∀ᶠ L in l, signed (A L) (u L)) ∧ signed B v ∧
        (∀ᶠ L in l,
          letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
          letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
          ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨D,L.val,L.property,N⟩
            signed (row (selectedTorusGeometryAtRatio D (zAt w g j) j L.val) (H L)
              (1+zAt w g (j+1)) (Ufinite L N) col) (ufinite L N)) ∧
        (∀ᶠ L in l, ∀ q, 0 < q.1 →
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (u L q) ≤ E q) ∧
        (∀ q, nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ' ρ (R/2) (R/2)
          (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => v q) ≤ E q) ∧
        (∀ᶠ L in l,
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          (∀ᶠ N : ℕ in atTop, ∀ q, 0 < q.1 →
            nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1)
              (ufinite L N q) ≤ E q) ∧
          ∀ q, 0 < q.1 → Tendsto (fun N =>
            ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ' ((R/2) • x)
              ∂(ufinite L N q - u L q).variation) atTop (𝓝 0)) ∧
        ∀ q, Tendsto (fun L =>
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ ((R/2) • x)
            ∂(u L q - v q).variation) l (𝓝 0) := by
  obtain ⟨κ₀,hκ₀,hPeriod⟩ := exists_periodWords_of_cutoffPrices P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ κ' ρ aIn hκ hReserve hκcap hρ haIn U V col z z₀ a a₀ D Side l R hR T alloc word mass G H G₀
    hg hz₀ hz ha₀ ha hU hV hV' hBounds hDiff A B signed Ufinite e he hFinite
  obtain ⟨u,v,E,hE,hu,hv,hTor,hPlane,hLim⟩ :=
    hPeriod i g j κ κ' ρ aIn hκ hReserve hκcap hρ haIn U V col z z₀ a a₀
      hg hz₀ hz ha₀ ha hU hV hV' hBounds hDiff Ufinite e he hFinite
  obtain ⟨price,hPrice,hCap⟩ := exists_rowPrice_of_rawPrice κ' ρ R aIn (hκ.trans hReserve) hρ hR haIn e he
  let F (q : SectorWord 1) := ∑' p : label col ⁻¹' {q}, price p.val
  have hF : (∑' q, F q) < ⊤ := (ENNReal.tsum_fiberwise price (label col)).trans_lt hPrice
  classical
  let w (L : Side) (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
  let Gfinite (L : Side) (N : ℕ) :=
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    selectedTorusGeometryAtRatio D (zAt (w L N) g j) j L.val
  let Afinite (L : Side) (N : ℕ) := row (Gfinite L N) (H L)
    (1+zAt (w L N) g (j+1)) (Ufinite L N) col
  let priced (L : Side) (N : ℕ) :=
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    ∀ p, nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ (label col p).2.1)
      (Afinite L N p) ≤ price p
  have hGroup (L : Side) (N : ℕ) (h : priced L N) : ∃ y, signed (Afinite L N) y := by
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    obtain ⟨y,hy,_⟩ := finiteWindowPreparedFibreMass_of_gradedRows (T L).val κ' ρ (R/2) (R/2)
      (hκ.trans hReserve).le hρ (half_pos hR) (label col) (fun p => (MarkedSuccessor.word p).1.property.2)
      (fun p => selectedPlaneDirections ∘ (label col p).2.1) (Afinite L N) (fun _ => rfl)
      ((ENNReal.tsum_le_tsum h).trans_lt hPrice)
    exact ⟨y,hy⟩
  let ufinite (L : Side) (N : ℕ) : ∀ q : SectorWord 1, VM q.1 1 :=
    if h : priced L N then (hGroup L N h).choose else 0
  have hRow : ∀ᶠ L in l, ∀ᶠ N : ℕ in atTop, priced L N := by
    filter_upwards [hFinite] with L hL
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    exact hL.2.2.2.2.1.mono fun N hN =>
      hCap (T L).val (Gfinite L N) (1+zAt (w L N) g (j+1)) (Ufinite L N) col hN.1 hN.2.1 hN.2.2
  have hSigned : ∀ᶠ L in l, ∀ᶠ N : ℕ in atTop, signed (Afinite L N) (ufinite L N) :=
    hRow.mono fun L hL => hL.mono fun N hN => by
      simpa only [ufinite,dite_eq_left hN] using (hGroup L N hN).choose_spec
  refine ⟨ufinite,u,v,fun q => E q + F q,?_,hu,hv,hSigned,?_,?_,?_,hLim⟩
  · simpa only [ENNReal.tsum_add] using ENNReal.add_lt_top.mpr ⟨hE,hF⟩
  · exact hTor.mono fun L h q hq => (h q hq).trans le_self_add
  · exact fun q => (hPlane q).trans le_self_add
  filter_upwards [hFinite,hRow,hSigned,hu] with L hFiniteL hPriceRows hSignedL huL
  letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
  letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
  letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
  obtain ⟨hSmall,hRatio,hDiv₀,hOutgoing,hPriceL,hWords⟩ := hFiniteL
  have hRaw (p : Cut) := raw_cutoff_tendsto_of_words D L.property g j (z L.val) hSmall
    (Ufinite L) (U L) col p hRatio (hWords p).1 (hWords p).2
  obtain ⟨hMass,hCutoff⟩ := cutoff_tendsto_of_signedPeriodWords (T L).val κ' R ρ aIn
    (T L).property (hκ.trans hReserve) hR hρ haIn (Gfinite L) (G L) (Ufinite L) (U L)
    col (fun N => zAt (w L N) g (j+1)) (a L) hOutgoing hDiv₀ e he hRaw price hPrice (ufinite L)
    (u L) (hPriceL.mono fun _ h => h.2) hPriceRows hSignedL huL
  exact ⟨hMass.mono fun _ h q hq => (h q hq).trans le_add_self,hCutoff⟩

/-- The signed finite-cutoff table selected by setwise grouping gives the
actual prepared first derivative on conserving coordinates. The raw cut
price suffices to justify that identification, with the restored atoms
included in the same setwise sum. -/
theorem physicalWords_hasSum_of_signedCuts_and_vacuumPrefix
    (w : Window) (g : ℝ) (j : ℕ)
    (κ ρ aIn : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (haIn : 0 < aIn)
    (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (e : Cut → ℝ≥0∞) (he : (∑' p, e p) < ⊤)
    (v : ∀ q : SectorWord 1, VM q.1 1) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let H := nativePositionTrimGeometryT T R hR
    let ζ := 1 + zAt w g (j+1)
    let ν := row G H ζ U col
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let C := P.shellCovariance c w.L j z
    ‖ζ⁻¹‖ ≤ 2 →
    ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ aIn →
    (∀ p, nativeJetMass T κ aIn R R ((cut p).directions (inputDirs p)) (raw G U col p) ≤ e p) →
    (∀ f n β χ, Even f → 0 < f → n ≤ 1 → IsFiniteMeasure (U f n β χ).variation) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute
      (gmt20NativeShellInput P c w.L z (logNormalized (packet9PilotAmplitudeHistory w g
        (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) →
    (∀ y F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {y} =>
      (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
        (show label col p.val = y from p.property)) (ν p.val)) F) (v y F)) →
    ∀ (q : Fin 1 → ℤ × ℤ) (u : Finset (Fin (4*irDim c w.L))), u.Nonempty →
    ∀ (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (a : Fin 2 → PilotEntry w → ℂ)
        (s : Fin 2),
        (∀ d ≤ j, scalarPart (packet9PilotAmplitudeHistory w g J 0 d) ≠ 0) →
        let V (t : Fin 2 → ℂ) := packet9PilotAmplitudeHistory w g J (fun i e => t i * a i e)
        let X (t : Fin 2 → ℂ) := gmt20NativeShellInput P c w.L z (logNormalized (V t j))
        let D := ∑ v, fderiv ℂ (fun t => b.coord v (X t)) 0 (Pi.single s 1) • b v
        (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
          ∏ l, finiteWindowTransferCharacter T x (q l)) →
        (∀ A, b.coord u (Q' A) = b.coord u A) →
        (∀ r (i h : Fin (r+1)) v, HasSum (fun p => b.coord v
          (Q (finiteWindowAllocatedTransferWord w U col q (fun _ => i) h p)))
          (b.coord v (Q (Function.update (fun _ : Fin (r+1) => X 0) i D h)))) →
        HasSum (fun y : SelectedScalarInputWord => b.coord u (Q'
          (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) q
            (v ⟨y.1.val,y.2,col⟩))))
          (fderiv ℂ (fun t => b.coord u (Q' (gmt20NativeShellInput P c w.L (zAt w g (j+1))
            (logNormalized (V t (j+1)))))) 0 (Pi.single s 1)) := by
  intro c T R hR hT G H ζ ν Q Q' b P z C hInv hDiv hPrice hV hLog hSigned
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  obtain ⟨E,hE,hCap⟩ := exists_rowPrice_of_rawPrice κ ρ R aIn hκ hρ hR haIn e he
  have hInv' : ‖ζ⁻¹‖ₑ ≤ 2 := by simpa only [ofReal_norm, ENNReal.ofReal_ofNat]
    using ENNReal.ofReal_le_ofReal hInv
  have hMass : nativeJetFamilyMass (fun p : Cut => (cut p).degree) T κ aIn R R
      (fun p => (cut p).directions (inputDirs p)) (raw G U col) < ⊤ :=
    (ENNReal.tsum_le_tsum hPrice).trans_lt he
  obtain ⟨v',hSigned',_,hRead⟩ := exists_physicalWords_of_incoming_and_vacuumPrefix w g j
    κ ρ aIn hκ hρ haIn U col E hE hInv (hCap T G ζ U col hDiv hInv' hPrice) hMass hV hLog
  have hv : v' = v := by
    funext y
    apply VectorMeasure.ext
    intro F hF
    exact (hSigned' y F hF).unique (hSigned y F hF)
  exact hv ▸ hRead

/-- Relevant one-mark words contain only restored contacts. This holds
for each of the finite-cutoff, cutoff-free and plane tables because
their retained Taylor branches have the same irrelevant labels. -/
theorem signedWords_eq_atom_of_relevant
    (G : NativePositionShellGeometry) (H : NativePositionTrimGeometry)
    (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (v : ∀ q : SectorWord 1, VM q.1 1)
    (hv : ∀ q F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {q} =>
      (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
        (show label col p.val = q from p.property)) (row G H ζ U col p.val)) F) (v q F))
    (q : SectorWord 1) (hq : ¬3 ≤ q.1/2 + (ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) + 1)) :
    v q = VectorMeasure.dirac 0 (v q univ) := by
  apply finiteWindowPreparedFibre_eq_atom_of_atomicRows _ _ ?_ (hv q)
  rintro ⟨p,hp⟩
  change label col p = q at hp
  subst q
  rcases p with ⟨p,b⟩ | lab
  · exfalso
    apply hq
    rw [directionOrder]
    exact (trim p).irrelevant b
  · exact ⟨_,rfl⟩

/-- All signed one-mark words are supported on positive even receiving
degrees, and the colour tuple is fixed by the ordered mark label. -/
theorem signedWords_zero_of_unsupported
    (G : NativePositionShellGeometry) (H : NativePositionTrimGeometry)
    (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3)
    (v : ∀ q : SectorWord 1, VM q.1 1)
    (hv : ∀ q F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {q} =>
      (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
        (show label col p.val = q from p.property)) (row G H ζ U col p.val)) F) (v q F))
    (q : SectorWord 1) (hq : ¬(Even q.1 ∧ 0 < q.1 ∧ q.2.2 = col)) : v q = 0 := by
  haveI : IsEmpty (label col ⁻¹' ({q} : Set (SectorWord 1))) := by
    refine ⟨fun p => hq ?_⟩
    obtain ⟨p,hp⟩ := p
    change label col p = q at hp
    subst q
    exact ⟨(word p).1.property.1,(word p).1.property.2,rfl⟩
  ext F hF
  simpa only [tsum_empty, VectorMeasure.zero_apply] using (hv q F hF).tsum_eq.symm

/-- At the small-disc divisor bound, a raw cut price at three quarters of
the input degree weight pays for the successor at the full degree weight. -/
theorem fullDegreePrice_of_smallDisc {ρ : ℝ} (hρ : 0 ≤ ρ) {ζ : ℂ}
    (hζ : ‖ζ⁻¹‖ ≤ 9/8) :
    ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ 3*ρ/4 := by
  have hSquare : (‖ζ⁻¹‖/2) ≤ (3/4 : ℝ)^2 := by linarith
  have hRoot := Real.sqrt_le_sqrt hSquare
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3/4)] at hRoot
  calc
    ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ ρ * (3/4) := mul_le_mul_of_nonneg_left hRoot hρ
    _ = 3*ρ/4 := by ring

/-- For one already summable common word price, the positive-source
terms can be paid with an engineering source weight chosen at this
depth. The ordinary activity at zero source weight sets the threshold. -/
theorem exists_sourceWeight_of_small_ordinaryPrice
    (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (M : PlaneInputIndex → ℝ≥0∞) (cap : ℝ≥0∞)
    (hFull : (∑' p, envelopeActivity a 1 j M p) < ⊤)
    (hOrd : (∑' p, envelopeActivity a 0 j M p) < cap) :
    ∃ δ > (0 : ℝ), (∑' p, envelopeActivity a δ j M p) < cap := by
  let B := ∑' p, envelopeActivity a 0 j M p
  let E := ∑' p, envelopeActivity a 1 j M p
  have hPoint (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (p : PlaneInputIndex) :
      envelopeActivity a δ j M p ≤ envelopeActivity a 0 j M p +
        ENNReal.ofReal δ * envelopeActivity a 1 j M p := by
    obtain ⟨f,m,β,c⟩ := p
    by_cases h : Even f ∧ 0 < f ∧ m ≤ 2
    · simp only [envelopeActivity, ite_eq_left h]
      rcases m with _ | m
      · simp only [pow_zero, mul_one]
        exact le_self_add
      have hPow : δ ^ (m+1) ≤ δ := by
        have hm : m ≤ 1 := by have := h.2.2; omega
        interval_cases m
        · simp
        · norm_num only [Nat.reduceAdd, pow_two]
          nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδ₁)]
      simp only [zero_pow (Nat.succ_ne_zero m), mul_zero, zero_div, ENNReal.ofReal_zero, zero_mul, zero_add, one_pow, mul_one]
      let R := ((2 : ℝ)^j)⁻¹
      let K := ∑ i, (selectedPlaneDirections (β i)).length
      let C := (a * Real.sqrt R)^f * R^(K+(m+1)) / R^2
      change ENNReal.ofReal (C * δ^(m+1) / ((m+1).factorial : ℝ)) * M ⟨f,m+1,β,c⟩ ≤
        ENNReal.ofReal δ * (ENNReal.ofReal (C / ((m+1).factorial : ℝ)) * M ⟨f,m+1,β,c⟩)
      rw [← mul_assoc, ← ENNReal.ofReal_mul hδ]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      rw [← mul_div_assoc, mul_comm δ C]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by dsimp [C,R]; positivity))
        (by positivity)
    · simp [envelopeActivity, h]
  have hlim : Tendsto (fun δ : ℝ => B + ENNReal.ofReal δ * E) (𝓝[>] 0) (𝓝 B) := by
    have h₀ : Tendsto (fun δ : ℝ => ENNReal.ofReal δ) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
    have h := ENNReal.Tendsto.mul_const (b := E) h₀ (Or.inr hFull.ne)
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := B)).add h
  have hPos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hUnit : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨δ,hδ,hδ₁,hδSmall⟩ := (hPos.and (hUnit.and (hlim.eventually (gt_mem_nhds hOrd)))).exists
  refine ⟨δ,hδ,lt_of_le_of_lt ?_ hδSmall⟩
  calc
    _ ≤ ∑' p, (envelopeActivity a 0 j M p + ENNReal.ofReal δ * envelopeActivity a 1 j M p) :=
      ENNReal.tsum_le_tsum (hPoint δ hδ.le hδ₁.le)
    _ = B + ENNReal.ofReal δ * E := by simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, B, E]

/-- A single raw price from the incoming envelope pays for the signed
one-mark successor at the full propagated field-degree weight. The
source weight is chosen from the fixed-depth ordinary margin and the
finite three-sector price. -/
theorem exists_rawPrice_of_fullDegreeEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
        (κ ρ : ℝ) (hκ : 0 < κ) (hκ₀ : κ ≤ κ₀) (hρ : 0 < ρ) (hReserve : 16*Real.sqrt Γ ≤ ρ)
        (M : PlaneInputIndex → ℝ≥0∞) (hM : ∀ q, M q < ⊤) (col : Fin 1 → Fin 3)
        (cap : ℝ≥0∞) (hCap : cap < ⊤)
        (hSmall : ENNReal.ofReal (2*(B/Γ))*(2*cap) ≤ (2 : ℝ≥0∞)⁻¹)
        (hOrd : (∑' q, envelopeActivity ρ 0 j M q) < cap)
        (hFinite : (∑' q, envelopeActivity ρ 1 j M q) < ⊤),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ∃ e : Cut → ℝ≥0∞, (∑' p, e p) < ⊤ ∧
        ∀ (L : ℝ) (hL : 0 < L) (z ζ : ℂ) (U : SelectedPlaneWords),
          let T := packet7InitialRadius D/2*L
          letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
          ‖z‖ ≤ 1/2 → 1 ≤ R*L → ‖ζ⁻¹‖ ≤ 9/8 →
          (∀ q : PlaneInputIndex, Even q.1 → 0 < q.1 → q.2.1 ≤ 1 →
            torusReceivingWordMass T κ j U q ≤ M q) →
          ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ 3*ρ/4 ∧ ‖ζ⁻¹‖ₑ ≤ 2 ∧
          ∀ p, nativeJetMass T κ (3*ρ/4) R R ((cut p).directions (inputDirs p))
            (raw (selectedTorusGeometryAtRatio D z j L) U col p) ≤ e p := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := exists_rawPrice_of_wordEnvelope P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i j κ ρ hκ hκCap hρ hReserve M hM col cap hCap hSmall hOrd hFinite D R
  obtain ⟨δ,hδ,hActivity⟩ := exists_sourceWeight_of_small_ordinaryPrice ρ hρ.le j M cap hFinite hOrd
  have hΓ₀ := zero_le_one.trans hΓ
  have hSqrt : Real.sqrt Γ ≤ ρ/4 := by linarith [Real.sqrt_nonneg Γ]
  have hGram : Γ ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt hΓ₀]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg Γ) hSqrt 2
  obtain ⟨e,he,hRaw⟩ := H i j κ (3*ρ/4) ρ δ M col hκ.le hκCap (by positivity) hρ hδ
    (by linarith) hGram (by linarith) hM (hActivity.trans hCap)
    ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hActivity.le)).trans hSmall)
  refine ⟨e,he,?_⟩
  intro L hL z ζ U T hz hSize hInv hWords
  have hBound : ‖ζ⁻¹‖ ≤ (2 : ℝ) := hInv.trans (by norm_num)
  have hInv' : ‖ζ⁻¹‖ₑ ≤ 2 := by
    simpa only [ofReal_norm, ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hBound
  exact ⟨fullDegreePrice_of_smallDisc hρ.le hInv,hInv',hRaw L hL z U hz hSize hWords⟩

/-- The actual cutoff ratios and the selected physical-period ratios
provide the one-mark retained-cut guards at both adjacent depths. -/
theorem cutoff_guards_of_ratioPassages
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (Z : ℕ → ℝ → ℂ)
    (hNative : ∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201)
    (hPeriod : ∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k)))
    (hCut : ∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let w (N : ℕ) : Window := ⟨D,L,hL,N⟩
      ‖Z j L‖ < 1/2 ∧ Tendsto (fun N => zAt (w N) g j) atTop (𝓝 (Z j L)) ∧
      1+Z (j+1) L ≠ 0 ∧ Tendsto (fun N => zAt (w N) g (j+1)) atTop (𝓝 (Z (j+1) L)) ∧
      ∀ᶠ N : ℕ in atTop, ‖zAt (w N) g j‖ ≤ 1/2 ∧ ‖(1+zAt (w N) g (j+1))⁻¹‖ ≤ 9/8 := by
  have hDisc (k : ℕ) : ∀ᶠ L : ℝ in atTop, ‖Z k L‖ < 1/17 :=
    (hPeriod k).norm.eventually (Iio_mem_nhds ((hNative k).trans_lt (by norm_num)))
  filter_upwards [hDisc j,hDisc (j+1),hCut j,hCut (j+1)] with L hz ha hzLim haLim
  intro hL w
  have hNZ : 1+Z (j+1) L ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    simpa only [add_sub_cancel_left] using ha.trans (by norm_num : (1 : ℝ)/17 < 1)
  refine ⟨hz.trans (by norm_num),hzLim hL,hNZ,haLim hL,?_⟩
  filter_upwards [(hzLim hL).norm.eventually (Iio_mem_nhds hz),
    (haLim hL).norm.eventually (Iio_mem_nhds ha)] with N hN hN'
  have hIncoming : ‖zAt (w N) g j‖ ≤ 1/2 := hN.le.trans (by norm_num)
  exact ⟨hIncoming, (norm_inv_one_add_le_of_small hN'.le).trans (by norm_num)⟩

/-- The one-mark successor on the specified ratio passages, with its
common price obtained from the incoming word envelope. The finite-cutoff
table retains the signed grouping needed for the prepared coordinate
read and the cutoff-free table is used in the period limit. -/
theorem exists_iteratedWords_of_wordEnvelope_and_ratioPassages
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (κ κ' ρ : ℝ) (hκ : 0 < κ) (hReserve : κ < κ') (hκ₀ : κ' ≤ κ₀)
        (hρ : 0 < ρ) (hDegree : 16*Real.sqrt Γ ≤ ρ)
        (Ufinite : {L : ℝ // 0 < L} → ℕ → SelectedPlaneWords)
        (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords)
        (col : Fin 1 → Fin 3) (Z : ℕ → ℝ → ℂ)
        (M : PlaneInputIndex → ℝ≥0∞) (hM : ∀ q, M q < ⊤)
        (cap : ℝ≥0∞) (hCap : cap < ⊤)
        (hSmall : ENNReal.ofReal (2*(B/Γ))*(2*cap) ≤ (2 : ℝ≥0∞)⁻¹)
        (hOrd : (∑' q, envelopeActivity ρ 0 j M q) < cap)
        (hFinite : (∑' q, envelopeActivity ρ 1 j M q) < ⊤),
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D/2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let alloc (p : Cut) : Fin 1 → Fin (p.1+1) := fun _ => p.2.1
      let word (Y : SelectedPlaneWords) (p : Cut) (k : Fin (p.1+1)) :=
        Y (p.2.2.1 k).1.val (finiteWindowAllocationDegree (alloc p) k) (p.2.2.1 k).2
          (fun v => col ((finiteWindowAllocationSlots (alloc p)).symm ⟨k,v⟩))
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x) ∂μ.variation
      let z := Z j
      let a (L : Side) := Z (j+1) L.val
      let z₀ := nativeStepRatio D (g : ℂ) j
      let a₀ := nativeStepRatio D (g : ℂ) (j+1)
      let G (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        selectedTorusGeometryAtRatio D (z L.val) j L.val
      let H (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        nativePositionTrimGeometryT (T L).val R hR
      let G₀ := nativePositionShellGeometryPAtRatio D j z₀
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201) →
      (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N : ℕ => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) →
      (∀ L p k, IsFiniteMeasure (word (U L) p k).variation) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p, ∃ cap : ℝ≥0∞, cap < ⊤ ∧ ∀ᶠ L in l, ∀ k,
        mass L (word (U L) p k) ≤ cap ∧ mass L (word V p k) ≤ cap) →
      (∀ p k, Tendsto (fun L => mass L (word (U L) p k - word V p k)) l (𝓝 0)) →
      let A (L : Side) := row (G L) (H L) (1+a L) (U L) col
      let B := row G₀ nativePositionTrimGeometryP (1+a₀) V col
      let signed (Y : ∀ p : Row, VM (degree p) 1) (y : ∀ q : SectorWord 1, VM q.1 1) :=
        ∀ q F, MeasurableSet F → HasSum (fun p : label col ⁻¹' {q} =>
          (cast (congrArg (fun q : SectorWord 1 => VM q.1 1)
            (show label col p.val = q from p.property)) (Y p.val)) F) (y q F)
      (∀ᶠ L in l,
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∀ᶠ N : ℕ in atTop, ∀ q : PlaneInputIndex, Even q.1 → 0 < q.1 → q.2.1 ≤ 1 →
          torusReceivingWordMass (T L).val κ' j (Ufinite L N) q ≤ M q) →
      (∀ᶠ L in l, ∀ p,
        (∀ᶠ N : ℕ in atTop, ∀ k, IsFiniteMeasure (word (Ufinite L N) p k).variation) ∧
        ∀ k, Tendsto (fun N => VectorMeasure.etvDist (word (Ufinite L N) p k) (word (U L) p k))
            atTop (𝓝 0)) →
      ∃ e : Cut → ℝ≥0∞, (∑' p, e p) < ⊤ ∧
        (∀ᶠ L in l,
          letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
          letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
          ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨D,L.val,L.property,N⟩
            ∀ p, nativeJetMass (T L).val κ' (3*ρ/4) R R ((cut p).directions (inputDirs p))
              (raw (selectedTorusGeometryAtRatio D (zAt w g j) j L.val) (Ufinite L N) col p) ≤ e p) ∧
        ∃ (ufinite : Side → ℕ → ∀ q : SectorWord 1, VM q.1 1)
          (u : Side → ∀ q : SectorWord 1, VM q.1 1) (v : ∀ q : SectorWord 1, VM q.1 1)
          (E : SectorWord 1 → ℝ≥0∞),
          (∑' q, E q) < ⊤ ∧ (∀ᶠ L in l, signed (A L) (u L)) ∧ signed B v ∧
          (∀ᶠ L in l,
            letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
            letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
            ∀ᶠ N : ℕ in atTop,
              let w : Window := ⟨D,L.val,L.property,N⟩
              signed (row (selectedTorusGeometryAtRatio D (zAt w g j) j L.val) (H L)
                (1+zAt w g (j+1)) (Ufinite L N) col) (ufinite L N)) ∧
          (∀ᶠ L in l, ∀ q, 0 < q.1 →
            letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
            nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (u L q) ≤ E q) ∧
          (∀ q, nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ' ρ (R/2) (R/2)
            (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => v q) ≤ E q) ∧
          (∀ᶠ L in l,
            letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
            (∀ᶠ N : ℕ in atTop, ∀ q, 0 < q.1 →
              nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1)
                (ufinite L N q) ≤ E q) ∧
            ∀ q, 0 < q.1 → Tendsto (fun N =>
              ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ' ((R/2) • x)
                ∂(ufinite L N q - u L q).variation) atTop (𝓝 0)) ∧
          ∀ q, Tendsto (fun L =>
            letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
            ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ ((R/2) • x)
              ∂(u L q - v q).variation) l (𝓝 0) := by
  obtain ⟨B₀,Γ,κRaw,hB₀,hΓ,hκRaw,HPrice⟩ := exists_rawPrice_of_fullDegreeEnvelope P
  obtain ⟨κPeriod,hκPeriod,HPeriod⟩ := exists_iteratedWords_of_cutoffPrices P
  refine ⟨B₀,Γ,min κRaw κPeriod,hB₀,hΓ,lt_min hκRaw hκPeriod,?_⟩
  intro i g j κ κ' ρ hκ hReserve hκCap hρ hDegree Ufinite U V col Z M hM cap hCap hSmall hOrd hFinite
    D Side l R hR T alloc word mass z a z₀ a₀ G H G₀ hNative hPeriod hCut hU hV hV' hBounds hDiff
    A B signed hIncoming hWords
  have hTop : Tendsto (Subtype.val : Side → ℝ) l atTop := tendsto_comap
  have hSize : ∀ᶠ L in l, 1 ≤ R*L.val := (hTop.const_mul_atTop hR).eventually (eventually_ge_atTop 1)
  have hGuards := hTop.eventually (cutoff_guards_of_ratioPassages D g j Z hNative hPeriod hCut)
  obtain ⟨e,he,hPrice⟩ := HPrice i j κ' ρ (hκ.trans hReserve) (hκCap.trans (min_le_left ..))
    hρ hDegree M hM col cap hCap hSmall hOrd hFinite
  have hRaw : ∀ᶠ L in l,
      letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
      letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
      ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L.val,L.property,N⟩
        ρ * Real.sqrt (‖(1 + zAt w g (j+1))⁻¹‖/2) ≤ 3*ρ/4 ∧
        ‖(1 + zAt w g (j+1))⁻¹‖ₑ ≤ 2 ∧
        ∀ p, nativeJetMass (T L).val κ' (3*ρ/4) R R ((cut p).directions (inputDirs p))
          (raw (selectedTorusGeometryAtRatio D (zAt w g j) j L.val) (Ufinite L N) col p) ≤ e p := by
    filter_upwards [hSize,hGuards,hIncoming] with L hL hG hI
    filter_upwards [(hG L.property).2.2.2.2,hI] with N hN hUₙ
    let w : Window := ⟨D,L.val,L.property,N⟩
    exact hPrice L.val L.property (zAt w g j) (1+zAt w g (j+1)) (Ufinite L N) hN.1 hL hN.2 hUₙ
  refine ⟨e,he,hRaw.mono fun _ h => h.mono fun _ hN => hN.2.2,?_⟩
  have ha₀ : 1+a₀ ≠ 0 := by
    apply ne_zero_of_norm_sub_one_lt_one
    simpa only [add_sub_cancel_left] using (hNative (j+1)).trans_lt (by norm_num : (1:ℝ)/201 < 1)
  refine HPeriod i g j κ κ' ρ (3*ρ/4) hκ hReserve (hκCap.trans (min_le_right ..)) hρ (by positivity)
    U V col z z₀ a a₀ ((hNative j).trans (by norm_num)) ((hNative j).trans_lt (by norm_num))
    (hPeriod j) ha₀ ((hPeriod (j+1)).comp hTop) hU hV hV' hBounds hDiff Ufinite e he ?_
  filter_upwards [hGuards,hRaw,hWords] with L hL hP hW
  exact ⟨(hL L.property).1,(hL L.property).2.1,(hL L.property).2.2.1,(hL L.property).2.2.2.1,hP,hW⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor
