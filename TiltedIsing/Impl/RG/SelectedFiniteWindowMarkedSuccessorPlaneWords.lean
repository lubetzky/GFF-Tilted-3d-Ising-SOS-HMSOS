-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorPeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorCutoff

/-! # The common priced one-mark successor at physical periods and on the plane -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor

open TiltedIsing.Impl.Reference Packet7R1

/-- The physical cutoff-free and plane one-mark successors are grouped
from the same branches and restored contacts. A single retained-cut
price pays for both tables and the weaker-weight period limit. -/
theorem exists_periodWords_of_pricedCuts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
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
      ∀ (e : Cut → ℝ≥0∞), (∑' p, e p) < ⊤ →
      (∀ᶠ L in l,
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ρ * Real.sqrt (‖(1+a L)⁻¹‖/2) ≤ aIn ∧ ‖(1+a L)⁻¹‖ₑ ≤ 2 ∧
        ∀ p, nativeJetMass (T L).val κ' aIn R R ((cut p).directions (inputDirs p))
          (raw (G L) (U L) col p) ≤ e p) →
      ∃ (u : Side → ∀ q : SectorWord 1, VM q.1 1) (v : ∀ q : SectorWord 1, VM q.1 1)
        (E : SectorWord 1 → ℝ≥0∞),
        (∑' q, E q) < ⊤ ∧ (∀ᶠ L in l, signed (A L) (u L)) ∧ signed B v ∧
        (∀ᶠ L in l, ∀ q, 0 < q.1 →
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (u L q) ≤ E q) ∧
        (∀ q, nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ' ρ (R/2) (R/2)
          (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => v q) ≤ E q) ∧
        ∀ q, Tendsto (fun L =>
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ ((R/2) • x)
            ∂(u L q - v q).variation) l (𝓝 0) := by
  obtain ⟨κ₀,hκ₀,hRows⟩ := row_tendsto_of_movingWords P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ κ' ρ aIn hκ hReserve hκcap hρ haIn U V col z z₀ a a₀ D Side l R hR T alloc word mass G H G₀
    hg hz₀ hz ha₀ ha hU hV hV' hBounds hDiff A B signed e he hRaw
  classical
  letI : l.NeBot := comap_val_atTop_neBot
  have hκ' := hκ.trans hReserve
  obtain ⟨price,hPrice,hCap⟩ := exists_rowPrice_of_rawPrice κ' ρ R aIn hκ' hρ hR haIn e he
  let contactPrice (p : Cut) := (2 * ENNReal.ofReal ((aIn^2)⁻¹)) * e p
  have hContactPrice : (∑' p, contactPrice p) < ⊤ := by
    unfold contactPrice
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) he
  have hContact : ∀ᶠ L in l, ∀ lab p,
      ‖finiteWindowMarkedContactAt (G L) (H L) (1+a L) (U L) col lab p‖ₑ ≤ contactPrice p := by
    filter_upwards [hRaw] with L hL lab p
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    exact contact_enorm_le_of_rawPrice (T L).val κ' R aIn hκ' hR haIn (G L) (1+a L)
      hL.2.1 (U L) col p lab (e p) (hL.2.2 p)
  have hRow := hRows i g j κ κ' hκ hReserve hκcap U V col z z₀ a a₀ hg hz₀ hz ha₀ ha
    hU hV hV' hBounds hDiff contactPrice hContactPrice hContact
  let PRow (L : Side) :=
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    ∀ p, nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ (label col p).2.1)
      (A L p) ≤ price p
  have hMoving : ∀ᶠ L in l, PRow L := by
    filter_upwards [hRaw] with L hL
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    exact hCap (T L).val (G L) (1+a L) (U L) col hL.1 hL.2.1 hL.2.2
  have hGroup (L : Side) (h : PRow L) : ∃ y, signed (A L) y := by
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    obtain ⟨y,hy,_⟩ := finiteWindowPreparedFibreMass_of_gradedRows (T L).val κ' ρ (R/2) (R/2)
      hκ'.le hρ (half_pos hR) (label col) (fun p => (MarkedSuccessor.word p).1.property.2)
      (fun p => selectedPlaneDirections ∘ (label col p).2.1) (A L) (fun _ => rfl)
      ((ENNReal.tsum_le_tsum h).trans_lt hPrice)
    exact ⟨y,hy⟩
  let u (L : Side) : ∀ q : SectorWord 1, VM q.1 1 :=
    if h : PRow L then (hGroup L h).choose else 0
  have hu : ∀ᶠ L in l, signed (A L) (u L) := hMoving.mono fun L h => by
    simpa only [u, dite_eq_left h] using (hGroup L h).choose_spec
  have hT : Tendsto (fun L => (T L).val) l atTop :=
    (tendsto_comap : Tendsto (Subtype.val : Side → ℝ) l atTop).const_mul_atTop
      (packet7InitialRadius_half_pos D)
  obtain ⟨v,hv,hPlane,hLim,hSum⟩ := finiteWindowPreparedPlaneWords_of_engineeringPrices
    (label col) (fun p => (MarkedSuccessor.word p).1.property.2) T hT κ κ' ρ (R/2)
    hκ.le hReserve.le hρ (half_pos hR) A B u price hPrice hu hMoving (by
      intro q i
      obtain ⟨p,hp⟩ := i
      change label col p = q at hp
      subst q
      exact hRow p)
  refine ⟨u,v,fun q => ∑' p : label col ⁻¹' {q}, price p.val,hSum.trans_lt hPrice,hu,hv,?_,?_,hLim⟩
  · filter_upwards [hu,hMoving] with L hL hp
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    exact finiteWindowPreparedFibre_mass_le_of_rowEnvelope (T L).val κ' ρ (R/2) (R/2)
      hκ'.le hρ (half_pos hR) (label col) _ (A L) (fun _ => rfl) (u L) price hPrice hp hL
  · intro q
    simpa only [nativeJetPlaneFamilyMass, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      using hPlane q

/-- Transport the finite-cutoff price on the actual one-mark cuts
first to the cutoff-free torus cuts, then to the signed plane successor. -/
theorem exists_periodWords_of_cutoffPrices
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
      ∃ (u : Side → ∀ q : SectorWord 1, VM q.1 1) (v : ∀ q : SectorWord 1, VM q.1 1)
        (E : SectorWord 1 → ℝ≥0∞),
        (∑' q, E q) < ⊤ ∧ (∀ᶠ L in l, signed (A L) (u L)) ∧ signed B v ∧
        (∀ᶠ L in l, ∀ q, 0 < q.1 →
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ q.2.1) (u L q) ≤ E q) ∧
        (∀ q, nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ' ρ (R/2) (R/2)
          (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => v q) ≤ E q) ∧
        ∀ q, Tendsto (fun L =>
          letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
          ∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*(T L).val) κ ((R/2) • x)
            ∂(u L q - v q).variation) l (𝓝 0) := by
  obtain ⟨κ₀,hκ₀,hPeriod⟩ := exists_periodWords_of_pricedCuts P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ κ' ρ aIn hκ hReserve hκcap hρ haIn U V col z z₀ a a₀ D Side l R hR T alloc word mass G H G₀
    hg hz₀ hz ha₀ ha hU hV hV' hBounds hDiff A B signed Ufinite e he hFinite
  refine hPeriod i (g : ℂ) j κ κ' ρ aIn hκ hReserve hκcap hρ haIn U V col z z₀ a a₀
    hg hz₀ hz ha₀ ha hU hV hV' hBounds hDiff e he ?_
  filter_upwards [hFinite] with L hL
  letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
  letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
  let w (N : ℕ) : Window := ⟨D,L.val,L.property,N⟩
  let Gfinite (N : ℕ) := selectedTorusGeometryAtRatio D (zAt (w N) g j) j L.val
  obtain ⟨hSmall,hRatio,hDiv₀,hOutgoing,hPrice,hWords⟩ := hL
  have hInverse := (tendsto_const_nhds.add hOutgoing).inv₀ hDiv₀
  have hInv := le_of_tendsto hInverse.enorm (hPrice.mono fun _ h => h.2.1)
  have hDegree := (Real.continuous_sqrt.continuousAt.tendsto.comp
    (hInverse.norm.div_const 2)).const_mul ρ
  have hDiv := le_of_tendsto hDegree (hPrice.mono fun _ h => h.1)
  have hRaw (p : Cut) := raw_cutoff_tendsto_of_words D L.property g j (z L.val) hSmall
    (Ufinite L) (U L) col p hRatio (hWords p).1 (hWords p).2
  exact ⟨hDiv,hInv,rawPrice_le_of_cutoff (T L).val κ' R aIn Gfinite (G L)
    (Ufinite L) (U L) col e (hPrice.mono fun _ h => h.2.2) hRaw⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract.MarkedSuccessor
