-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedKeepPeriod
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedEngineeringVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTrimBranchPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreEnvelope
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import Mathlib.Tactic

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Given the priced incoming words, the positive-field successor for two or more sources
has actual signed word sums in both geometries. One outgoing word price bounds both tables
and the cutoff-free physical words converge to the plane table. -/
theorem packet9MarkedKeepFibre_period_of_pricedWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ κ' ρ aIn : ℝ), 0 < κ → κ < κ' → κ' ≤ κ₀ → 0 < ρ → 0 < aIn →
      ∀ (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (V : SelectedPlaneWords)
        {m : ℕ}, 2 ≤ m → ∀ (col : Fin m → Fin 3) (z : ℝ → ℂ) (z₀ : ℂ)
        (a : {L : ℝ // 0 < L} → ℂ) (a₀ : ℂ),
      let D := packet7C3SelectedChart P i
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let R := ((2 : ℝ)^j)⁻¹
      let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
      let T (L : Side) : Ioi (0 : ℝ) :=
        ⟨packet7InitialRadius D/2 * L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      let I := Σ r : ℕ, (Fin m → Fin (r+1)) × FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.2.1 p.2.2.2
      let alloc (p : I) : Fin m → Fin (p.1+1) := p.2.1
      let word (Y : SelectedPlaneWords) (p : I) (k : Fin (p.1+1)) :=
        Y (p.2.2.1 k).1.val (finiteWindowAllocationDegree (alloc p) k) (p.2.2.1 k).2
          (fun v => col ((finiteWindowAllocationSlots (alloc p)).symm ⟨k,v⟩))
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • x) ∂μ.variation
      let dirs (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
      let hd (p : I) (l : Fin (K p).degree) : (dirs p l).length ≤ 2 :=
        selectedPlaneDirections_length_le_two
          ((p.2.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
      let label (p : I) : SectorWord m :=
        ⟨(K p).degree, (fun l => ((K p).colors l, receiverJet (dirs p l) (hd p l))),col⟩
      let raw (G : NativePositionShellGeometry) (Y : SelectedPlaneWords) (p : I) :=
        (K p).coefficient G 0 (fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2)
          (finiteWindowAllocationSlots (alloc p)) (word Y p) (fun _ => 1) ((p.1+1 : ℂ)⁻¹)
      let G (L : Side) :=
        letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
        selectedTorusGeometryAtRatio D (z L.val) j L.val
      let G₀ := nativePositionShellGeometryPAtRatio D j z₀
      let A (L : Side) (p : I) := (1+a L)⁻¹^((K p).degree/2) • raw (G L) (U L) p
      let B (p : I) := (1+a₀)⁻¹^((K p).degree/2) • raw G₀ V p
      let signed (Y : ∀ p : I, VM (K p).degree m) (v : ∀ q : SectorWord m, VM q.1 m) :=
        ∀ q F, MeasurableSet F → HasSum (fun p : label ⁻¹' {q} =>
          (cast (congrArg (fun q : SectorWord m => VM q.1 m)
            (show label p.val = q from p.property)) (Y p.val)) F) (v q F)
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z₀‖ < 1/4 → Tendsto z atTop (𝓝 z₀) →
      1+a₀ ≠ 0 → Tendsto a l (𝓝 a₀) →
      (∀ p k, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(word V p k).variation) < ⊤) →
      (∀ p, ∃ cap : ℝ≥0∞, cap < ⊤ ∧ ∀ᶠ L in l, ∀ k,
        mass L (word (U L) p k) ≤ cap ∧ mass L (word V p k) ≤ cap) →
      (∀ p k, Tendsto (fun L => mass L (word (U L) p k - word V p k)) l (𝓝 0)) →
      ∀ (e : I → ℝ≥0∞), (∑' p, e p) < ⊤ →
      (∀ᶠ L in l,
        letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
        ρ * Real.sqrt (‖(1+a L)⁻¹‖/2) ≤ aIn ∧
        ∀ p, nativeJetMass (T L).val κ' aIn R R (dirs p) (raw (G L) (U L) p) ≤ e p) →
      ∃ (u : Side → ∀ q : SectorWord m, VM q.1 m)
        (v : ∀ q : SectorWord m, VM q.1 m) (E : SectorWord m → ℝ≥0∞),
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
  obtain ⟨κ₀,hκ₀,hBranch⟩ := packet9MarkedKeep_tendsto_of_movingWords P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ κ' ρ aIn hκ hReserve hκcap hρ haIn U V m hm col z z₀ a a₀ D Side l R hR T I K alloc word mass
    dirs hd label raw G G₀ A B signed hg hz₀ hz ha₀ ha hV hBounds hDiff e he hRaw
  letI : l.NeBot := comap_val_atTop_neBot
  have hκ' := hκ.trans hReserve
  have hKeep (p : I) : 3 ≤ (K p).degree/2 + (ordinaryJetOrder (dirs p) + m) :=
    packet9MarkedKeep_dimension (dirs p) (K p).degree_even (K p).degree_pos hm
  have hOrder (p : I) : ordinaryJetOrder (selectedPlaneDirections ∘ (label p).2.1) =
      ordinaryJetOrder (dirs p) :=
    Finset.sum_congr rfl fun k _ =>
      (List.perm_iff_count.mpr (receiverJet_counts ((K p).colors k) (dirs p k) (hd p k))).length_eq
  let price (p : I) := (4 * ENNReal.ofReal (nativePositionTorusTrimCost κ')) * e p
  have hPrice : (∑' p, price p) < ⊤ := by
    unfold price
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) he
  have hMoving : ∀ᶠ L in l, ∀ p,
      letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
      nativeJetMass (T L).val κ' ρ (R/2) (R/2) (selectedPlaneDirections ∘ (label p).2.1) (A L p) ≤ price p := by
    filter_upwards [hRaw] with L hL p
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    letI : IsFiniteMeasure (raw (G L) (U L) p).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L).val κ' aIn R R hκ'.le haIn hR
        (K p).degree_pos (dirs p) _ ((hL.2 p).trans_lt ((ENNReal.le_tsum p).trans_lt he))
    simp only [nativeJetMass, hOrder]
    change nativeJetMass (T L).val κ' ρ (R/2) (R/2) (dirs p) (A L p) ≤ price p
    exact finiteWindowTrimBranch_mass_le_of_pretrimPrice (K p).degree_pos (K p).degree_even
      (.keep (hKeep p)) () (T L).val κ' ρ R aIn hR hκ' hρ.le (1+a L) hL.1 (raw (G L) (U L) p) (e p) (hL.2 p)
  have huExists : ∀ᶠ L in l, ∃ u : ∀ q : SectorWord m, VM q.1 m, signed (A L) u := by
    filter_upwards [hMoving] with L hL
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    obtain ⟨u, hu, _⟩ := finiteWindowPreparedFibreMass_of_gradedRows
      (T L).val κ' ρ (R/2) (R/2) hκ'.le hρ (half_pos hR) label
      (fun p => (K p).degree_pos) (fun p => selectedPlaneDirections ∘ (label p).2.1)
      (A L) (fun _ => rfl) ((ENNReal.tsum_le_tsum hL).trans_lt hPrice)
    exact ⟨u, hu⟩
  classical
  let u (L : Side) : ∀ q : SectorWord m, VM q.1 m :=
    if h : ∃ v : ∀ q : SectorWord m, VM q.1 m, signed (A L) v then h.choose else fun _ => 0
  have hu : ∀ᶠ L in l, signed (A L) (u L) := by
    filter_upwards [huExists] with L hL
    simpa only [u, dite_eq_left hL] using hL.choose_spec
  have hT : Tendsto (fun L => (T L).val) l atTop :=
    (tendsto_comap : Tendsto (Subtype.val : Side → ℝ) l atTop).const_mul_atTop
      (packet7InitialRadius_half_pos D)
  obtain ⟨v,hv,hPlane,hLim,hSum⟩ := finiteWindowPreparedPlaneWords_of_engineeringPrices
    label (fun p => (K p).degree_pos) T hT κ κ' ρ (R/2) hκ.le hReserve.le hρ (half_pos hR)
    A B u price hPrice hu hMoving (by
      intro q p
      obtain ⟨p,hp⟩ := p
      change label p = q at hp
      subst q
      obtain ⟨cap,hcap,hBound⟩ := hBounds p
      exact hBranch i g j κ hκ.le (hReserve.le.trans hκcap) U V hm p.2.2 col (alloc p)
        cap hcap.ne z z₀ hz₀ hz hg (hV p) hBound (hDiff p) a a₀ ha₀ ha)
  refine ⟨u,v,fun q => ∑' p : label ⁻¹' {q}, price p.val,hSum.trans_lt hPrice,hu,hv,?_,?_,hLim⟩
  · filter_upwards [hu,hMoving] with L hL hp
    letI : Fact (0 < (R/2)*(T L).val) := ⟨mul_pos (half_pos hR) (T L).property⟩
    exact finiteWindowPreparedFibre_mass_le_of_rowEnvelope (T L).val κ' ρ (R/2) (R/2)
      hκ'.le hρ (half_pos hR) label _ (A L) (fun _ => rfl) (u L) price hPrice hp hL
  · intro q
    simpa only [nativeJetPlaneFamilyMass, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
      using hPlane q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
