-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardSectorWordMajorant
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreDefect
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedPlaneFibreMass
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import TiltedIsing.Impl.Reference.PositionKineticPriceUniform
import Mathlib.Tactic

/-! # Common fixed-word prices for grouped torus and plane rows -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Filter MeasureTheory Set TiltedIsing.Impl.Reference Packet7R1
open scoped ENNReal Topology

/-- Group each signed fibre on both sides of the volume limit. A plane
mass cap at the larger degree weight gives a summable envelope for both
tables, fixed before the incoming rows and volume scale. -/
theorem wardRestoredGroupedEnvelope_of_rawComparison
    (m : ℕ) (χ : Fin m → Fin 3) (ρ : ℝ) (hρ : 0 < ρ) (cap δ : ℝ≥0∞)
    (hcap : cap < ⊤) (hδ : 0 < δ) (hδFin : δ < ⊤) :
    ∃ E : SelectedScalarInputWord → ℝ≥0∞, (∑' q, E q) ≤ 2*(cap+δ) ∧
      ∀ {I : Type*} [Countable I] (p : I → SectorWord m) (hp : ∀ i, 0 < (p i).1) (he : ∀ i, Even (p i).1)
        (T : ℝ → ℝ) (κ R : ℝ) (hκ : 0 ≤ κ) (hR : 0 < R)
        (d : ∀ i, Fin (p i).1 → List (Fin 2)) (U : ℝ → ∀ i, VM (p i).1 m) (V : ∀ i, VM (p i).1 m),
        let a := (2 * (Fintype.card SelectedPlaneLeg : ℝ)) * ρ
        let dirs (q : SectorWord m) := selectedPlaneDirections ∘ q.2.1
        let mass (L : ℝ) := nativeJetFamilyMassAt (fun i => (p i).1) (T L) κ a R R d
        let fibre (Z : ∀ i, VM (p i).1 m) (v : ∀ q : SectorWord m, VM q.1 m) :=
          ∀ q E, MeasurableSet E → HasSum (fun i : p ⁻¹' {q} =>
            (cast (congrArg (fun y : SectorWord m => VM y.1 m) i.property) (Z i.val)) E) (v q E)
        (∀ i, ordinaryJetOrder (dirs (p i)) = ordinaryJetOrder (d i)) →
        (∀ᶠ L in atTop, 0 < T L) →
        nativeJetPlaneFamilyMass (fun i => (p i).1) κ a R R d V ≤ cap →
        Tendsto (fun L => mass L (U L - V)) atTop (𝓝 0) →
        ∃ (u : ℝ → ∀ q : SectorWord m, VM q.1 m) (v : ∀ q : SectorWord m, VM q.1 m),
          fibre V v ∧ nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ a R R dirs v ≤ cap ∧
          (∀ᶠ L in atTop, fibre (U L) (u L) ∧
            nativeJetFamilyMassAt (fun q : SectorWord m => q.1) (T L) κ a R R dirs (u L) ≤ mass L (U L) ∧
            mass L (U L) ≤ cap+δ) ∧
          Tendsto (fun L => nativeJetFamilyMassAt (fun q : SectorWord m => q.1) (T L) κ ρ R R
            dirs (u L - v)) atTop (𝓝 0) ∧
          ∀ᶠ L in atTop, ∀ q : SelectedScalarInputWord,
            let single (z : ∀ q : SectorWord m, VM q.1 m) :=
              fun (h : 0 < R*T L) =>
                haveI : Fact (0 < R*T L) := ⟨h⟩
                nativeJetMass (T L) κ ρ R R (selectedPlaneDirections ∘ q.2) (z ⟨q.1.val, q.2, χ⟩)
            ∀ h : 0 < R*T L, single (u L) h ≤ E q ∧ single v h ≤ E q := by
  classical
  obtain ⟨E, hE, hEnv⟩ := wardSectorWordMajorant_of_degreeReserve m χ ρ hρ (cap+δ)
  have hcap' : cap+δ < ⊤ := ENNReal.add_lt_top.mpr ⟨hcap, hδFin⟩
  refine ⟨E, hE, ?_⟩
  intro I _ p hp he T κ R hκ hR d U V a dirs mass fibre hd hT hV hLim
  have slots (i : I) : Nonempty (Fin (p i).1 ⊕ Fin m) := ⟨.inl ⟨0, hp i⟩⟩
  have hρa : ρ ≤ a := by
    have : Nonempty SelectedPlaneLeg := ⟨((false, false), JetMultiIndex.zero)⟩
    have hCard : (1 : ℝ) ≤ Fintype.card SelectedPlaneLeg := by exact_mod_cast Fintype.card_pos
    exact le_mul_of_one_le_left hρ.le (by linarith only [hCard])
  have ha := hρ.trans_le hρa
  obtain ⟨v, hv, hvm⟩ := finiteWindowPreparedPlaneFibreMass_of_gradedRows
    κ a R hκ ha hR p hp d V hd (hV.trans_lt hcap)
  have hPrice := nativeJetFamilyMassAt_price_eventually_le_of_comparison
    (fun i => (p i).1) he slots d T κ a a R hκ ha.le le_rfl U V hLim δ hδ
  have hPrice' : ∀ᶠ L in atTop, mass L (U L) ≤ cap+δ := hPrice.mono fun L hL =>
    hL.trans (add_le_add_left hV δ)
  have hRows : ∀ᶠ L in atTop,
      ∃ u : ∀ q : SectorWord m, VM q.1 m, fibre (U L) u ∧
        nativeJetFamilyMassAt (fun q : SectorWord m => q.1) (T L) κ a R R dirs u ≤ mass L (U L) ∧
        mass L (U L) ≤ cap+δ := by
    filter_upwards [hT,hPrice'] with L hL hb
    have hRT : 0 < R*T L := mul_pos hR hL
    let : Fact (0 < R*T L) := ⟨hRT⟩
    have hmass : nativeJetFamilyMass (fun i => (p i).1) (T L) κ a R R d (U L) ≤ cap+δ := by
      simpa only [mass, nativeJetFamilyMassAt, dite_eq_left hRT] using hb
    obtain ⟨u, hu, huMass⟩ := finiteWindowPreparedFibreMass_of_gradedRows
      (T L) κ a R R hκ ha hR p hp d (U L) hd (hmass.trans_lt hcap')
    exact ⟨u, hu, by
      simpa only [mass, nativeJetFamilyMassAt, dite_eq_left hRT] using huMass, hb⟩
  let table (L : ℝ) (u : ∀ q : SectorWord m, VM q.1 m) :=
    fibre (U L) u ∧ nativeJetFamilyMassAt (fun q : SectorWord m => q.1) (T L) κ a R R dirs u ≤ mass L (U L) ∧
      mass L (U L) ≤ cap+δ
  let u (L : ℝ) := if h : ∃ u, table L u then h.choose else 0
  have hu : ∀ᶠ L in atTop, table L (u L) :=
    hRows.mono fun L hL => by
      change ∃ u, table L u at hL
      simpa only [u, dite_eq_left hL] using hL.choose_spec
  refine ⟨u, v, hv, hvm.trans hV, hu, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hu, hT] with L hLu hL
    have hRT : 0 < R*T L := mul_pos hR hL
    let : Fact (0 < R*T L) := ⟨hRT⟩
    refine (nativeJetFamilyMassAt_mono_degreeWeight (fun q : SectorWord m => q.1)
      (T L) κ ρ a R R hρ.le hρa hR.le dirs (u L - v)).trans ?_
    simp only [mass, nativeJetFamilyMassAt, dite_eq_left hRT]
    exact finiteWindowPreparedFibreMass_sub_le_of_gradedRows (T L) κ a R R hκ ha hR
      p hp d (U L) V hd (u L) v hLu.1 hv
  · filter_upwards [hu] with L hLu
    intro q _ hRT
    let : Fact (0 < R*T L) := ⟨hRT⟩
    have hU' : nativeJetFamilyMass (fun q : SectorWord m => q.1) (T L) κ a R R dirs (u L) ≤ cap+δ := by
      simpa only [nativeJetFamilyMassAt, dite_eq_left hRT] using hLu.2.1.trans hLu.2.2
    have hvPlane : nativeJetFamilyMass (fun q : SectorWord m => q.1) (T L) κ a R R dirs v ≤
        nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ a R R dirs v := by
      unfold nativeJetFamilyMass nativeJetPlaneFamilyMass
      apply ENNReal.tsum_le_tsum
      intro q
      by_cases hn : 0 < q.1
      · let : Nonempty (Fin q.1 ⊕ Fin m) := ⟨.inl ⟨0, hn⟩⟩
        unfold nativeJetMass
        exact mul_le_mul' le_rfl (lintegral_mono fun x =>
          referencePlanar_torusSteinerWeight_le_planar (R*T L) κ hκ (R • x))
      · let : IsEmpty (p ⁻¹' {q}) := ⟨fun i => hn (i.property ▸ hp i.val)⟩
        have hz : v q = 0 := by
          apply VectorMeasure.ext
          intro F hF
          rw [zero_apply]
          exact (hv q F hF).unique hasSum_empty
        rw [hz]
        simp [nativeJetMass]
    have hVMass : nativeJetFamilyMass (fun q : SectorWord m => q.1) (T L) κ a R R dirs v ≤ cap+δ :=
      hvPlane.trans (hvm.trans (hV.trans le_self_add))
    exact ⟨hEnv (T L) κ R (u L) hU' q, hEnv (T L) κ R v hVMass q⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
