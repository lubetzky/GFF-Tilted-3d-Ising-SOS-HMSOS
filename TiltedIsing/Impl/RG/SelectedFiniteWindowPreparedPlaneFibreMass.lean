-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedEngineeringVariation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreDefect
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit

/-! # Grouping the actual plane successor at its strong spatial weight -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A signed plane row family with finite engineering mass has a grouped
table on the same labels, with its original plane mass bound. The setwise
reads agree with those used for the physical table and its signed defect. -/
theorem finiteWindowPreparedPlaneFibreMass_of_gradedRows
    {I : Type*} [Countable I] {m : ℕ} (κ ρ R : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (p : I → SectorWord m) (hp : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (row : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (hMass : nativeJetPlaneFamilyMass (fun i => (p i).1) κ ρ R R d row < ⊤) :
    ∃ v : ∀ q : SectorWord m, VM q.1 m,
      (∀ q E, MeasurableSet E → HasSum (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord m => VM y.1 m)
          (show p i.val = q from i.property)) (row i.val)) E) (v q E)) ∧
      nativeJetPlaneFamilyMass (fun q : SectorWord m => q.1) κ ρ R R
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤
        nativeJetPlaneFamilyMass (fun i => (p i).1) κ ρ R R d row := by
  let S := Ioi (0 : ℝ)
  let l : Filter S := comap Subtype.val atTop
  letI : l.NeBot := comap_val_atTop_neBot
  let dirs (q : SectorWord m) := selectedPlaneDirections ∘ q.2.1
  let T : S → Ioi (0 : ℝ) := id
  have hT : Tendsto (fun L : S => (T L).val) l atTop := tendsto_comap
  let f (i : I) := (p i).1
  let slots (i : I) : Nonempty (Fin (f i) ⊕ Fin m) := ⟨.inl ⟨0,hp i⟩⟩
  have hOne : 0 < R*1 := by simpa only [mul_one] using hR
  letI : Fact (0 < R*1) := ⟨hOne⟩
  have h := nativeJetFamilyMassAt_le_plane f slots 1 κ ρ R R hκ d row
  have hTorus : nativeJetFamilyMass f 1 κ ρ R R d row < ⊤ := by
    simpa only [nativeJetFamilyMassAt, dite_eq_left hOne] using h.trans_lt hMass
  obtain ⟨v,hv,_⟩ := finiteWindowPreparedFibreMass_of_gradedRows (m := m)
    1 κ ρ R R hκ hρ hR p hp d row hd hTorus
  let e (i : I) := ENNReal.ofReal (ρ^(f i)*(Real.sqrt R)^(f i)*
    R^(ordinaryJetOrder (d i)+m)/R^2) *
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(row i).variation
  have hPrice : ∀ᶠ t : S in l, ∀ i,
      letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
      nativeJetMass (T t).val κ ρ R R (dirs (p i)) (row i) ≤ e i := by
    refine Eventually.of_forall fun t i => ?_
    letI : Fact (0 < R*(T t).val) := ⟨mul_pos hR (T t).property⟩
    letI := slots i
    unfold nativeJetMass e
    rw [hd i]
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_torusSteinerWeight_le_planar (R*(T t).val) κ hκ (R • x))
  obtain ⟨z,hRead,hBound,_,hSum⟩ := finiteWindowPreparedPlaneWords_of_engineeringPrices
    (l := l) p hp T hT κ κ ρ R hκ le_rfl hρ hR (fun _ => row) row (fun _ => v) e hMass
    (Eventually.of_forall fun _ => hv) hPrice (by intro q i; simpa using tendsto_const_nhds (x := (0 : ℝ≥0∞)))
  exact ⟨z,hRead,(ENNReal.tsum_le_tsum hBound).trans_eq hSum⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
