-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapChecklist
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedTrimWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredAtomWinding
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreDefect
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Signed successor defect of the staged ordinary tables -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The aligned outgoing table charges both the normalized Taylor branches
and the restored local atoms to the same pretrim defect and plane winding
term. The signed fibre reads specify the actual tables being compared. -/
theorem finiteWindow_stagedOrdinaryInputDefect_succ_le_of_groupedPretrim
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (w : Window) (g ρ : ℝ) (hρ : 0 < ρ) (j : ℕ)
      (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0),
      let T := packet7InitialRadius w.D/2*w.L
      let R := stagedScale j
      let hR := stagedScale_pos j
      let hT := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      let ζ := 1 + zAt w g (j+1)
      let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let f (p : I) := (K p).degree
      let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
      let trim (p : I) := (K p).trim
        (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
      let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
        (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L) (finiteWindowOrdinaryAsPlaneWords (u j)) p.2
      let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio w.D j (zAt w g j)) (finiteWindowOrdinaryAsPlaneWords (v j)) p.2
      let labels := nativePositionLocalWordLabels
      let G := nativePositionTrimGeometryT T R hR
      let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
      let degree : S → ℕ := Sum.elim (fun p => f p.1) (labels.degree 0)
      let colors : ∀ p : S, Fin (degree p) → Bool × Bool
        | .inl p => (K p.1).colors
        | .inr p => labels.colors 0 p
      let d : ∀ p : S, Fin (degree p) → List (Fin 2)
        | .inl p => (trim p.1).directions p.2
        | .inr p => labels.directions 0 p
      let row (H : NativePositionTrimGeometry) (Y : ∀ p, VM (f p) 0) : ∀ p : S, VM (degree p) 0
        | .inl p => nativePositionTrimFamily trim H ζ Y p
        | .inr l => VectorMeasure.dirac 0
          ((∑' p, nativePositionContactAmplitude (trim p) H (K p).colors ζ (Y p) l) -
            finiteWindowKineticContacts (zAt w g (j+1)) 0 l)
      let hd : ∀ (p : S) (l : Fin (degree p)), (d p l).length ≤ 2 := fun p l => by
        rcases p with ⟨p,t⟩ | p
        · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
            ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
        · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
      let tag (p : S) : SectorWord 0 :=
        ⟨degree p, (fun l => (colors p l, receiverJet (d p l) (hd p l))), Fin.elim0⟩
      let M := nativeJetFamilyMass (m := 0) f T κ a R R dirs
      let P := nativeJetPlaneFamilyMass (m := 0) f κ' a R R dirs plane
      let read (H : NativePositionTrimGeometry) (Y : ∀ p, VM (f p) 0)
          (q : SectorWord 0) (E : Set (Pos q.1 0)) (p : tag ⁻¹' {q}) :=
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0)
          (show tag p.val = q from p.property)) (row H Y p.val)) E
      (∀ q E, MeasurableSet E → HasSum (read G tor q E) (u (j+1) q E)) →
      (∀ q E, MeasurableSet E → HasSum (read nativePositionTrimGeometryP plane q E) (v (j+1) q E)) →
      ζ ≠ 0 → M (tor-plane) < ⊤ → P < ⊤ →
      stagedOrdinaryInputDefect w κ ρ u v (j+1) ≤
        C * (M (tor-plane) + ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T))) * P) := by
  classical
  obtain ⟨C₁,hC₁,hTrim⟩ := finiteWindowGroupedOrdinaryTrim_windingMass_le_of_pretrim κ κ' hκ hκ'
  obtain ⟨C₂,hC₂,hAtom⟩ := ordinaryRestoredContactAtoms_windingMass_le_of_pretrim κ κ' hκ hκ'
  refine ⟨C₁+C₂, ENNReal.add_lt_top.mpr ⟨hC₁,hC₂⟩,?_⟩
  intro w g ρ hρ j u v T R hR hT ζ a I K f dirs trim tor plane labels G S degree colors d row hd tag M P
    read hU hV hζ hDef hPlane
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hPlaneTorus : M plane ≤ P := by
    unfold M P nativeJetFamilyMass nativeJetPlaneFamilyMass
    refine ENNReal.tsum_le_tsum fun p => ?_
    let : Nonempty (Slots (f p) 0) := ⟨.inl ⟨0,(K p).degree_pos⟩⟩
    exact mul_le_mul' le_rfl (lintegral_mono fun x =>
      (referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • x)).trans
        (referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le (R • x)))
  have hTor : M tor < ⊤ := by
    have h : M tor ≤ M (tor-plane) + M plane := by
      simpa only [M, nativeJetFamilyMass, Pi.sub_apply, Pi.zero_apply, sub_zero] using
        nativeJetFamilyMass_sub_le (m := 0) f T κ a R R dirs tor plane 0
    exact h.trans_lt (ENNReal.add_lt_top.mpr ⟨hDef,hPlaneTorus.trans_lt hPlane⟩)
  have hPos (p : S) : 0 < (tag p).1 :=
    Sum.rec (fun p => (K p.1).degree_pos) (labels.positive 0) p
  have hOrder (p : S) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (tag p).2.1) = ordinaryJetOrder (d p) :=
    Finset.sum_congr rfl fun l _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (colors p l) (d p l) (hd p l))).length_eq
  have hGroup := finiteWindowPreparedFibreMass_sub_le_of_gradedRows (m := 0)
    T κ ρ (R/2) (R/2) hκ.le hρ (half_pos hR) tag hPos d
    (row G tor) (row nativePositionTrimGeometryP plane) hOrder (u (j+1)) (v (j+1)) hU hV
  have h₁ := hTrim w g ρ hρ j (finiteWindowOrdinaryAsPlaneWords (u j))
    (finiteWindowOrdinaryAsPlaneWords (v j)) hζ hTor hPlane
  have h₂ := hAtom f (fun p => (K p).degree_even) (fun p => (K p).degree_pos)
    (fun p => (K p).colors) dirs trim T R ρ hR hρ ζ hζ tor plane
    (finiteWindowKineticContacts (zAt w g (j+1)) 0) hTor hDef hPlane
  let price := M (tor-plane) + ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T))) * P
  have hSum : nativeJetFamilyMass degree T κ ρ (R/2) (R/2) d
      (row G tor - row nativePositionTrimGeometryP plane) ≤ (C₁+C₂) * price := by
    unfold nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable, add_mul]
    exact add_le_add h₁ h₂
  simpa only [stagedOrdinaryInputDefect, stagedScale_succ] using hGroup.trans hSum

/-- To prove the stopped winding recurrence, the successor may use the
linear defect cap at its incoming depth. Summing the already established
steps on the prefix ending at that depth supplies the cap. -/
theorem stagedOrdinaryWindingStep_and_sum_of_guarded
    (Q c : ℝ) (hQ : 0 ≤ Q) (hc : 0 < c) :
    ∃ C > 0, ∀ (w : Window) (g κ ρ B : ℝ) (hB : 0 ≤ B)
      (u v : ℕ → ∀ q : SectorWord 0, VM q.1 0),
      let defect := stagedOrdinaryInputDefect w κ ρ u v
      StagedOrdinarySeedWinding w g κ ρ B c u v →
      (∀ j, j+1 < jointStop w → defect j ≤ ENNReal.ofReal (C*B*|g|) →
        defect (j+1) ≤ ENNReal.ofReal Q * defect j +
          ENNReal.ofReal (B * |g| * Real.exp
            (-c * Real.sqrt (stagedScale j * (packet7InitialRadius w.D/2*w.L))))) →
      StagedOrdinaryWindingStep w g κ ρ B Q c u v ∧
        (∑ j ∈ Finset.range (jointStop w), defect j) ≤ ENNReal.ofReal (C*B*|g|) := by
  obtain ⟨C,hC,hSum⟩ := finiteWindow_sum_defect_le_of_windingRecurrence Q c hQ hc
  refine ⟨C,hC,?_⟩
  intro w g κ ρ B hB u v defect hSeed hGuard
  have hStep : StagedOrdinaryWindingStep w g κ ρ B Q c u v := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hPrefix := hSum w (j+1) hj.le B hB g defect hSeed
        (fun k hk => ih k (Nat.lt_of_succ_lt_succ hk) (hk.trans hj))
      have hOne : defect j ≤ ENNReal.ofReal (C*B*|g|) :=
        (Finset.single_le_sum (f := defect) (fun _ _ => bot_le)
          (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans hPrefix
      exact hGuard j hj hOne
  exact ⟨hStep,hSum w (jointStop w) le_rfl B hB g defect hSeed hStep⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
