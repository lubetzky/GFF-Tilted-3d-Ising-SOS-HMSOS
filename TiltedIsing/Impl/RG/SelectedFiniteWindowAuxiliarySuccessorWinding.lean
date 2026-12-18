-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPretrimLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRestoredAtomWinding
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreDefect
import all TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedContactWinding
import TiltedIsing.Impl.RG.WardPretrimWinding

/-! # Signed auxiliary successor at a free evaluation period -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 WardMerger

/-- The normalized Taylor branches at a free evaluation period spend
the pretrim defect and the spatial reserve on the plane. -/
private theorem auxiliaryTrim_windingMass_le_of_pretrim
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (B ρ : ℝ) (hB : 0 < B)
      (_hρ : 0 < ρ) (U V : SelectedPlaneWords),
    let T := packet7InitialRadius D/2*B
    let R := stagedScale j
    let hR := stagedScale_pos j
    let hT := mul_pos (packet7InitialRadius_half_pos D) hB
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (K p).degree
    let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
    let trim (p : I) := (K p).trim
      (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
    let tor (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j B) U p.2
    let plane (p : I) :=
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) V p.2
    let F := nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ tor
    let G := nativePositionTrimFamily trim nativePositionTrimGeometryP ζ plane
    let M := nativeJetFamilyMass f T κ a R R dirs
    let P := nativeJetPlaneFamilyMass f κ' a R R dirs
    let wind := ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T)))
    ζ ≠ 0 → M tor < ⊤ → P plane < ⊤ →
      nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel trim => f b.1)
        T κ ρ (R/2) (R/2) (fun b => (trim b.1).directions b.2) (F-G) ≤
      C * (M (tor-plane) + wind * P plane) := by
  obtain ⟨C, hC, H⟩ := wardTrimFamily_windingMass_le_of_pretrim κ κ' hκ hκ'
  refine ⟨4*C, ENNReal.mul_lt_top (by norm_num) hC, ?_⟩
  intro D z ζ j B ρ hB hρ U V T R hR hT a I K f dirs trim tor plane F G M P wind
    hζ hM hP
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let torMass (p : I) :=
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor p).variation
  let planeMass (p : I) := ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(plane p).variation
  let Δ (p : I) := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor p-plane p).variation
  let u (p : I) := ENNReal.ofReal ((a*Real.sqrt R)^(f p)*R^(ordinaryJetOrder (dirs p)))
  let v (p : I) := ENNReal.ofReal (a^(f p)*(Real.sqrt R)^(f p)*R^(ordinaryJetOrder (dirs p))/R^2)
  have ha : 0 < a := mul_pos hρ
    (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  have hv (p : I) : v p ≠ 0 := (ENNReal.ofReal_pos.mpr (by
    positivity : 0 < a^(f p)*(Real.sqrt R)^(f p)*R^(ordinaryJetOrder (dirs p))/R^2)).ne'
  have hTor (p : I) : torMass p < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun p => v p*torMass p) p).trans_lt hM).ne (hv p)
  have hPlane (p : I) : planeMass p < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun p => v p*planeMass p) p).trans_lt hP).ne (hv p)
  let slots (p : I) : Nonempty (Fin (f p) ⊕ Fin 0) := ⟨.inl ⟨0,(K p).degree_pos⟩⟩
  let (p : I) : IsFiniteMeasure (tor p).variation := ⟨by
    let := slots p
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le
      (R • x)).trans_lt (hTor p)⟩
  let (p : I) : IsFiniteMeasure (plane p).variation := ⟨by
    let := slots p
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ' (hκ.trans hκ').le
      (R • x)).trans_lt (hPlane p)⟩
  have h := H (m := 0) trim (fun p => (K p).degree_even) slots T R ρ hR hρ.le ζ tor plane hTor hPlane
  simp only [pow_zero, mul_one] at h
  change _ ≤ C * ENNReal.ofReal (4/R^2) *
    ((∑' p, u p*Δ p) + wind*(∑' p, u p*planeMass p)) at h
  have hScale (m : I → ℝ≥0∞) : ENNReal.ofReal (4/R^2) * (∑' p, u p*m p) =
      4 * ∑' p, v p*m p := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro p
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    dsimp only [u, v]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 4),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [mul_pow]
    ring
  have hM' : (∑' p, v p*Δ p) = M (tor-plane) := rfl
  have hP' : (∑' p, v p*planeMass p) = P plane := rfl
  have hScale' : ENNReal.ofReal (4/R^2) *
      ((∑' p, u p*Δ p) + wind*(∑' p, u p*planeMass p)) =
        4 * (M (tor-plane) + wind * P plane) := by
    calc
      _ = ENNReal.ofReal (4/R^2) * (∑' p, u p*Δ p) +
          wind*(ENNReal.ofReal (4/R^2) * (∑' p, u p*planeMass p)) := by rw [mul_add]; ac_rfl
      _ = _ := by rw [hScale, hScale, hM', hP', mul_add]; ac_rfl
  exact h.trans_eq (by rw [mul_assoc, hScale', ← mul_assoc, mul_comm C])

/-- The winding estimate for the signed torus Taylor and contact fibres
depends on the evaluation period and the prescribed ratios. -/
theorem finiteWindowTorusSuccessor_windingMass_le_of_groupedPretrim_atRatio
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (D : AdaptedInfraredCutoffData) (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 < B) (j : ℕ) (z z' : ℂ)
      (u v u' v' : ∀ q : SectorWord 0, VM q.1 0),
      let T := packet7InitialRadius D/2*B
      let R := stagedScale j
      let hR := stagedScale_pos j
      let hT := mul_pos (packet7InitialRadius_half_pos D) hB
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
      let ζ := 1 + z'
      let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let f (p : I) := (K p).degree
      let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
      let trim (p : I) := (K p).trim
        (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
      let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
        (selectedTorusGeometryAtRatio D (z) j B) (finiteWindowOrdinaryAsPlaneWords u) p.2
      let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio D j (z)) (finiteWindowOrdinaryAsPlaneWords v) p.2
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
            finiteWindowKineticContacts (z') 0 l)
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
      (∀ q E, MeasurableSet E → HasSum (read G tor q E) (u' q E)) →
      (∀ q E, MeasurableSet E → HasSum (read nativePositionTrimGeometryP plane q E) (v' q E)) →
      ζ ≠ 0 → M (tor-plane) < ⊤ → P < ⊤ →
      nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ (R/2) (R/2)
        (fun q => selectedPlaneDirections ∘ q.2.1) (u'-v') ≤
        C * (M (tor-plane) + ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T))) * P) := by
  classical
  obtain ⟨C₁,hC₁,hTrim⟩ := auxiliaryTrim_windingMass_le_of_pretrim κ κ' hκ hκ'
  obtain ⟨C₂,hC₂,hAtom⟩ := ordinaryRestoredContactAtoms_windingMass_le_of_pretrim κ κ' hκ hκ'
  refine ⟨C₁+C₂, ENNReal.add_lt_top.mpr ⟨hC₁,hC₂⟩,?_⟩
  intro D ρ B hρ hB j z z' u v u' v' T R hR hT ζ a I K f dirs trim tor plane labels G S degree colors d row hd tag M P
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
    (row G tor) (row nativePositionTrimGeometryP plane) hOrder u' v' hU hV
  have h₁ := hTrim D (z) ζ j B ρ hB hρ (finiteWindowOrdinaryAsPlaneWords u)
    (finiteWindowOrdinaryAsPlaneWords v) hζ hTor hPlane
  have h₂ := hAtom f (fun p => (K p).degree_even) (fun p => (K p).degree_pos)
    (fun p => (K p).colors) dirs trim T R ρ hR hρ ζ hζ tor plane
    (finiteWindowKineticContacts (z') 0) hTor hDef hPlane
  let price := M (tor-plane) + ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T))) * P
  have hSum : nativeJetFamilyMass degree T κ ρ (R/2) (R/2) d
      (row G tor - row nativePositionTrimGeometryP plane) ≤ (C₁+C₂) * price := by
    unfold nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable, add_mul]
    exact add_le_add h₁ h₂
  exact hGroup.trans hSum

/-- At a fixed physical window and a free evaluation period, the signed
grouping of the normalized Taylor branches and restored contacts preserves
the pretrim winding bound. Both tables use the ratios of the physical window. -/
theorem finiteWindowAuxiliarySuccessor_windingMass_le_of_groupedPretrim
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (w : Window) (g ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 < B) (j : ℕ)
      (u v u' v' : ∀ q : SectorWord 0, VM q.1 0),
      let T := packet7InitialRadius w.D/2*B
      let R := stagedScale j
      let hR := stagedScale_pos j
      let hT := mul_pos (packet7InitialRadius_half_pos w.D) hB
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
      let ζ := 1 + zAt w g (j+1)
      let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
      let I := Σ r, FiniteWindowGroupedCutIndex r
      let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
      let f (p : I) := (K p).degree
      let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
      let trim (p : I) := (K p).trim
        (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
      let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
        (selectedTorusGeometryAtRatio w.D (zAt w g j) j B) (finiteWindowOrdinaryAsPlaneWords u) p.2
      let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
        (nativePositionShellGeometryPAtRatio w.D j (zAt w g j)) (finiteWindowOrdinaryAsPlaneWords v) p.2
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
      (∀ q E, MeasurableSet E → HasSum (read G tor q E) (u' q E)) →
      (∀ q E, MeasurableSet E → HasSum (read nativePositionTrimGeometryP plane q E) (v' q E)) →
      ζ ≠ 0 → M (tor-plane) < ⊤ → P < ⊤ →
      nativeJetFamilyMass (fun q : SectorWord 0 => q.1) T κ ρ (R/2) (R/2)
        (fun q => selectedPlaneDirections ∘ q.2.1) (u'-v') ≤
        C * (M (tor-plane) + ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T))) * P) := by
  obtain ⟨C,hC,H⟩ := finiteWindowTorusSuccessor_windingMass_le_of_groupedPretrim_atRatio κ κ' hκ hκ'
  refine ⟨C,hC,?_⟩
  intro w g ρ B hρ hB j u v u' v'
  exact H w.D ρ B hρ hB j (zAt w g j) (zAt w g (j+1)) u v u' v'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
