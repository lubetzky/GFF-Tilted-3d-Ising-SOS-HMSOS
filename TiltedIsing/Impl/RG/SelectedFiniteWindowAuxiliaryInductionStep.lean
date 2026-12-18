-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySuccessorWinding
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryStateRenewal

/-! # Renewal on the actual signed auxiliary and plane successors -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Signed grouping of the normalized torus Taylor branches and
restored local atoms at prescribed incoming and outgoing ratios. -/
@[expose] noncomputable def StagedOrdinaryTorusStepAtRatio
    (D : AdaptedInfraredCutoffData) (B : ℝ) (hB : 0 < B) (j : ℕ) (z z' : ℂ)
    (u u' : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
  let T := packet7InitialRadius D/2*B
  let R := stagedScale j
  let hR := stagedScale_pos j
  let hT := mul_pos (packet7InitialRadius_half_pos D) hB
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let ζ := 1 + z'
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let f (p : I) := (K p).degree
  let dirs (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
  let trim (p : I) := (K p).trim
    (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
  let tor (p : I) := finiteWindowGroupedOrdinaryCutAt
    (selectedTorusGeometryAtRatio D (z) j B) (finiteWindowOrdinaryAsPlaneWords u) p.2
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
  let row : ∀ p : S, VM (degree p) 0
    | .inl p => nativePositionTrimFamily trim G ζ tor p
    | .inr l => VectorMeasure.dirac 0
      ((∑' p, nativePositionContactAmplitude (trim p) G (K p).colors ζ (tor p) l) -
        finiteWindowKineticContacts (z') 0 l)
  let hd : ∀ (p : S) (l : Fin (degree p)), (d p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  let tag (p : S) : SectorWord 0 :=
    ⟨degree p, (fun l => (colors p l, receiverJet (d p l) (hd p l))), Fin.elim0⟩
  ∀ q E, MeasurableSet E → HasSum (fun p : tag ⁻¹' {q} =>
    (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) p.property) (row p.val)) E) (u' q E)

/-- The moving auxiliary table is grouped from the signed Taylor
branches and restored contacts at its evaluation period. The physical
window still fixes the Gaussian ratios and the kinetic subtraction. -/
@[expose] noncomputable def StagedOrdinaryAuxiliaryStep
    (w : Window) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (u u' : ∀ q : SectorWord 0, VM q.1 0) : Prop :=
  StagedOrdinaryTorusStepAtRatio w.D B hB j (zAt w g j) (zAt w g (j+1)) u u'

/-- The signed successors renew the auxiliary state with the same fixed
window ratios. The incoming pretrim limit is used for the moving Taylor
rows, and the plane pretrim mass pays the vanishing winding term. -/
theorem StagedOrdinaryAuxiliaryState.succ_of_groupedPretrim
    (w : Window) (g κ κ' ρ ρplus : ℝ) (hκ : 0 < κ) (hκ' : κ < κ')
    (hρ : 0 < ρ) (hReserve : 2 * (Fintype.card SelectedPlaneLeg : ℝ) * ρ ≤ ρplus)
    (j : ℕ) (bIrr bLoc bPlane : ℝ≥0∞) (hIrr : bIrr < ⊤) (hLoc : bLoc < ⊤) (hPlane : bPlane < ⊤)
    (u u' : ℝ → ∀ q : SectorWord 0, VM q.1 0) (v v' : ∀ q : SectorWord 0, VM q.1 0) :
    let Side := {B : ℝ // 0 < B}
    let l : Filter Side := comap Subtype.val atTop
    let R := stagedScale j
    let T (B : Side) := packet7InitialRadius w.D/2*B.val
    let ζ := 1+zAt w g (j+1)
    let a := ρ * Real.sqrt (‖ζ⁻¹‖/2)
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let f (p : I) := (K p).degree
    let d (p : I) := (K p).directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    let U := finiteWindowOrdinaryAsPlaneWords v
    let tor (B : Side) (p : I) :=
      letI : Fact (0 < T B) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) B.property⟩
      finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D (zAt w g j) j B.val) (finiteWindowOrdinaryAsPlaneWords (u B.val)) p.2
    let plane (p : I) := finiteWindowGroupedOrdinaryCutAt
      (nativePositionShellGeometryPAtRatio w.D j (zAt w g j)) U p.2
    let atom (lab : NativePositionLocalLabel 0) :=
      (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) ζ j U lab p) -
        finiteWindowKineticContacts (zAt w g (j+1)) 0 lab
    let pretrim (B : Side) :=
      letI : Fact (0 < R*T B) := ⟨mul_pos (stagedScale_pos j)
        (mul_pos (packet7InitialRadius_half_pos w.D) B.property)⟩
      nativeJetFamilyMass f (T B) κ a R R d (tor B-plane)
    ζ ≠ 0 →
    Tendsto pretrim l (𝓝 0) →
    nativeJetPlaneFamilyMass f κ' a R R d plane < ⊤ →
    (∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, RowsAt w g κ ρplus (j+1) B hB bIrr bLoc (u' B) ∧
      StagedOrdinaryAuxiliaryStep w g B hB j (u B) (u' B)) →
    StagedOrdinaryGroupedPlaneStep w.D (zAt w g j) ζ j U atom v' →
    (∀ q, q.1 = 0 → v' q = 0) →
    nativeJetPlaneFamilyMass (fun q : SectorWord 0 => q.1) κ ρ
      (stagedScale (j+1)) (stagedScale (j+1)) (fun q => selectedPlaneDirections ∘ q.2.1) v' ≤ bPlane →
    StagedOrdinaryAuxiliaryState w g κ ρ ρplus (j+1) (2*(bIrr+bLoc)+bPlane) u' v' := by
  intro Side l R T ζ a I K f d U tor plane atom pretrim hζ hPretrim hMass hRows hStep hZero hPlaneMass
  refine StagedOrdinaryAuxiliaryState.of_reservedRows_and_massLimit w g κ ρ ρplus (j+1)
    (Nat.succ_pos j) hκ.le hρ hReserve bIrr bLoc bPlane hIrr hLoc hPlane u' v'
    (hRows.mono fun B ⟨hB,h,_⟩ => ⟨hB,h⟩) hZero hPlaneMass ?_
  obtain ⟨C,hC,hWinding⟩ := finiteWindowAuxiliarySuccessor_windingMass_le_of_groupedPretrim κ κ' hκ hκ'
  let M := nativeJetPlaneFamilyMass f κ' a R R d plane
  have hVal : Tendsto (fun B : Side => (B : ℝ)) l atTop := tendsto_comap
  have hSide : Tendsto (fun B => R*T B) l atTop :=
    (hVal.const_mul_atTop (packet7InitialRadius_half_pos w.D)).const_mul_atTop (stagedScale_pos j)
  have hWind : Tendsto (fun B => ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T B))))
      l (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp hSide).const_mul_atTop (sub_pos.mpr hκ'))
    simpa only [Function.comp_def, neg_mul, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  have hUpper : Tendsto (fun B => C*(pretrim B +
      ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T B)))*M)) l (𝓝 0) := by
    simpa only [zero_mul, add_zero, mul_zero] using ENNReal.Tendsto.const_mul
      (hPretrim.add (ENNReal.Tendsto.mul_const hWind (Or.inr hMass.ne))) (Or.inr hC.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hRows.comap (Subtype.val : Side → ℝ), (tendsto_order.mp hPretrim).2 ⊤ ENNReal.zero_lt_top]
    with B hB hPretrimB
  obtain ⟨_,_,hU⟩ := hB
  have h := hWinding w g ρ B.val hρ B.property j (u B.val) v (u' B.val) v'
  have hVP := hStep
  unfold StagedOrdinaryAuxiliaryStep StagedOrdinaryTorusStepAtRatio at hU
  unfold StagedOrdinaryGroupedPlaneStep at hVP
  have hOut := h hU hVP hζ hPretrimB hMass
  simpa only [stagedScale_succ] using hOut

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
