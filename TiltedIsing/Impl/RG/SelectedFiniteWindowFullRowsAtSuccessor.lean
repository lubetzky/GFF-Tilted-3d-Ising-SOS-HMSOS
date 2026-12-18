-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAtSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapFromRows
import TiltedIsing.Impl.RG.SelectedFiniteWindowFullSuccessorFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumGuard
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # One physical ordinary step in the staged presentation -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The same prepared rows carry both their existing receiving budget
and the full restored-word read for the staged cap at the next shell.
The local budget costs the signed residual after the outgoing kinetic
subtraction, and the two budgets together pay the staged presentation. -/
theorem rowsAt_full_succ_with_fibres_of_cutMass_and_contacts
    (w : Window) (hL : 1 ≤ w.L) (g : ℝ) (j : ℕ)
    (κ H ρ a₀ : ℝ) (hH : 0 ≤ H) (hHρ : H ≤ ρ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (U : SelectedPlaneWords)
    (hU : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (bIrr bLoc : ℝ≥0∞) (hIrr : bIrr < ⊤) (hLoc : bLoc < ⊤) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1+z'
    let X := gmt20NativeShellInput P c w.L z (ordinary w g j w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let C := P.shellCovariance c w.L j z
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j w.L) U k.2
    let trim (k : I) := (K k).trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) G (K k).colors ζ (ν k) l
    let A (l : NativePositionLocalLabel 0) := (∑' k, contact l k) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f : S → ℕ := Sum.elim (fun k => (K k.1).degree) (labels.degree 0)
    let colors : ∀ k : S, Fin (f k) → Bool × Bool
      | .inl k => (K k.1).colors
      | .inr l => labels.colors 0 l
    let dirs : ∀ k : S, Fin (f k) → List (Fin 2)
      | .inl k => (trim k.1).directions k.2
      | .inr l => labels.directions 0 l
    let hd (k : S) (l : Fin (f k)) : (dirs k l).length ≤ 2 := by
      rcases k with ⟨k,t⟩ | k
      · exact receiverCap (trim k) (fun i => selectedPlaneDirections_length_le_two
          ((k.2.1 ((K k).pick (.inr (.inr i))).1).2 ((K k).pick (.inr (.inr i))).2)) t l
      · exact nativePositionLocalWordLabels_directions_length_le_two 0 k l
    let word (k : S) : SelectedScalarInputWord :=
      ⟨⟨f k, Sum.rec (fun k => (K k.1).degree_even) (labels.even 0) k,
        Sum.rec (fun k => (K k.1).degree_pos) (labels.positive 0) k⟩,
        fun l => (colors k l, receiverJet (dirs k l) (hd k l))⟩
    let p (k : S) : SectorWord 0 := ⟨(word k).1.val,(word k).2,Fin.elim0⟩
    let row : ∀ k, VM (f k) 0
      | .inl k => nativePositionTrimFamily trim G ζ ν k
      | .inr l => VectorMeasure.dirac 0 (A l)
    let wordRead (v : ∀ p : SelectedScalarInputWord, VM p.1.val 0)
        (u : Finset (Fin (4*irDim c w.L))) (p : SelectedScalarInputWord) :=
      b.coord u (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (v p))
    (∀ u, HasSum (wordRead (fun p => U p.1.val 0 p.2 Fin.elim0) u) (b.coord u X)) →
    scalarPart (ordinary w g j w.L) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    nativeJetFamilyMass (fun k => (K k).degree) T κ a₀ R R d ν < ⊤ →
    nativeJetFamilyMass (fun k : NativePositionTrimFamilyLabel trim => f (.inl k))
      T κ ρ (R/2) (R/2) (fun k => dirs (.inl k)) (fun k => row (.inl k)) ≤ bIrr →
    nativeJetFamilyMass (fun l : NativePositionLocalLabel 0 => f (.inr l))
      T κ ρ (R/2) (R/2) (fun l => dirs (.inr l)) (fun l => row (.inr l)) ≤ bLoc →
    let X' := gmt20NativeShellInput P c w.L z' (ordinary w g (j+1) w.L)
    ∃ v, RowsAt w g κ ρ (j+1) w.L w.pos bIrr bLoc v ∧
      (∀ y : SelectedScalarInputWord, IsFiniteMeasure (v ⟨y.1.val,y.2,Fin.elim0⟩).variation) ∧
      (∀ y F, MeasurableSet F → HasSum (fun k : p ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0)
          (show p k.val = y from k.property)) (row k.val)) F) (v y F)) ∧
      (∀ u, HasSum (wordRead (fun p => v ⟨p.1.val,p.2,Fin.elim0⟩) u) (b.coord u X')) ∧
      stagedOrdinaryNuExt w H κ (j+1) (fun u => b.coord u X') ≤ bIrr+bLoc ∧
      scalarPart (ordinary w g (j+1) w.L) = 0 := by
  classical
  intro c T R hR hT P z z' ζ X Q b C I K d ν trim G contact A labels S f colors dirs hd word p row
    wordRead hRead hScalar hLog hRaw hIrrMass hLocMass X'
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hMasked (u) : HasSum (fun y : SelectedScalarInputWord => b.coord u (Q
      (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (U y.1.val 0 y.2 Fin.elim0)))) (b.coord u (Q X)) := by
    obtain ⟨m, _, hMask⟩ := coord_receivingProjection c w.L j u
    change ∀ V, b.coord u (Q V) = m * b.coord u V at hMask
    simp only [hMask]
    exact (hRead u).mul_left m
  obtain ⟨v, hv, hSetwise⟩ := rowsAt_succ_of_cutMass_and_contacts w hL g w.L w.pos
    j κ ρ a₀ hκ hρ ha₀ U hU bIrr bLoc hIrr hLoc hMasked hScalar hLog hRaw hIrrMass hLocMass
  have hOut : scalarPart (ordinary w g (j+1) w.L) = 0 :=
    (finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog w g w.L j hScalar hLog).2
  have hOrder (k : S) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (p k).2.1) = ordinaryJetOrder (dirs k) :=
    Finset.sum_congr rfl fun l _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (colors k l) (dirs k l) (hd k l))).length_eq
  let mass := nativeJetFamilyMass f T κ ρ (R/2) (R/2) dirs row
  have hMass : mass ≤ bIrr+bLoc := by
    unfold mass nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact add_le_add hIrrMass hLocMass
  have hBudget : bIrr+bLoc < ⊤ := ENNReal.add_lt_top.mpr ⟨hIrr,hLoc⟩
  have hCanonical :
      nativeJetFamilyMass (fun k => (p k).1) T κ ρ (R/2) (R/2)
        (fun k => selectedPlaneDirections ∘ (p k).2.1) row = mass := by
    unfold mass nativeJetFamilyMass nativeJetMass
    exact tsum_congr fun k => by rw [hOrder]
  have hFin := hCanonical.trans_lt (hMass.trans_lt hBudget)
  obtain ⟨v', hSetwise', hMassV⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ
    (R/2) (R/2) hκ.le hρ (half_pos hR) p (fun k => (word k).1.property.2)
    (fun k => selectedPlaneDirections ∘ (p k).2.1) row (fun _ => rfl) hFin
  have hEq : v' = v := by
    funext y
    ext E hE
    exact (hSetwise' y E hE).unique (hSetwise y E hE)
  subst v'
  have hConserv := finiteWindowOrdinaryFullSuccessorRead_of_setwise w g j κ ρ a₀
    hκ hρ ha₀ U hU hRead hScalar hLog hRaw hFin v hSetwise hMassV
  obtain ⟨hFull, hCap⟩ := fullOrdinaryRead_and_stagedCap_of_conservingRowsAt w hL g κ H ρ
    hκ.le hH hρ hHρ j bIrr bLoc hBudget v hv hOut hConserv
  have hFinite (y : SelectedScalarInputWord) :
      IsFiniteMeasure (v ⟨y.1.val,y.2,Fin.elim0⟩).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2) hκ.le hρ
      (half_pos hR) y.1.property.2 _ _ ((ENNReal.le_tsum
        (f := fun q : SectorWord 0 => nativeJetMass T κ ρ (R/2) (R/2)
          (selectedPlaneDirections ∘ q.2.1) (v q)) ⟨y.1.val,y.2,Fin.elim0⟩).trans_lt
        (hMassV.trans_lt hFin))
  exact ⟨v,hv,hFinite,hSetwise,hFull,hCap,hOut⟩

/-- The full transfer and staged bound of the restored successor. -/
theorem rowsAt_full_succ_and_stagedCap_of_cutMass_and_contacts
    (w : Window) (hL : 1 ≤ w.L) (g : ℝ) (j : ℕ)
    (κ H ρ a₀ : ℝ) (hH : 0 ≤ H) (hHρ : H ≤ ρ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (U : SelectedPlaneWords)
    (hU : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (bIrr bLoc : ℝ≥0∞) (hIrr : bIrr < ⊤) (hLoc : bLoc < ⊤) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1+z'
    let X := gmt20NativeShellInput P c w.L z (ordinary w g j w.L)
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    let C := P.shellCovariance c w.L j z
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j w.L) U k.2
    let trim (k : I) := (K k).trim (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
      (nativePositionSourceDegree_le 0)
    let G := nativePositionTrimGeometryT T R hR
    let contact (l : NativePositionLocalLabel 0) (k : I) :=
      nativePositionContactAmplitude (trim k) G (K k).colors ζ (ν k) l
    let A (l : NativePositionLocalLabel 0) := (∑' k, contact l k) - finiteWindowKineticContacts z' 0 l
    let labels := nativePositionLocalWordLabels
    let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
    let f : S → ℕ := Sum.elim (fun k => (K k.1).degree) (labels.degree 0)
    let colors : ∀ k : S, Fin (f k) → Bool × Bool
      | .inl k => (K k.1).colors
      | .inr l => labels.colors 0 l
    let dirs : ∀ k : S, Fin (f k) → List (Fin 2)
      | .inl k => (trim k.1).directions k.2
      | .inr l => labels.directions 0 l
    let hd (k : S) (l : Fin (f k)) : (dirs k l).length ≤ 2 := by
      rcases k with ⟨k,t⟩ | k
      · exact receiverCap (trim k) (fun i => selectedPlaneDirections_length_le_two
          ((k.2.1 ((K k).pick (.inr (.inr i))).1).2 ((K k).pick (.inr (.inr i))).2)) t l
      · exact nativePositionLocalWordLabels_directions_length_le_two 0 k l
    let word (k : S) : SelectedScalarInputWord :=
      ⟨⟨f k, Sum.rec (fun k => (K k.1).degree_even) (labels.even 0) k,
        Sum.rec (fun k => (K k.1).degree_pos) (labels.positive 0) k⟩,
        fun l => (colors k l, receiverJet (dirs k l) (hd k l))⟩
    let p (k : S) : SectorWord 0 := ⟨(word k).1.val,(word k).2,Fin.elim0⟩
    let row : ∀ k, VM (f k) 0
      | .inl k => nativePositionTrimFamily trim G ζ ν k
      | .inr l => VectorMeasure.dirac 0 (A l)
    let wordRead (v : ∀ p : SelectedScalarInputWord, VM p.1.val 0)
        (u : Finset (Fin (4*irDim c w.L))) (p : SelectedScalarInputWord) :=
      b.coord u (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
        Fin.elim0 (v p))
    (∀ u, HasSum (wordRead (fun p => U p.1.val 0 p.2 Fin.elim0) u) (b.coord u X)) →
    scalarPart (ordinary w g j w.L) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    nativeJetFamilyMass (fun k => (K k).degree) T κ a₀ R R d ν < ⊤ →
    nativeJetFamilyMass (fun k : NativePositionTrimFamilyLabel trim => f (.inl k))
      T κ ρ (R/2) (R/2) (fun k => dirs (.inl k)) (fun k => row (.inl k)) ≤ bIrr →
    nativeJetFamilyMass (fun l : NativePositionLocalLabel 0 => f (.inr l))
      T κ ρ (R/2) (R/2) (fun l => dirs (.inr l)) (fun l => row (.inr l)) ≤ bLoc →
    let X' := gmt20NativeShellInput P c w.L z' (ordinary w g (j+1) w.L)
    ∃ v, RowsAt w g κ ρ (j+1) w.L w.pos bIrr bLoc v ∧
      (∀ u, HasSum (wordRead (fun p => v ⟨p.1.val,p.2,Fin.elim0⟩) u) (b.coord u X')) ∧
      stagedOrdinaryNuExt w H κ (j+1) (fun u => b.coord u X') ≤ bIrr+bLoc ∧
      scalarPart (ordinary w g (j+1) w.L) = 0 := by
  intro c T R hR hT P z z' ζ X Q b C I K d ν trim G contact A labels S f colors dirs hd word p row
    wordRead hRead hScalar hLog hRaw hIrrMass hLocMass X'
  obtain ⟨v,hRows,_,_,hFull,hCap,hZero⟩ :=
    rowsAt_full_succ_with_fibres_of_cutMass_and_contacts w hL g j κ H ρ a₀ hH hHρ hκ hρ ha₀
      U hU bIrr bLoc hIrr hLoc hRead hScalar hLog hRaw hIrrMass hLocMass
  exact ⟨v,hRows,hFull,hCap,hZero⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
