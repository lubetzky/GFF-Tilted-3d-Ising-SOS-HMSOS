-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySuccessorFibre
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySuccessorFibre
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFullGroupedOrdinary
import TiltedIsing.Impl.RG.SelectedFiniteWindowFullOrdinaryTrim
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorFibre
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Full reads of the grouped ordinary successor -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open PlaneContract

/-- The actual Taylor branches and signed local atoms, grouped setwise by
their ordered labels, read the successor on each nonempty conserving
coordinate of the full physical-period algebra. -/
theorem finiteWindowOrdinaryFullSuccessorRead_of_setwise
    (w : Window) (g : ℝ) (j : ℕ)
    (κ ρ a₀ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (U : SelectedPlaneWords)
    (hU : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation) :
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
    let X' := gmt20NativeShellInput P c w.L z' (ordinary w g (j+1) w.L)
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
    (∀ u, HasSum (fun y : SelectedScalarInputWord => b.coord u
      (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (U y.1.val 0 y.2 Fin.elim0))) (b.coord u X)) →
    scalarPart (ordinary w g j w.L) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    nativeJetFamilyMass (fun k => (K k).degree) T κ a₀ R R d ν < ⊤ →
    let mass := nativeJetFamilyMass (fun k => (p k).1) T κ ρ (R/2) (R/2)
      (fun k => selectedPlaneDirections ∘ (p k).2.1) row
    mass < ⊤ →
    ∀ v : ∀ y : SectorWord 0, VM y.1 0,
      (∀ y F, MeasurableSet F → HasSum (fun k : p ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0)
          (show p k.val = y from k.property)) (row k.val)) F) (v y F)) →
      nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ (R/2) (R/2)
        (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ mass →
      ∀ u, u.Nonempty →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) = 1) →
      HasSum (fun y : SelectedScalarInputWord => b.coord u
        (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
          Fin.elim0 (v ⟨y.1.val,y.2,Fin.elim0⟩))) (b.coord u X') := by
  classical
  intro c T R hR hT P z z' ζ X X' b C I K d ν trim G contact A labels S f colors dirs hd word p row
    hRead hScalar hLog hRaw mass hOutMass v hSigned hMass u hu hNeutral
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hGroup := groupedOrdinaryCoord_hasSum_of_test w 0 κ ρ (R/2) hκ.le hρ (half_pos hR)
    word row v u (b.coord u X') hOutMass hSigned hMass
  simp only [finiteWindow_receivingZero_coord] at hGroup
  apply hGroup
  intro hAbsRows
  let test (y : SectorWord 0) (M : VM y.1 0) :=
    b.coord u (finiteWindowTransferWord w (Prod.fst ∘ y.2.1)
      (selectedPlaneDirections ∘ y.2.1) Fin.elim0 M)
  have hTests (k : S) : test (p k) (row k) =
      b.coord u (finiteWindowTransferWord w (colors k) (dirs k) Fin.elim0 (row k)) := by
    refine congrArg (b.coord u) (finiteWindowTransferWord_eq_of_directionPerm w
      (colors k) _ _ (fun l => ?_) Fin.elim0 (row k))
    exact List.perm_iff_count.mpr (receiverJet_counts _ _ _)
  have hR₁ : R ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hDirs (k : I) (i : Fin (K k).degree) : (d k i).length ≤ 2 :=
    selectedPlaneDirections_length_le_two
      ((k.2.1 ((K k).pick (.inr (.inr i))).1).2 ((K k).pick (.inr (.inr i))).2)
  obtain ⟨hCuts,hBranches,hContacts,_⟩ := auxiliaryCutReadIngredients_of_mass
    w κ a₀ R hκ ha₀ hR hR₁ z' (fun k => (K k).degree) (fun k => (K k).degree_pos)
    d hDirs (fun k => (K k).colors) trim ν hRaw
  let (k : I) : IsFiniteMeasure (ν k).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ a₀ R R hκ.le ha₀ hR
      (K k).degree_pos (d k) (ν k) ((ENNReal.le_tsum k).trans_lt hRaw)
  have hRawRead := finiteWindowOrdinary_rawCoord_hasSum_of_fullGroupedCuts
    w g j κ a₀ R hκ.le ha₀ hR U hU u hu hNeutral hRead hScalar hLog hRaw
  obtain ⟨_, hActual⟩ := finiteWindowOrdinaryTrim_coord_eq_of_fullRawSum
    (fun k => (K k).degree) d trim w g j κ hκ (fun k => (K k).colors) u ν
    hNeutral hCuts hBranches hContacts hRawRead
  let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
  let F (k : I) (t : (trim k).Branch) := b.coord u
    (nativeSuccessorPairedJetWord c w.L T a (K k).colors ((trim k).directions t)
      (row (.inl ⟨k,t⟩)))
  let H (l : NativePositionLocalLabel 0) :=
    (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c w.L T a (b.coord u)
      (labels.colors 0 l) (fun k => (labels.directions 0 l k).map ![(1,0),(0,1)]) 0 * A l
  have hBranch (k : I) (t : (trim k).Branch) :
      test (p (.inl ⟨k,t⟩)) (row (.inl ⟨k,t⟩)) = F k t := by
    have hZero : (Fin.elim0 : Fin 0 → ℤ × ℤ) = fun _ => 0 := Subsingleton.elim _ _
    rw [hTests]
    change b.coord u (finiteWindowTransferWord w (K k).colors ((trim k).directions t)
      Fin.elim0 (row (.inl ⟨k,t⟩))) = F k t
    rw [hZero, finiteWindowTransferWord_zeroTransfer_eq_paired]
  have hLocal (l : NativePositionLocalLabel 0) :
      test (p (.inr l)) (row (.inr l)) = H l := by
    have hN : ∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T x l) =
        ∏ i : Fin 0, finiteWindowTransferCharacter T x (Fin.elim0 i) := by simpa using hNeutral
    exact (hTests (.inr l)).trans ((finiteWindowTransferWord_coord_dirac_zero w
      (labels.colors 0 l) (labels.directions 0 l) Fin.elim0 (A l) u hN).trans
      (mul_assoc _ _ _).symm)
  exact (ordinarySuccessor_rows_tsum _ hAbsRows F H hBranch hLocal).trans hActual

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
