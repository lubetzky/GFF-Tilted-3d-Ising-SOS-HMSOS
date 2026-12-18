-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySuccessorFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryTranslation
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumGuard
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreRestriction
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedAtomicFibre
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Signed Taylor reconstruction at either period of one ordinary run -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem unmasked_hasSum {I E : Type*} (r : E → ℂ) (Q : E → E)
    (Y : I → E) (x : ℂ) (hQ : ∀ A, r (Q A) = r A)
    (h : HasSum (fun i => r (Q (Y i))) x) : HasSum (fun i => r (Y i)) x :=
  h.congr_fun fun i => (hQ (Y i)).symm

private theorem ordinaryRowsAt_hasSum_of_conserving
    (w : Window) (hL : 1 ≤ w.L) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (hNext : scalarPart (ordinary w g (j+1) B) = 0)
    (v : ∀ y : SectorWord 0, VM y.1 0)
    (hFin : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (v ⟨y.1.val,y.2,Fin.elim0⟩).variation) :
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let Q := nativeReceivingLowModeProjection c B (j+1)
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c B (zAt w g (j+1)) (ordinary w g (j+1) B)
    let read (u : Finset (Fin (4*irDim c B))) := (basis (irDim c B)).coord u
    let word (y : SelectedScalarInputWord) :=
      finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (v ⟨y.1.val,y.2,Fin.elim0⟩)
    (∀ u, u.Nonempty → (∀ A, read u (Q A) = read u A) →
      (∀ x, (∏ l ∈ u, nativeCenteredRetainedTranslation c B T x l) = 1) →
      HasSum (fun y => read u (Q (word y))) (read u (Q X))) →
    ∀ u, HasSum (fun y => read u (Q (word y))) (read u (Q X)) := by
  intro c T aux Q X read word hConserv u
  let (y : SelectedScalarInputWord) :
      IsFiniteMeasure (v ⟨y.1.val,y.2,Fin.elim0⟩).variation := hFin y
  apply finiteWindowAuxiliaryOrdinaryPrepared_hasSum_of_conserving w hL g B hB j hNext
    (fun y : SelectedScalarInputWord => y.1.val) (fun y => y.1.property.1)
    (fun y => y.1.property.2) (fun y => Prod.fst ∘ y.2) (fun y => selectedPlaneDirections ∘ y.2)
    (fun y => v ⟨y.1.val,y.2,Fin.elim0⟩) _ u
  intro u' hu hMask hNeutral
  change HasSum (fun y => read u' (word y)) (read u' (Q X))
  exact unmasked_hasSum (read u') Q word (read u' (Q X)) hMask (hConserv u' hu hMask hNeutral)

/-- Group the actual Taylor branches and restored, kinetically subtracted
contacts at an arbitrary positive period. One signed reconstruction works
for the physical and auxiliary histories sharing the original window.
The setwise fibre sum identifies the returned table with its signed
Taylor branches and restored contact atoms. -/
theorem rowsAt_succ_of_cutMass_and_contacts
    (w : Window) (hL : 1 ≤ w.L) (g B : ℝ) (hB : 0 < B) (j : ℕ)
    (κ ρ a₀ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ) (ha₀ : 0 < a₀)
    (U : SelectedPlaneWords)
    (hU : ∀ y : SelectedScalarInputWord, IsFiniteMeasure (U y.1.val 0 y.2 Fin.elim0).variation)
    (bIrr bLoc : ℝ≥0∞) (hIrr : bIrr < ⊤) (hLoc : bLoc < ⊤) :
    let c := packet7InitialRadius w.D
    let T := c/2*B
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hB
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let aux : Window := ⟨w.D,B,hB,w.M⟩
    let P := packet7C3Parameters w.D
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1+z'
    let X := gmt20NativeShellInput P c B z (ordinary w g j B)
    let Q := nativeReceivingLowModeProjection c B j
    let b := basis (irDim c B)
    let C := P.shellCovariance c B j z
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (k : I) := finiteWindowGroupedCut k.2.1 k.2.2
    let d (k : I) := (K k).directions (fun i => selectedPlaneDirections ∘ (k.2.1 i).2)
    let ν (k : I) := finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D z j B) U k.2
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
    (∀ u, HasSum (fun y : SelectedScalarInputWord => b.coord u (Q
      (finiteWindowTransferWord aux (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2)
        Fin.elim0 (U y.1.val 0 y.2 Fin.elim0)))) (b.coord u (Q X))) →
    scalarPart (ordinary w g j B) = 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    nativeJetFamilyMass (fun k => (K k).degree) T κ a₀ R R d ν < ⊤ →
    nativeJetFamilyMass (fun k : NativePositionTrimFamilyLabel trim => f (.inl k))
      T κ ρ (R/2) (R/2) (fun k => dirs (.inl k)) (fun k => row (.inl k)) ≤ bIrr →
    nativeJetFamilyMass (fun l : NativePositionLocalLabel 0 => f (.inr l))
      T κ ρ (R/2) (R/2) (fun l => dirs (.inr l)) (fun l => row (.inr l)) ≤ bLoc →
    ∃ v, RowsAt w g κ ρ (j+1) B hB bIrr bLoc v ∧
      ∀ y F, MeasurableSet F → HasSum (fun k : p ⁻¹' {y} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0)
          (show p k.val = y from k.property)) (row k.val)) F) (v y F) := by
  classical
  intro c T R hR hT aux P z z' ζ X Q b C I K d ν trim G contact A labels S f colors dirs hd word p row
    hRead hScalar hLog hRaw hBranch hContact
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  have hf (k : S) : 0 < f k := (word k).1.property.2
  have hOrder (k : S) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (p k).2.1) = ordinaryJetOrder (dirs k) :=
    Finset.sum_congr rfl fun l _ =>
      (List.perm_iff_count.mpr (receiverJet_counts (colors k l) (dirs k l) (hd k l))).length_eq
  let mass := nativeJetFamilyMass f T κ ρ (R/2) (R/2) dirs row
  have hMass : mass ≤ bIrr + bLoc := by
    unfold mass nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact add_le_add hBranch hContact
  have hMassFin := hMass.trans_lt (ENNReal.add_lt_top.mpr ⟨hIrr,hLoc⟩)
  obtain ⟨v,hSetwise,hv⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ ρ (R/2) (R/2)
    hκ.le hρ (half_pos hR) p hf dirs row hOrder hMassFin
  have hCanonical :
      nativeJetFamilyMass (fun k => (p k).1) T κ ρ (R/2) (R/2)
        (fun k => selectedPlaneDirections ∘ (p k).2.1) row = mass := by
    unfold mass nativeJetFamilyMass nativeJetMass
    exact tsum_congr fun k => by rw [hOrder]
  have hNext := (finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog w g B j hScalar hLog).2
  have hFin (y : SelectedScalarInputWord) :
      IsFiniteMeasure (v ⟨y.1.val,y.2,Fin.elim0⟩).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) y.1.property.2 (selectedPlaneDirections ∘ y.2) _
      ((ENNReal.le_tsum (⟨y.1.val,y.2,Fin.elim0⟩ : SectorWord 0)).trans_lt (hv.trans_lt hMassFin))
  have hConserv := finiteWindowAuxiliaryOrdinarySuccessorRead_of_setwise w g B hB j κ ρ a₀ hκ hρ ha₀ U hU
    hRead hScalar hLog hRaw (hCanonical.trans_lt hMassFin) v hSetwise (hv.trans_eq hCanonical.symm)
  have hSigned := ordinaryRowsAt_hasSum_of_conserving w hL g B hB j hNext v hFin hConserv
  let irr (y : SectorWord 0) := 3 ≤ y.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ y.2.1)
  have hBranchIrr (k : NativePositionTrimFamilyLabel trim) : irr (p (.inl k)) := by
    unfold irr
    rw [hOrder]
    change 3 ≤ (K k.1).degree/2 + ordinaryJetOrder ((trim k.1).directions k.2)
    simpa only [Fin.val_zero,Nat.add_zero] using (trim k.1).irrelevant k.2
  have hContactLoc (l : NativePositionLocalLabel 0) : ¬ irr (p (.inr l)) := by
    unfold irr
    rw [hOrder]
    change ¬ 3 ≤ labels.degree 0 l/2 + ordinaryJetOrder (labels.directions 0 l)
    simpa only [NativePositionIrrelevantLabel, Fin.val_zero, Nat.add_zero]
      using nativePositionLocalWordLabels_not_irrelevant 0 l
  have hScale : ((2 : ℝ)^(j+1))⁻¹ = R/2 := by
    rw [pow_succ,mul_inv,div_eq_mul_inv]
  refine ⟨v,?_,hSetwise⟩
  unfold RowsAt
  have hTR : 0 < (R/2)*(packet7InitialRadius w.D/2*B) := mul_pos (half_pos hR) hT
  simp only [hScale, nativeJetFamilyMassAt, dite_eq_left hTR]
  refine ⟨hv.trans hMass,?_,?_,?_,hSigned⟩
  · refine (finiteWindowPreparedFibre_restrict_mass_le T κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) p hf dirs row hOrder hMassFin v hSetwise irr).trans ?_
    unfold nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [hBranchIrr, ite_true, hContactLoc, ite_false, nativeJetMass, VectorMeasure.variation_zero,
      lintegral_zero_measure, mul_zero, tsum_zero, add_zero]
    exact hBranch
  · have h := finiteWindowPreparedFibre_restrict_mass_le T κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) p hf dirs row hOrder hMassFin v hSetwise (fun y => ¬ irr y)
    simp only [ite_not] at h
    refine h.trans ?_
    unfold nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [hBranchIrr, ite_true, hContactLoc, ite_false, nativeJetMass, VectorMeasure.variation_zero,
      lintegral_zero_measure, mul_zero, tsum_zero, zero_add]
    exact hContact
  · intro y hy
    apply finiteWindowPreparedFibre_eq_atom_of_atomicRows _ (v y) ?_ (hSetwise y)
    rintro ⟨k,hk⟩
    change p k = y at hk
    subst y
    rcases k with k | l
    · exact (hy (hBranchIrr k)).elim
    · exact ⟨A l,rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
