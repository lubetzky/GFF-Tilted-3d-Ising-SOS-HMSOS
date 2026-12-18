-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryTrimBatch
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedAtomicFibre
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedRunningContacts
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryConservingRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreRestriction
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PositionShellSectorReadout

/-! # Ordinary prepared reconstruction with separate branch and contact budgets -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The outgoing ordinary Taylor branches of the grouped raw cut table,
with the signed row evaluated before the weighted variation. -/
@[expose] noncomputable def finiteWindowGroupedOrdinaryTrimBranchMass
    (w : Window) (g : ℝ) (j : ℕ) (κ ρ : ℝ) (U : SelectedPlaneWords) : ℝ≥0∞ :=
  let T := packet7InitialRadius w.D/2*w.L
  let R := ((2 : ℝ)^j)⁻¹
  let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let I := Σ r : ℕ, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let d₀ (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
  let ν (p : I) := finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.2.1 p.2.2
  let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (d₀ p)
    (K p).degree_even (K p).degree_pos (Nat.zero_le 2)
  let G := nativePositionTrimGeometryT T R hR
  let B := NativePositionTrimFamilyLabel trim
  nativeJetFamilyMass (fun p : B => (K p.1).degree) T κ ρ (R/2) (R/2)
    (fun p => (trim p.1).directions p.2) (nativePositionTrimFamily trim G (1+zAt w g (j+1)) ν)

/-- The signed grouped successor spends the branch and restored-contact
budgets separately on the same table. The outgoing vacuum guard is
sufficient to complete the conserving signed read. -/
theorem finiteWindowGroupedOrdinaryPrepared_of_splitMass_and_vacuum
    (w : Window) (g : ℝ) (j : ℕ)
    (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (U : SelectedPlaneWords) (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hModes : irModes (packet7InitialRadius w.D) w.L ⊆ irModes (gmt20NativeUVRadius w.M) w.L)
    (B A : ℝ≥0∞) (hB : B < ⊤) (hA : A < ⊤) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let P := packet7C3Parameters w.D
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let V := packet9PilotAmplitudeHistory w g J 0
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let C := P.shellCovariance c w.L j z
    let X := gmt20NativeShellInput P c w.L z (logNormalized (V j))
    let X' := gmt20NativeShellInput P c w.L z' (logNormalized (V (j+1)))
    let Q := nativeReceivingLowModeProjection c w.L j
    let Q' := nativeReceivingLowModeProjection c w.L (j+1)
    let b := basis (irDim c w.L)
    let d (p : SelectedScalarInputWord) := selectedPlaneDirections ∘ p.2
    let M := ∑' r, finiteWindowGroupedCutMass (r := r) w g j κ ρ R R U Fin.elim0 Fin.elim0
    scalarPart (V j) ≠ 0 → scalarPart (V (j+1)) ≠ 0 →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute X) n)‖) →
    (∀ f β, Even f → 0 < f → IsFiniteMeasure (U f 0 β Fin.elim0).variation) →
    (∀ v, HasSum (fun p : SelectedScalarInputWord => b.coord v (Q (finiteWindowTransferWord w
      (Prod.fst ∘ p.2) (d p) Fin.elim0 (U p.1.val 0 p.2 Fin.elim0)))) (b.coord v (Q X))) →
    M < ⊤ → ‖(1+z')⁻¹‖ ≤ 2 →
    finiteWindowGroupedOrdinaryTrimBranchMass w g j κ ρ U ≤ B →
    nativeJetFamilyMass (m := 0) (nativePositionLocalWordLabels.degree 0) T κ ρ (R/2) (R/2)
      (nativePositionLocalWordLabels.directions 0)
      (fun l => VectorMeasure.dirac 0 (finiteWindowGroupedOrdinaryRestoredAmplitude w g j U l -
        finiteWindowKineticContacts z' 0 l)) ≤ A →
    let irr (y : SectorWord 0) := 3 ≤ y.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ y.2.1)
    ∃ v : ∀ y : SectorWord 0, VM y.1 0,
      nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ (R/2) (R/2)
        (fun y => selectedPlaneDirections ∘ y.2.1) v ≤
        B + A ∧
      (∀ [DecidablePred irr], nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ (R/2) (R/2)
        (fun y => selectedPlaneDirections ∘ y.2.1) (fun y => if irr y then v y else 0) ≤ B) ∧
      (∀ [DecidablePred irr], nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ (R/2) (R/2)
        (fun y => selectedPlaneDirections ∘ y.2.1) (fun y => if irr y then 0 else v y) ≤ A) ∧
      (∀ y, ¬ irr y →
        v y = VectorMeasure.dirac 0 (v y Set.univ)) ∧
      ∀ u, HasSum (fun p : SelectedScalarInputWord => b.coord u (Q' (finiteWindowTransferWord w
        (Prod.fst ∘ p.2) (d p) Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)))) (b.coord u (Q' X')) := by
  classical
  intro c T P R hR hT _ _ _ V z z' C X X' Q Q' b d M hVac hNextVac hLog hV hRows hM hDiv hBranch hAtom irr
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let d₀ (p : I) := (K p).directions (fun i => selectedPlaneDirections ∘ (p.2.1 i).2)
  let ν (p : I) := finiteWindowGroupedCutMeasure w g j U Fin.elim0 Fin.elim0 p.2.1 p.2.2
  let trim (p : I) := nativePositionTrimOfPositiveAtMostTwo (d₀ p)
    (K p).degree_even (K p).degree_pos (Nat.zero_le 2)
  let G := nativePositionTrimGeometryT T R hR
  let amp (l : NativePositionLocalLabel 0) := finiteWindowGroupedOrdinaryRestoredAmplitude w g j U l -
    finiteWindowKineticContacts z' 0 l
  let L := nativePositionLocalWordLabels
  let Branch := NativePositionTrimFamilyLabel trim
  let S := Branch ⊕ NativePositionLocalLabel 0
  let f : S → ℕ := Sum.elim (fun b => (K b.1).degree) (L.degree 0)
  let β : ∀ i : S, Fin (f i) → Bool × Bool
    | .inl p => (K p.1).colors
    | .inr l => L.colors 0 l
  let dirs : ∀ i : S, Fin (f i) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr l => L.directions 0 l
  let row : ∀ i : S, VM (f i) 0
    | .inl p => nativePositionTrimFamily trim G (1+z') ν p
    | .inr l => VectorMeasure.dirac 0 (amp l)
  have he (i : S) : Even (f i) := by
    cases i with
    | inl p => exact (K p.1).degree_even
    | inr l => exact L.even 0 l
  have hf (i : S) : 0 < f i := by
    cases i with
    | inl p => exact (K p.1).degree_pos
    | inr l => exact L.positive 0 l
  have hd₀ (p : I) (l : Fin (K p).degree) : (d₀ p l).length ≤ 2 :=
    selectedPlaneDirections_length_le_two
      ((p.2.1 ((K p).pick (.inr (.inr l))).1).2 ((K p).pick (.inr (.inr l))).2)
  have hd (i : S) (k : Fin (f i)) : (dirs i k).length ≤ 2 := by
    cases i with
    | inl p => exact receiverCap (trim p.1) (hd₀ p.1) p.2 k
    | inr l => exact nativePositionLocalWordLabels_directions_length_le_two 0 l k
  let label (i : S) : SelectedScalarInputWord :=
    ⟨⟨f i,he i,hf i⟩,fun k => (β i k, receiverJet (dirs i k) (hd i k))⟩
  have hPerm (i : S) (k : Fin (f i)) : (d (label i) k).Perm (dirs i k) :=
    List.perm_iff_count.mpr (receiverJet_counts (β i k) (dirs i k) (hd i k))
  have hMass : nativeJetFamilyMass f T κ ρ (R/2) (R/2) dirs row ≤ B + A := by
    unfold nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    exact add_le_add hBranch hAtom
  have hMassFin := hMass.trans_lt (ENNReal.add_lt_top.mpr ⟨hB,hA⟩)
  let (i : S) : IsFiniteMeasure (row i).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2) hκ.le hρ
      (half_pos hR) (hf i) (dirs i) (row i) ((ENNReal.le_tsum i).trans_lt hMassFin)
  have hRead (u : Finset (Fin (4*irDim c w.L))) :
      HasSum (fun i : S => b.coord u (Q' (finiteWindowTransferWord w (β i) (dirs i)
        Fin.elim0 (row i)))) (b.coord u (Q' X')) := by
    refine finiteWindowOrdinaryPrepared_hasSum_of_conserving_and_vacuum
      w g (j+1) J hModes f he hf β dirs row hNextVac ?_ u
    intro v hv hMask hNeutral
    have h₀ := finiteWindowGroupedOrdinaryTrim_hasSum_of_incoming w g j κ ρ hκ hρ U J v hv
      hNeutral hMask hVac hLog hV hRows hM hDiv
    refine h₀.congr_fun fun i => ?_
    rcases i with ⟨p,t⟩ | l <;> rfl
  let p (i : S) : SectorWord 0 := ⟨(label i).1.val,(label i).2,Fin.elim0⟩
  have hOrder (i : S) : ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) =
      ordinaryJetOrder (dirs i) :=
    Finset.sum_congr rfl fun k _ => (hPerm i k).length_eq
  have hCanon : nativeJetFamilyMass f T κ ρ (R/2) (R/2)
      (fun i => selectedPlaneDirections ∘ (p i).2.1) row =
      nativeJetFamilyMass f T κ ρ (R/2) (R/2) dirs row := by
    unfold nativeJetFamilyMass nativeJetMass
    exact tsum_congr fun i => by rw [hOrder]
  obtain ⟨v,hv,hSetwise,hvRead⟩ := finiteWindowGroupedReceiving_hasSum_of_transferRows
    w (j+1) κ ρ (R/2) (R/2) hκ.le hρ (half_pos hR) Fin.elim0 label row
    (fun _ => X') (hCanon.trans_lt hMassFin) (fun q u => by
      have hq : q = Fin.elim0 := Subsingleton.elim _ _
      subst q
      exact (hRead u).congr_fun fun i => congrArg (fun Y => b.coord u (Q' Y))
        (finiteWindowTransferWord_eq_of_directionPerm w (β i)
          (selectedPlaneDirections ∘ (p i).2.1) (dirs i) (hPerm i) Fin.elim0 (row i)))
  have hirr (i : Branch) : irr (p (.inl i)) := by
    change 3 ≤ (K i.1).degree/2 + ordinaryJetOrder (selectedPlaneDirections ∘ (p (.inl i)).2.1)
    rw [hOrder (.inl i)]
    change 3 ≤ (K i.1).degree/2 + ordinaryJetOrder ((trim i.1).directions i.2)
    simpa only [Nat.add_zero] using (trim i.1).irrelevant i.2
  have hlocal (i : NativePositionLocalLabel 0) : ¬ irr (p (.inr i)) := by
    change ¬ 3 ≤ L.degree 0 i/2 + ordinaryJetOrder (selectedPlaneDirections ∘ (p (.inr i)).2.1)
    rw [hOrder (.inr i)]
    change ¬ 3 ≤ L.degree 0 i/2 + ordinaryJetOrder (L.directions 0 i)
    simpa only [NativePositionIrrelevantLabel, Fin.val_zero, Nat.add_zero] using
      nativePositionLocalWordLabels_not_irrelevant 0 i
  refine ⟨v,hv.trans (hCanon.trans_le hMass),?_,?_,?_,hvRead Fin.elim0⟩
  · intro dIrr
    let hRes := finiteWindowPreparedFibre_restrict_mass_le T κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) p hf dirs row hOrder hMassFin v hSetwise irr
    refine hRes.trans ?_
    unfold nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [hirr, ite_true, hlocal, ite_false, nativeJetMass, VectorMeasure.variation_zero,
      lintegral_zero_measure, mul_zero, tsum_zero, add_zero]
    exact hBranch
  · intro dIrr
    let hRes := finiteWindowPreparedFibre_restrict_mass_le T κ ρ (R/2) (R/2)
      hκ.le hρ (half_pos hR) p hf dirs row hOrder hMassFin v hSetwise (fun y => ¬ irr y)
    simp only [ite_not] at hRes
    refine hRes.trans ?_
    unfold nativeJetFamilyMass
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
    simp only [hirr, ite_true, hlocal, ite_false, nativeJetMass, VectorMeasure.variation_zero,
      lintegral_zero_measure, mul_zero, tsum_zero, zero_add]
    exact hAtom
  · intro y hy
    apply finiteWindowPreparedFibre_eq_atom_of_atomicRows _ (v y) ?_ (hSetwise y)
    rintro ⟨i,hi⟩
    change p i = y at hi
    subst y
    rcases i with i | i
    · exact (hy (hirr i)).elim
    · exact ⟨amp i,rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
