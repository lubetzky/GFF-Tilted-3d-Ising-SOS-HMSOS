-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
public import TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel
import TiltedIsing.Impl.Reference.PositionShellStepReads
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Native ordinary receiving rows on the shared grouped carrier -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The native row label in the grouped vertex index, keeping the
ordered colours and collecting derivative directions into their jets. -/
@[expose] def nativePositionGroupedWordIndex
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (hd : ∀ i k, (labels.directions 0 i k).length ≤ 2) (i : I 0) : SelectedScalarInputWord :=
  ⟨⟨labels.degree 0 i, labels.even 0 i, labels.positive 0 i⟩,
    fun k => (labels.colors 0 i k, receiverJet (labels.directions 0 i k) (hd i k))⟩

/-- Group the signed native ordinary rows over the same vertex index
used for the auxiliary recursion. The setwise sum fixes the measures
and keeps the native receiving mask and its full mass budget. -/
theorem nativePositionOrdinaryGroupedRows_of_maskedReads
    {I : Fin 2 → Type*} [Countable (I 0)] (labels : NativePositionWordLabels I)
    (hd : ∀ i k, (labels.directions 0 i k).length ≤ 2)
    (w : Window) (j : ℕ) (κ a : ℝ) (hκ : 0 ≤ κ) (ha : 0 < a)
    (U : NativePositionWords labels) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let Q := nativeReceivingLowModeProjection c w.L j
    let a₀ : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let p := nativePositionGroupedWordIndex labels hd
    let label (i : I 0) : SectorWord 0 := ⟨(p i).1.val,(p i).2,Fin.elim0⟩
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let Y (i : I 0) := nativeSuccessorPairedJetWord c w.L T a₀
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    let M := nativeJetFamilyMass (labels.degree 0) T κ a R R (labels.directions 0) (U 0)
    ∀ X : Alg (irDim c w.L), M < ⊤ →
      (∀ read : Alg (irDim c w.L) →ₗ[ℂ] ℂ, (∀ V, read (Q V) = read V) →
        HasSum (fun i => read (Y i)) (read (Q X))) →
      ∃ v : ∀ y : SectorWord 0, VM y.1 0,
        nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ a R R
          (fun y => selectedPlaneDirections ∘ y.2.1) v ≤ M ∧
        (∀ y E, MeasurableSet E → HasSum
          (fun i : label ⁻¹' {y} =>
            (cast (congrArg (fun z : SectorWord 0 => VM z.1 0)
              (show label i.val = y from i.property)) (U 0 i.val)) E) (v y E)) ∧
        ∀ u, HasSum (fun y : SelectedScalarInputWord => (basis _).coord u (Q
          (finiteWindowTransferWord w (Prod.fst ∘ y.2) (selectedPlaneDirections ∘ y.2) Fin.elim0
            (v ⟨y.1.val,y.2,Fin.elim0⟩)))) ((basis _).coord u (Q X)) := by
  intro c T hT R hR Q a₀ p label Y M X hM hReads
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
  have hPerm (i : I 0) (k : Fin (labels.degree 0 i)) :
      (selectedPlaneDirections ((p i).2 k)).Perm (labels.directions 0 i k) :=
    List.perm_iff_count.mpr (receiverJet_counts _ _ _)
  have hMass : nativeJetFamilyMass (fun i => (p i).1.val) T κ a R R
      (fun i => selectedPlaneDirections ∘ (p i).2) (U 0) = M := by
    apply tsum_congr
    intro i
    let dirs := fun k => selectedPlaneDirections
      (labels.colors 0 i k, receiverJet (labels.directions 0 i k) (hd i k))
    have hOrder : ordinaryJetOrder dirs = ordinaryJetOrder (labels.directions 0 i) :=
      Finset.sum_congr rfl fun k _ => (hPerm i k).length_eq
    change nativeJetMass T κ a R R dirs (U 0 i) =
      nativeJetMass T κ a R R (labels.directions 0 i) (U 0 i)
    simp only [nativeJetMass, hOrder]
  have hRead := hasSum_maskedCoord_of_maskedReads c w.L j Y X hReads
  have hY (q : Fin 0 → ℤ × ℤ) (i : I 0) :
      finiteWindowTransferWord w (Prod.fst ∘ (p i).2) (selectedPlaneDirections ∘ (p i).2) q (U 0 i) =
        Y i := by
    let dirs := fun k => selectedPlaneDirections
      (labels.colors 0 i k, receiverJet (labels.directions 0 i k) (hd i k))
    change finiteWindowTransferWord w (labels.colors 0 i) dirs q (U 0 i) = Y i
    have hDir (k : Fin (labels.degree 0 i)) : (dirs k).Perm (labels.directions 0 i k) := hPerm i k
    rw [finiteWindowTransferWord_eq_of_directionPerm w _ dirs _ hDir q (U 0 i),
      show q = fun _ => 0 from Subsingleton.elim _ _, finiteWindowTransferWord_zeroTransfer_eq_paired]
  obtain ⟨v,hv,hSet,hMask⟩ := finiteWindowGroupedReceiving_hasSum_of_transferRows w j κ a R R
    hκ ha hR Fin.elim0 p (U 0) (fun _ => X) (hMass.trans_lt hM)
    (fun q u => by simpa only [hY] using hRead u)
  exact ⟨v,hv.trans_eq hMass,hSet, hMask Fin.elim0⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
