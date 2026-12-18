-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import Mathlib.Data.List.Perm.Basic

/-! # Canonical derivative labels of localized transfer rows -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The derivatives on each retained occurrence enter through their
commutative product of momentum factors. Sorting that list leaves the
entire transfer-tested receiving word unchanged. -/
theorem finiteWindowTransferWord_eq_of_directionPerm
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool)
    (d e : Fin f → List (Fin 2)) (h : ∀ i, (d i).Perm (e i))
    (q : Fin m → ℤ × ℤ) (U : VM f m) :
    finiteWindowTransferWord w β d q U = finiteWindowTransferWord w β e q U := by
  let c := packet7InitialRadius w.D
  let T := c/2*w.L
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  have hJet (i : Fin f) (x : ℝ × ℝ) :
      nativeOrdinaryOccurrenceJet c w.L T a (β i) ((d i).map ![(1,0),(0,1)]) x =
        nativeOrdinaryOccurrenceJet c w.L T a (β i) ((e i).map ![(1,0),(0,1)]) x := by
    unfold nativeOrdinaryOccurrenceJet
    refine Finset.sum_congr rfl fun k _ => ?_
    have hProd := (((h i).map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)).map
      (fun v => referenceDensityTorusRawFourierPhase T k.1.val
        (if (β i).2 then v else -v))).prod_eq
    rw [hProd]
  unfold finiteWindowTransferWord nativeOrdinaryLabelledRetainedRead
  simp only [hJet, c, T, a]

/-- With zero transfer on every source slot, the transfer word is
the native signed paired word. This includes the ordinary sector. -/
theorem finiteWindowTransferWord_zeroTransfer_eq_paired
    (w : Window) {f m : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (Fin 2)) (U : VM f m) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    finiteWindowTransferWord w β dirs (fun _ => 0) U =
      nativeSuccessorPairedJetWord c w.L T a β dirs U := by
  intro c T _ a
  simp only [finiteWindowTransferWord, nativeSuccessorPairedJetWord, nativeSuccessorPairedJetCoord,
    nativeOrdinaryLabelledRetainedRead, Function.comp_apply, finiteWindowTransferCharacter,
    sub_self, Complex.exp_zero, inv_one, Finset.prod_const_one, mul_one, c, T, a]

namespace PlaneContract

/-- Canonical Taylor branch labels preserve the signed transfer word
of the ordered derivatives in the actual periodic branch. -/
theorem finiteWindowReceiverLabel_transferWord_eq
    {f m : ℕ} (he : Even f) (hf : 0 < f) (hm : m ≤ 2)
    (w : Window) (i : ReceiverBranch he hf hm)
    (q : Fin m → ℤ × ℤ) (V : VM f m) :
    let β := receiverLabel he hf hm i
    finiteWindowTransferWord w (Prod.fst ∘ β) (selectedPlaneDirections ∘ β) q V =
      finiteWindowTransferWord w (Prod.fst ∘ i.1)
        ((receiverTrim he hf hm i.1).directions i.2) q V := by
  intro β
  have hβ : Prod.fst ∘ β = Prod.fst ∘ i.1 := rfl
  rw [hβ]
  refine finiteWindowTransferWord_eq_of_directionPerm w _ _ _ (fun l => ?_) q V
  exact List.perm_iff_count.mpr (receiverJet_counts _ _ _)

end PlaneContract

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
