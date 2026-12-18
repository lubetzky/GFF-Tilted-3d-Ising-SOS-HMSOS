-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchingMask
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction

/-! # The masked input on the surviving vacuum labels -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The original mask acts as the identity on every occurrence with
the paired labels in the relabelled vacuum cut. -/
theorem vacuumLabelledInput_eq_unmasked
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w σ : Equiv.Perm (Fin s.q)) (ω : Fin s.q → Fin 2)
    (z : Fin (s.q+s.q+0) → JetLeg × Pt) (K : Fin (s.r+1) → Raw)
    (hLabel : ∀ l, (z l).1.1 = routedSlotLabels σ ω Fin.elim0 l) :
    let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
    let mask (v : Fin (s.r+1)) (a : Fin (A.words v).length → JetLeg) :=
      (List.ofFn fun l => decide ((a l).1.val % 2 = 0)) =
        List.ofFn (fun l => (s.legs v l).1.2)
    jetKernelOneStepInputProduct A (sourceRGRawMaskedInput A mask K) z =
      jetKernelOneStepInputProduct A (fun v => K v (A.words v).length) z := by
  classical
  intro A mask
  unfold jetKernelOneStepInputProduct
  apply Finset.prod_congr rfl
  intro v _
  rw [sourceRGRawMaskedInput, ite_eq_left]
  unfold mask
  simp only [hLabel]
  let colour (l : Fin (s.q+s.q+0)) :=
    decide ((routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4) l).val % 2 = 0)
  change List.ofFn (colour ∘ (A.words v).get) = _
  rw [← List.map_ofFn (f := (A.words v).get) (g := colour)]
  have hWord : List.ofFn (A.words v).get = A.words v := List.ofFn_getElem
  rw [hWord]
  exact maskAtPick_of_relabel s b w σ ω v

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
