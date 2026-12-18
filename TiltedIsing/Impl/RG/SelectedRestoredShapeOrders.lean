-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverBridge
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import Mathlib.Tactic

/-! # Vertexwise UV orders for a positive selected shape -/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A restored seed supplies the UV-first order expansion at every positive vertex of a selected
two-source shape. Source colours are pulled back through the shape's ordered source-slot
equivalence, so co-located and split source assignments use the same owner map. -/
theorem selectedP180Shape_vertexRestoredOrders
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (v : SelectedPlaneWords) (d : SelectedP180ScalarShape) (col : Colour)
    (hseed : RestoredSeed D g c v) :
    ∃ top : NativeUVC3TopDilation,
      ∃ A : ∀ i : Fin (d.r + 1), ℕ → VM (d.fields i) (d.sources i),
      ∀ i, (∑' r, (A i r).variation Set.univ) < ⊤ ∧
        ∀ E, MeasurableSet E →
          (∀ r, ViaUV D 0
            (seedOrder D g c top
              (d.legs i) (fun a => col (d.sourceSlots.symm ⟨i, a⟩))
              (.inl ⟨0, d.fields_positive i⟩) r E) (A i r E)) ∧
          HasSum (fun r => A i r E) (v (d.fields i) (d.sources i) (d.legs i)
            (fun a => col (d.sourceSlots.symm ⟨i, a⟩)) E) := by
  classical
  rcases hseed with ⟨k, top, hcut, horders⟩
  have hsourceTotal : ∑ i : Fin (d.r + 1), d.sources i = 2 := by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using
      (Fintype.card_congr d.sourceSlots).symm
  have hsourceLe (i : Fin (d.r + 1)) : d.sources i ≤ 2 := by
    calc
      d.sources i ≤ ∑ j : Fin (d.r + 1), d.sources j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (d.sources j)) (Finset.mem_univ i)
      _ = 2 := hsourceTotal
  choose A hmass hread hsum using fun i : Fin (d.r + 1) =>
    horders (d.fields i) (d.sources i) (d.fields_even i) (d.fields_positive i)
      (hsourceLe i) (d.legs i) (fun a => col (d.sourceSlots.symm ⟨i, a⟩))
  refine ⟨top, A, ?_⟩
  intro i
  refine ⟨hmass i, ?_⟩
  intro E hE
  exact ⟨hread i E hE, hsum i E hE⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
