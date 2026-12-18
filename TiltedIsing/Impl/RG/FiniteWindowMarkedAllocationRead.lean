-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedLogAllocations
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAllocatedTransfer
import Mathlib.Data.List.Sort

public section

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem markedAllocationSlot_owner {m k : ℕ} (a : Fin m → Fin k) (i : Fin k)
    (j : Fin (finiteWindowAllocationDegree a i)) :
    a ((finiteWindowAllocationSlots a).symm ⟨i,j⟩) = i :=
  (Fintype.orderIsoFinOfCardEq {l : Fin m // a l = i} rfl j).property

/-- The ordered derivative list from the logarithmic product rule coincides with the
slot restriction in the physical transfer word. -/
theorem packet9AllocatedDirections_eq_ordered {X : Type*} {m k : ℕ}
    (a : Fin m → Fin k) (v : Fin m → X) (i : Fin k) :
    hmsosSampledShell_allocatedDirections a v i =
      List.ofFn (fun j : Fin (finiteWindowAllocationDegree a i) =>
        v ((finiteWindowAllocationSlots a).symm ⟨i,j⟩)) := by
  let slot (j : Fin (finiteWindowAllocationDegree a i)) :=
    (finiteWindowAllocationSlots a).symm ⟨i,j⟩
  let L := (List.finRange m).filter (fun j => decide (a j = i))
  have hLeft : hmsosSampledShell_allocatedDirections a v i = L.map v := by
    dsimp only [L, hmsosSampledShell_allocatedDirections]
    rw [List.ofFn_eq_map, List.filterMap_map, ← List.filterMap_eq_filter, List.map_filterMap]
    apply congrArg (fun f => (List.finRange m).filterMap f)
    funext j
    by_cases hj : a j = i <;> simp [Option.guard, hj]
  have hOrder : (List.ofFn slot).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr (finiteWindowAllocationSlots_strictMono a i)
  have hRange : (List.finRange m).Pairwise (· < ·) := by
    rw [show List.finRange m = List.ofFn id from rfl]
    exact List.pairwise_ofFn.mpr fun _ _ h => h
  have hL : L.Pairwise (· < ·) := hRange.filter _
  have hMem (j : Fin m) : j ∈ List.ofFn slot ↔ j ∈ L := by
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨u, rfl⟩
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _, ?_⟩
      exact decide_eq_true (markedAllocationSlot_owner a i u)
    · intro hj
      have hji : a j = i := by simpa [L] using hj
      cases ht : (finiteWindowAllocationSlots a) j with
      | mk u hu =>
        have hSlot : (finiteWindowAllocationSlots a).symm ⟨u,hu⟩ = j := by
          rw [← ht, Equiv.symm_apply_apply]
        have hOwn : a j = u := hSlot ▸ markedAllocationSlot_owner a u hu
        cases hOwn.symm.trans hji
        exact ⟨hu, hSlot⟩
  have hEq : List.ofFn slot = L :=
    (List.perm_ext_iff_of_nodup (hOrder.imp fun h => ne_of_lt h)
      (hL.imp fun h => ne_of_lt h)).mpr hMem |>.eq_of_pairwise' hOrder hL
  rw [hLeft, ← hEq, List.map_ofFn]
  rfl

/-- Sector jets on the same ordered source labels as the product rule give the masked
transfer read for each vertex of an arbitrary allocation. -/
theorem packet9AllocatedTransfer_hasSum_of_sectorJets
    (w : Window) (j : ℕ) {m k : ℕ} (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (X : (Fin m → ℂ) → Alg (irDim (packet7InitialRadius w.D) w.L)) :
    let c := packet7InitialRadius w.D
    let Q := nativeReceivingLowModeProjection c w.L j
    let b := basis (irDim c w.L)
    (∀ (n : ℕ) (σ : Fin n → Fin m), StrictMono σ → ∀ u,
      HasSum (fun p : SelectedScalarInputWord => b.coord u (Q
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          (q ∘ σ) (U p.1.val n p.2 (col ∘ σ)))))
        (iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0
          (fun t => Pi.single (σ t) 1))) →
    ∀ (a : Fin m → Fin k) (i : Fin k) u,
      let v (l : Fin m) : Fin m → ℂ := Pi.single l 1
      let L := hmsosSampledShell_allocatedDirections a v i
      HasSum (fun p : SelectedScalarInputWord =>
        b.coord u (Q (finiteWindowAllocatedTransferWord w U col q a i p)))
        (iteratedFDeriv ℂ L.length (fun t => b.coord u (Q (X t))) 0 L.get) := by
  intro c Q b hRead a i u v L
  let slot (l : Fin (finiteWindowAllocationDegree a i)) :=
    (finiteWindowAllocationSlots a).symm ⟨i,l⟩
  let dirs (l : Fin (finiteWindowAllocationDegree a i)) := v (slot l)
  have hEval (n : ℕ) (e : Fin n → Fin m → ℂ) (d : List (Fin m → ℂ))
      (hlen : d.length = n) (hd : ∀ l, d.get l = e (Fin.cast hlen l)) :
      iteratedFDeriv ℂ d.length (fun t => b.coord u (Q (X t))) 0 d.get =
        iteratedFDeriv ℂ n (fun t => b.coord u (Q (X t))) 0 e := by
    subst n
    exact congrArg (iteratedFDeriv ℂ d.length (fun t => b.coord u (Q (X t))) 0) (funext hd)
  rw [show L = List.ofFn dirs from packet9AllocatedDirections_eq_ordered a v i,
    hEval _ dirs _ List.length_ofFn (List.get_ofFn dirs)]
  exact hRead _ slot (finiteWindowAllocationSlots_strictMono a i) u

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
