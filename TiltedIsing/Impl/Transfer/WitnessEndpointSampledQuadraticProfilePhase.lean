-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # The marked lift phase in original word order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The lift phase of a colour sector is the product
of phases in the original marked word. The occurrence enumeration can
change with the retained selection and colour profile without changing
this factor. Only the displacements of the marked slots enter it. -/
theorem witnessEndpoint_sampledQuadraticPhase_eq_markedWord
    {m k : ℕ} (g : Fin m → ℕ) (e : Fin k ≃ JetKernelOneStepInputSlots g)
    (root : Fin m) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (label : (i : Fin m) → Fin (g i) → JetLeg)
    (lift : Fin (g root) → ℤ × ℤ) :
    let jump (u : Fin k) :=
      if h : (e u).1 = root then lift (Fin.cast (congrArg g h) (e u).2) else 0
    let phase (L : JetLeg) (x : ℤ × ℤ) :=
      if L.1.val % 2 = 0 then (τ (infraredLabelFlavor L.1) x)⁻¹ else τ (infraredLabelFlavor L.1) x
    (∏ u, phase (label (e u).1 (e u).2) (jump u)) = ∏ j, phase (label root j) (lift j) := by
  intro jump phase
  let F (i : Fin m) (j : Fin (g i)) :=
    if h : i = root then phase (label i j) (lift (Fin.cast (congrArg g h) j)) else 1
  have hzero (L : JetLeg) : phase L 0 = 1 := by
    simp [phase]
  calc
    _ = ∏ u : Fin k, F (e u).1 (e u).2 := by
      apply Finset.prod_congr rfl
      intro u _
      by_cases hu : (e u).1 = root
      · simp only [jump, F, dite_eq_left hu]
      · simp only [jump, F, dite_eq_right hu, hzero]
    _ = ∏ v : JetKernelOneStepInputSlots g, F v.1 v.2 := e.prod_comp (fun v : JetKernelOneStepInputSlots g => F v.1 v.2)
    _ = ∏ i, ∏ j, F i j := Fintype.prod_sigma _
    _ = _ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ∏ j, F i j) (Finset.mem_univ root)]
      have hrest : (∏ i ∈ Finset.univ.erase root, ∏ j, F i j) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        simp only [F, dite_eq_right (Finset.ne_of_mem_erase hi), Finset.prod_const_one]
      rw [hrest, mul_one]
      simp only [F, dite_eq_left rfl, Fin.cast_eq_self]

end TiltedIsing.Impl.Transfer
