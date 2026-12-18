-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumColourEngineering
import Mathlib.Tactic

/-! # Occurrence sums of complete vacuum colours -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- For a balanced colour the complete positions can be summed in
Wick occurrence order. The coefficient of each child keeps its
original slot order, and the covariance is taken in the same
balanced order on both sides (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumColourEngineering_eq_occurrenceSum
    {d r : ℕ} (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (k : Fin (r + 1) → Fin d)
    (b : (i : Fin (r + 1)) → Fin (2 * ((k i).val + 1)) → Bool)
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (ρ c : ℝ)
    (K : (i : Fin (r + 1)) → (Fin (2 * ((k i).val + 1)) → JetLeg × Q[Γ]) → ℂ) :
    let f i := 2 * ((k i).val + 1)
    let slot := (jetKernelOneStepInputEnum f).symm
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
    let m := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (h : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role h
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = f i := by
      simp only [a, firstTreeOccurrenceRelabel, List.length_map,
        jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn]
    let K' (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      K i (y ∘ Fin.cast (hlen i).symm)
    (∑ y, hmsosSampledShell_vacuumColourEngineering Γ k b u ρ c K y) =
      (((r + 1).factorial : ℂ)⁻¹ * ((c : ℂ) / (ρ : ℂ)^2)^q) *
        ∑ z : Fin (q + q + m) → JetLeg × Q[Γ],
          ((∏ i, K' i (z ∘ (a.words i).get)) *
            ∑ H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
              renormalizedVertexBBFChannel a
                (jetKernelOneStepCovariance u (z ∘ Fin.castAdd m)) H.1.val H.2.val) := by
  classical
  intro f slot role m q h σ a hlen K'
  let X := JetLeg × Q[Γ]
  let Y := (i : Fin (r + 1)) → Fin (f i) → X
  let Z := Fin (q + q + m) → X
  let e : Y ≃ Z :=
    { toFun := fun y j => y (slot (σ j)).1 (slot (σ j)).2
      invFun := fun z i j => z (σ.symm (slot.symm ⟨i, j⟩))
      left_inv := by
        intro y
        funext i j
        have h1 := σ.apply_symm_apply (slot.symm ⟨i, j⟩)
        dsimp only
        rw [h1, slot.apply_symm_apply]
      right_inv := by
        intro z
        funext j
        dsimp only
        rw [slot.symm_apply_apply, σ.symm_apply_apply] }
  have hslot (i : Fin (r + 1)) (j : Fin (a.words i).length) :
      (a.words i).get j = σ.symm (slot.symm ⟨i, Fin.cast (hlen i) j⟩) := by
    simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
      List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    rfl
  have he (y : Y) (i : Fin (r + 1)) :
      (e y ∘ (a.words i).get) ∘ Fin.cast (hlen i).symm = y i := by
    funext j
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [hslot, Fin.cast_cast, Fin.cast_eq_self]
    have h1 := σ.apply_symm_apply (slot.symm ⟨i, j⟩)
    rw [h1, slot.apply_symm_apply]
  rw [← e.sum_comp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have h' := h
  dsimp only [role, slot, f, q] at h'
  dsimp only [hmsosSampledShell_vacuumColourEngineering]
  rw [dite_eq_left h']
  simp only [K', he]
  rfl

end TiltedIsing.Impl.Transfer
