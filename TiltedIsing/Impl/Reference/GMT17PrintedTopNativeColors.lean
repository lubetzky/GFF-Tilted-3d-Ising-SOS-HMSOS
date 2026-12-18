-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopFastColors
public import TiltedIsing.Impl.Reference.GMT17PrintedTopSelection
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowWordExpansion
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOutputOrder
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import Mathlib.Tactic

/-! # The fast color assignments in the native first-shell datum -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private noncomputable def fastComplementEquiv {s d : ℕ} (D : PlaneWickDatum s d) :
    {b // b ∈ planeInternalSlots D} ≃ {b // b ∉ Set.range D.external} := by
  classical
  have hm (b : PlaneSlot D.degree) : b ∈ planeInternalSlots D ↔ b ∉ Set.range D.external := by
    simp only [planeInternalSlots, List.mem_filter, planeSlots_mem, true_and, decide_eq_true_eq]
  exact Equiv.subtypeEquivRight hm

/-- In (6.59), p. 59, resolving the bare fast fields at a fixed tuple
of endpoints gives the native connected Wick datum for each assignment.
The outgoing bare Fourier factor may then be rotated independently
through the signed exterior permutation. -/
theorem groupedPfaffian_bareFieldAt_eq_native_colors {s d : ℕ} {degree : Fin s → ℕ}
    (C : Leg → Leg → ℂ) (site : PlaneSlot degree → Position)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (w : Fin (2 * (d + 1)) → Leg) :
    let D : PlaneWickDatum s d := ⟨degree, e, fun _ => (0, 0)⟩
    planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D)
        (fun b => bareFieldAt (site b)) =
      ∑ color : {b : PlaneSlot degree // b ∉ Set.range e} → Fin 4,
        (∏ b : {b : PlaneSlot degree // b ∉ Set.range e},
          fermiPrefactor (color b) * fermiPhase (color b) (site b.val)) *
            planeConnectedPfaffian C (planeTopColoredWickDatum site ⟨e, color⟩) w := by
  classical
  intro D
  have hn : (planeInternalSlots D).Nodup :=
    (planeSlots_nodup degree).filter _
  rw [groupedPfaffian_bareFieldAt_eq_sum_colors C Sigma.fst (planeInternalSlots D) hn site]
  let E := fastComplementEquiv D
  let Ecolor : ({b // b ∈ planeInternalSlots D} → Fin 4) ≃
      ({b : PlaneSlot degree // b ∉ Set.range e} → Fin 4) := {
    toFun := fun χ => χ ∘ E.symm
    invFun := fun χ => χ ∘ E
    left_inv := fun χ => funext fun b => congrArg χ (E.symm_apply_apply b)
    right_inv := fun χ => funext fun b => congrArg χ (E.apply_symm_apply b) }
  refine Fintype.sum_equiv Ecolor _ _ fun color => ?_
  let D' : PlaneWickDatum s d := planeTopColoredWickDatum site ⟨e, Ecolor color⟩
  have hprod : (∏ b : {b // b ∈ planeInternalSlots D},
      fermiPrefactor (color b) * fermiPhase (color b) (site b.val)) =
    ∏ b : {b : PlaneSlot degree // b ∉ Set.range e},
      fermiPrefactor (Ecolor color b) * fermiPhase (Ecolor color b) (site b.val) := by
    refine Fintype.prod_equiv E _ _ fun b => ?_
    have hc : Ecolor color (E b) = color b := congrArg color (E.symm_apply_apply b)
    rw [hc]
    rfl
  rw [hprod]
  congr 1
  calc
    _ = planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots D)
        (fun b => planeFieldAt (planeDatumLeg D' w b)) := by
      apply planeGroupedConnectedPfaffian_congr
      intro b hb
      let b' : {b // b ∈ planeInternalSlots D} := ⟨b, hb⟩
      have hleg := planeDatumLeg_internal D' w (E b')
      change planeDatumLeg D' w b = (site b, Ecolor color (E b')) at hleg
      rw [hleg, show Ecolor color (E b') = color b' from congrArg color (E.symm_apply_apply b')]
      simp [extendFast, hb, b']
    _ = _ := planeGroupedConnectedPfaffian_at C D' w

/-- At a fixed retained embedding, the first-shell fast coefficient
of (6.58)–(6.59), pp. 58–59, has the native connected weights.
The signed exterior assignments carry the phases of (6.5), pp. 46–47. -/
theorem topSelectionSymbol_eq_native_colors {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (site : PlaneSlot degree → Position)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (w : Fin (2 * (d + 1)) → Leg) :
    let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
    topSelectionSymbol (fun b => bareFieldAt (site b)) e c k =
      if (planeInternalSlots D).isEmpty then 0 else
        planeExternalSign D *
          (∑ color : {b : PlaneSlot degree // b ∉ Set.range e} → Fin 4,
            (∏ b : {b : PlaneSlot degree // b ∉ Set.range e},
              fermiPrefactor (color b) * fermiPhase (color b) (site b.val)) *
              planeConnectedPfaffian (dressedLine 0 0) (planeTopColoredWickDatum site ⟨e, color⟩) w) *
          ∑ σ : Equiv.Perm (Fin (2 * (d + 1))),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ i, fermiPrefactor (c i) * fermiPhase (c i) (site (e (σ i))) *
                positionCharacter (-k i) (site (e (σ i))) := by
  classical
  intro D
  unfold topSelectionSymbol
  dsimp only
  split_ifs
  · rfl
  · rw [groupedPfaffian_bareFieldAt_eq_native_colors (dressedLine 0 0) site e w]
    simp only [wordSymbol, Matrix.det_apply', Matrix.of_apply, Units.smul_def,
      Int.cast_smul_eq_zsmul, Function.comp_apply, fieldSymbol_bareFieldAt]
    rfl

end TiltedIsing.Impl.Reference.GMT17Printed
