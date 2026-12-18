-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCanonicalSlots
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumCompleteWords
import Mathlib.Tactic

/-! # Fixed-colour occurrence numbering of the measured vacuum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- With the degrees and input colours fixed, the measured vacuum uses
one canonical complete Wick family for every position assignment. The
transport keeps each slot's physical label and sign, including when
multiple occurrences occupy the same position (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumWord_eq_canonicalColours
    {X : Type*} {r n d : ℕ} {f : Fin (r + 1) → ℕ}
    (y : (i : Fin (r + 1)) → Fin (f i) → X) (black : X → Bool)
    (colour : (i : Fin (r + 1)) → Fin (f i) → Bool)
    (hColour : ∀ i j, black (y i j) = colour i j)
    (hEven : ∀ i, Even (f i))
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : X → Fin n) :
    let words := fun i => List.ofFn (y i)
    let label := firstTreeInputSlotLabel words
    let slot := (jetKernelOneStepInputEnum f).symm
    let role := firstTreeChoiceRole (fun j => colour (slot j).1 (slot j).2) Finset.univ
    let a := jetKernelOneStepInputFamily f
    let ell j := y (slot j).1 (slot j).2
    let m := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    grassmannScalarPart d (finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words)
      (black ∘ label) (b ∘ label) (w ∘ label) (fun _ => 0)) =
      if h : firstTreeRoleCount role .fastWhite = q then
        let σ := firstTreeBalancedRoleEnum role h
        let B (i : Fin q) := b (ell (σ (Fin.castAdd m (Fin.castAdd q i))))
        let W (i : Fin q) := w (ell (σ (Fin.castAdd m (Fin.natAdd q i))))
        renormalizedVertexCumulant (firstTreeOccurrenceRelabel a σ) (C.submatrix B W)
      else 0 := by
  intro words label slot role a ell m q
  let e := hmsosSampledShell_completeInputSlotEquiv f y
  let setEmpty : JetKernelOneStepSelections f (fun _ => 0) := fun _ => ⟨∅, Finset.card_empty⟩
  let vectors (u : JetKernelOneStepInputSlots f) : GeneratorSpace n × GeneratorSpace d :=
    (if colour u.1 u.2 then blackVector (b (y u.1 u.2)) else whiteVector (w (y u.1 u.2)), 0)
  have hLabel (u : JetKernelOneStepInputSlots f) : label (e u) = y u.1 u.2 :=
    (hmsosSampledShell_completeSelection_roles y black setEmpty u).1
  have hMeasured : firstTreeOriginalFastVectors (black ∘ label) (b ∘ label) (w ∘ label) +
      (fun _ => ((0 : GeneratorSpace n), (0 : GeneratorSpace d))) = vectors ∘ e.symm := by
    funext j
    obtain ⟨u, rfl⟩ := e.surjective j
    calc
      _ = vectors u := by
        simp only [firstTreeOriginalFastVectors, Pi.add_apply, Prod.mk_add_mk, add_zero,
          Function.comp_apply, vectors, hLabel, hColour]
      _ = (vectors ∘ e.symm) (e u) := congrArg vectors (e.symm_apply_apply u).symm
  let color j := colour (slot j).1 (slot j).2
  have hCanonical : firstTreeOriginalFastVectors color (b ∘ ell) (w ∘ ell) +
      (fun _ => ((0 : GeneratorSpace n), (0 : GeneratorSpace d))) = vectors ∘ slot := by
    funext j
    simp only [firstTreeOriginalFastVectors, Pi.add_apply, Prod.mk_add_mk, add_zero,
      Function.comp_apply, vectors, color, ell]
  have hevenM : ∀ i, Even ((firstTreeInputWordFamily words).words i).length :=
    firstTreeInputWordFamily_even words (fun i => (List.length_ofFn (f := y i)).symm ▸ hEven i)
  have hevenC : ∀ i, Even (a.words i).length := by
    simpa only [a, jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn] using hEven
  have hPoly : finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words)
      (black ∘ label) (b ∘ label) (w ∘ label) (fun _ => (0 : GeneratorSpace d)) =
      finiteVolumeBBFWordPolynomial C a color (b ∘ ell) (w ∘ ell) (fun _ => (0 : GeneratorSpace d)) := by
    rw [finiteVolumeBBFWordPolynomial_eq_cumulant C _ hevenM,
      finiteVolumeBBFWordPolynomial_eq_cumulant C _ hevenC, hMeasured, hCanonical]
    congr 1
    exact funext (hmsosSampledShell_completeSelection_insertion y vectors)
  rw [hPoly]
  exact witnessLastMode_wordVacuum_eq_fullSelection C a hevenC color
    (b ∘ ell) (w ∘ ell) (fun _ => (0 : GeneratorSpace d))

end TiltedIsing.Impl.Transfer
