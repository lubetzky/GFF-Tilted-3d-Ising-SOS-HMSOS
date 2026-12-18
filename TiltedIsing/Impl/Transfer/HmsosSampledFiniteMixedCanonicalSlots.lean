-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedSelectedFactor
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrder
import Mathlib.Tactic

/-! # Common occurrence slots for measured and canonical Wick rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The measured numbering and the canonical numbering attach the
same physical label and role to each original input slot. The equality
holds before pairing or alternating the retained words, including
when two different slots have identical labels (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_completeSelection_roles
    {X : Type*} {r : ℕ} {f e : Fin r → ℕ}
    (y : (i : Fin r) → Fin (f i) → X) (black : X → Bool)
    (S : JetKernelOneStepSelections f e) (u : JetKernelOneStepInputSlots f) :
    let words := fun i => List.ofFn (y i)
    let measured := hmsosSampledShell_completeInputSlotEquiv f y
    let fast := hmsosSampledShell_completeFastSelection f y (fun i => (S i).val)
    let color (i : Fin r) (j : Fin (f i)) := black (y i j)
    firstTreeInputSlotLabel words (measured u) = y u.1 u.2 ∧
    firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel words) fast (measured u) =
      jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (color i j))
        (jetKernelOneStepInputEnum f u) := by
  classical
  intro words measured fast color
  have hlabel : firstTreeInputSlotLabel words (measured u) = y u.1 u.2 := by
    unfold firstTreeInputSlotLabel
    have hslot : firstTreeInputSlotEnum words (measured u) =
        ⟨u.1, Fin.cast (List.length_ofFn (f := y u.1)).symm u.2⟩ := by
      simp only [words, measured, hmsosSampledShell_completeInputSlotEquiv,
        Equiv.trans_apply]
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hslot]
    simp only [words, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
  have hfast : measured u ∈ fast ↔ u.2 ∉ (S u.1).val := by
    simp only [fast, measured, hmsosSampledShell_completeFastSelection, Finset.mem_compl,
      Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_sigma, Finset.mem_univ, true_and]
  refine ⟨hlabel, ?_⟩
  unfold firstTreeChoiceRole jetKernelOneStepInputRole
  dsimp only
  rw [Equiv.symm_apply_apply]
  simp only [Function.comp_apply, hlabel, hfast]
  by_cases h : u.2 ∈ (S u.1).val
  · simp [h]
  · cases hb : black (y u.1 u.2) <;>
      simp [h, hb, color, jetKernelOneStepColorRepresentative]

/-- Each of the three canonical role fibres has exactly the measured
cardinality. In particular the same retained subsets determine the
zero-degree condition and the positive-degree output length
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_completeSelection_roleCount
    {X : Type*} {r : ℕ} {f e : Fin r → ℕ}
    (y : (i : Fin r) → Fin (f i) → X) (black : X → Bool)
    (S : JetKernelOneStepSelections f e) (role : FirstTreeFieldRole) :
    let words := fun i => List.ofFn (y i)
    let fast := hmsosSampledShell_completeFastSelection f y (fun i => (S i).val)
    let color (i : Fin r) (j : Fin (f i)) := black (y i j)
    firstTreeRoleCount (firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel words) fast) role =
      firstTreeRoleCount (jetKernelOneStepInputRole S
        (fun i j => jetKernelOneStepColorRepresentative (color i j))) role := by
  intro words fast color
  let M := firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel words) fast
  let C := jetKernelOneStepInputRole S
    (fun i j => jetKernelOneStepColorRepresentative (color i j))
  let E := (hmsosSampledShell_completeInputSlotEquiv f y).symm.trans (jetKernelOneStepInputEnum f)
  have h (i) : M i = C (E i) := by
    let u := (hmsosSampledShell_completeInputSlotEquiv f y).symm i
    have hs : hmsosSampledShell_completeInputSlotEquiv f y u = i := Equiv.apply_symm_apply _ _
    simpa only [M, C, E, Equiv.trans_apply, words, fast, color, hs, u] using
      (hmsosSampledShell_completeSelection_roles y black S u).2
  exact Fintype.card_congr (E.subtypeEquiv (fun i => by
    change M i = role ↔ C (E i) = role
    rw [h i]))

set_option backward.isDefEq.respectTransparency false in
/-- The measured and canonical slot enumerations give the same ordered
vertex insertion for arbitrary vectors assigned to original slots.
In particular this preserves the exterior signs with distinct
occurrence variables, even if sites repeat (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_completeSelection_insertion
    {X Y : Type*} [AddCommGroup Y] [Module ℂ Y] {r : ℕ} {f : Fin r → ℕ}
    (y : (i : Fin r) → Fin (f i) → X) (v : JetKernelOneStepInputSlots f → Y) (i : Fin r) :
    let words := fun i => List.ofFn (y i)
    let measured := hmsosSampledShell_completeInputSlotEquiv f y
    let canonical := jetKernelOneStepInputEnum f
    (firstTreeInputWordFamily words).insertion (v ∘ measured.symm) i =
      (jetKernelOneStepInputFamily f).insertion (v ∘ canonical.symm) i := by
  intro words measured canonical
  simp only [GaussianOccurrenceFamily.insertion, firstTreeInputWordFamily, firstTreeInputSlotWord,
    jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.map_ofFn, Function.comp_apply]
  apply congrArg List.prod
  rw [List.ofFn_congr (List.length_ofFn (f := y i))]
  apply congrArg List.ofFn
  funext j
  have hslot : (firstTreeInputSlotEnum words).symm
      ⟨i, Fin.cast (List.length_ofFn (f := y i)).symm j⟩ = measured ⟨i, j⟩ := rfl
  simp only [Function.comp_apply, canonical, hslot, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
/-- One measured balanced selected polynomial equals its canonical
choice polynomial with the same occurrence variables and covariance.
The retained variables may be numbered by occurrence so the comparison
does not identify different slots that have the same physical label
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_completeSelection_polynomial_eq
    {X : Type*} {r n d : ℕ} {f e : Fin (r + 1) → ℕ}
    (y : (i : Fin (r + 1)) → Fin (f i) → X) (black : X → Bool)
    (S : JetKernelOneStepSelections f e) (hEven : ∀ i, Even (f i))
    (C : Matrix (Fin n) (Fin n) ℂ)
    (b w : JetKernelOneStepInputSlots f → Fin n)
    (v : JetKernelOneStepInputSlots f → GeneratorSpace d) :
    let words := fun i => List.ofFn (y i)
    let measured := hmsosSampledShell_completeInputSlotEquiv f y
    let canonical := jetKernelOneStepInputEnum f
    let fast := hmsosSampledShell_completeFastSelection f y (fun i => (S i).val)
    let M := firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel words) fast
    let P := jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (black (y i j)))
    ∀ (hM : firstTreeRoleCount M .fastWhite = firstTreeRoleCount M .fastBlack)
      (hP : firstTreeRoleCount P .fastWhite = firstTreeRoleCount P .fastBlack),
    finiteVolumeBBFChoicePolynomial C (firstTreeInputWordFamily words) M hM
      (b ∘ measured.symm) (w ∘ measured.symm) (v ∘ measured.symm) =
    finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) P hP
      (b ∘ canonical.symm) (w ∘ canonical.symm) (v ∘ canonical.symm) := by
  intro words measured canonical fast M P hM hP
  have heM : ∀ i, Even ((firstTreeInputWordFamily words).words i).length := by
    apply firstTreeInputWordFamily_even
    simpa only [words, List.length_ofFn] using hEven
  have heP : ∀ i, Even ((jetKernelOneStepInputFamily f).words i).length := by
    simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn]
      using hEven
  rw [finiteVolumeBBFChoicePolynomial_eq_cumulant C (firstTreeInputWordFamily words) heM,
    finiteVolumeBBFChoicePolynomial_eq_cumulant C (jetKernelOneStepInputFamily f) heP]
  let V (u : JetKernelOneStepInputSlots f) : GeneratorSpace n × GeneratorSpace d :=
    firstTreeRoleVectors P (b ∘ canonical.symm) (w ∘ canonical.symm)
      (v ∘ canonical.symm) (canonical u)
  have hV₁ : firstTreeRoleVectors M (b ∘ measured.symm) (w ∘ measured.symm)
      (v ∘ measured.symm) = V ∘ measured.symm := by
    funext i
    obtain ⟨u, rfl⟩ := measured.surjective i
    have hrole : M (measured u) = P (canonical u) :=
      (hmsosSampledShell_completeSelection_roles y black S u).2
    simp only [V, firstTreeRoleVectors, Function.comp_apply, Equiv.symm_apply_apply, hrole]
  have hV₂ : firstTreeRoleVectors P (b ∘ canonical.symm) (w ∘ canonical.symm)
      (v ∘ canonical.symm) = V ∘ canonical.symm := by
    funext i
    simp only [V, Function.comp_apply, Equiv.apply_symm_apply]
  rw [hV₁, hV₂]
  congr 1
  exact funext (hmsosSampledShell_completeSelection_insertion y V)

private theorem sampledMixed_externalSlot_eq_fibre
    {n : ℕ} (role : Fin n → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (i : Fin (firstTreeRoleCount role .external)) :
    firstTreeRoleExternalSlot role h i = (firstTreeRoleFibreEnum role .external rfl i).val := by
  simp [firstTreeRoleExternalSlot, firstTreeBalancedRoleEnum, firstTreeRoleSumEquiv,
    Equiv.sigmaFiberEquiv]

set_option backward.isDefEq.respectTransparency false in
/-- The retained slots of a measured selection and of its canonical
colour datum are ordered enumerations of the same occurrences. This
map aligns their output coordinates before applying the exterior
permutation sign (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_completeSelection_externalEquiv
    {X : Type*} {r : ℕ} {f e : Fin r → ℕ}
    (y : (i : Fin r) → Fin (f i) → X) (black : X → Bool)
    (S : JetKernelOneStepSelections f e) :
    let words := fun i => List.ofFn (y i)
    let measured := hmsosSampledShell_completeInputSlotEquiv f y
    let canonical := jetKernelOneStepInputEnum f
    let E := measured.symm.trans canonical
    let fast := hmsosSampledShell_completeFastSelection f y (fun i => (S i).val)
    let M := firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel words) fast
    let P := jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (black (y i j)))
    ∀ (hM : firstTreeRoleCount M .fastWhite = firstTreeRoleCount M .fastBlack)
      (hP : firstTreeRoleCount P .fastWhite = firstTreeRoleCount P .fastBlack),
      ∃ out : Fin (firstTreeRoleCount P .external) ≃ Fin (firstTreeRoleCount M .external),
        ∀ i, E (firstTreeRoleExternalSlot M hM (out i)) = firstTreeRoleExternalSlot P hP i := by
  intro words measured canonical E fast M P hM hP
  have h (i) : M i = P (E i) := by
    obtain ⟨u, rfl⟩ := measured.surjective i
    have hr : M (measured u) = P (canonical u) :=
      (hmsosSampledShell_completeSelection_roles y black S u).2
    simpa only [E, Equiv.trans_apply, Equiv.symm_apply_apply] using hr
  let F : {i // M i = .external} ≃ {i // P i = .external} :=
    E.subtypeEquiv (fun i => by rw [h i])
  let Mext := firstTreeRoleFibreEnum M .external rfl
  let Pext := firstTreeRoleFibreEnum P .external rfl
  let out := Pext.trans (F.symm.trans Mext.symm)
  refine ⟨out, fun i => ?_⟩
  rw [sampledMixed_externalSlot_eq_fibre, sampledMixed_externalSlot_eq_fibre]
  change E ((Mext (out i)).val) = (Pext i).val
  have hF (p : {i // M i = .external}) : E p.val = (F p).val := rfl
  rw [hF]
  simp only [out, Equiv.trans_apply, Equiv.apply_symm_apply]

end TiltedIsing.Impl.Transfer

end
