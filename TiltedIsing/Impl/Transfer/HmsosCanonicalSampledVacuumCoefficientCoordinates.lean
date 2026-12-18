-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumRetainedIndex
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumColourEngineering
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumColourEngineering
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumRetainedIndex
import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry

/-! # Complete child slots of the field-free Wick word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- The complete child slots and the canonical occurrence word have
the same entries, with each vertex read in its original slot order. -/
@[expose] noncomputable def hmsosSampledShell_vacuumOccurrenceWords
    {r : ℕ} (t : SourceRGVacuumColorDatum r) (A : Type*) :
    ((i : Fin r) → Fin (t.degree i + 2) → A) ≃
      (let role := jetKernelOneStepInputRole t.selection
        (fun i j => jetKernelOneStepColorRepresentative (t.color i j))
      let q := firstTreeRoleCount role .fastBlack
      let n := firstTreeRoleCount role .external
      Fin (q + q + n) → A) :=
  (Equiv.piCongrRight (fun i => Equiv.arrowCongr (finCongr (t.length i)).symm (Equiv.refl A))).trans
    ((Equiv.piCurry (fun _ _ => A)).symm.trans (t.family.wordSlotsEquiv.arrowCongr (Equiv.refl A)))

/-- A complete word recovers each original child slot. -/
theorem hmsosSampledShell_vacuumOccurrenceWords_child
    {r : ℕ} (t : SourceRGVacuumColorDatum r) {A : Type*}
    (b : (i : Fin r) → Fin (t.degree i + 2) → A)
    (i : Fin r) (j : Fin (t.family.words i).length) :
    hmsosSampledShell_vacuumOccurrenceWords t A b ((t.family.words i).get j) =
      b i (Fin.cast (t.length i) j) := by
  let E := hmsosSampledShell_vacuumOccurrenceWords t A
  have h : E.symm (E b) i (Fin.cast (t.length i) j) = E b ((t.family.words i).get j) := by
    unfold E hmsosSampledShell_vacuumOccurrenceWords
    rfl
  rw [E.symm_apply_apply] at h
  exact h.symm

/-- The measured numbering determines the native degrees and colours
on the field-free family. -/
@[expose] def hmsosSampledShell_vacuumRetainedDatum
    {r d : ℕ} (hr : 0 < r) (p : HmsosSampledShellVacuumRetainedIndex d r) :
    SourceRGVacuumColorDatum r :=
  { arity_pos := hr
    degree := fun i => (hmsosSampledShell_completeDegreeEquiv d (p.1 i)).val
    retained := fun _ => 0
    selection := hmsosSampledShell_vacuumSelection _
    color := p.2.val
    balanced := p.2.property
    vacuum := by rw [jetKernelOneStepInputRole_external_count]; simp
    even := fun i => ((hmsosSampledShell_completeDegreeEquiv d (p.1 i)).property).1 }

/-- The numbering and colour in the retained equivalence are precisely
those used by the measured table. -/
theorem hmsosSampledShell_vacuumRetainedIndexEquiv_data
    {r d : ℕ} (hr : 0 < r) (p : HmsosSampledShellVacuumRetainedIndex d r) :
    (hmsosSampledShell_vacuumRetainedIndexEquiv hr d p).val =
      hmsosSampledShell_vacuumRetainedDatum hr p := by
  simp only [hmsosSampledShell_vacuumRetainedIndexEquiv, sampledVacuum_colourFibreEquiv,
    Equiv.trans_apply, Equiv.coe_fn_mk, hmsosSampledShell_vacuumRetainedDatum]
  rfl

/-- The role enumeration of the measured complete word is the one
used in the native family, including the order of both fast blocks. -/
theorem hmsosSampledShell_vacuumOccurrenceWords_eq_selectedLabels
    {r : ℕ} (t : SourceRGVacuumColorDatum r) {A : Type*}
    (y : (i : Fin r) → Fin (t.degree i + 2) → A) :
    let F (i : Fin r) := t.degree i + 2
    let role := jetKernelOneStepInputRole t.selection
      (fun i j => jetKernelOneStepColorRepresentative (t.color i j))
    let σ := firstTreeBalancedRoleEnum role t.balanced
    hmsosSampledShell_vacuumOccurrenceWords t A y = fun k =>
      let u := (jetKernelOneStepInputEnum F).symm (σ k)
      y u.1 u.2 := by
  intro F role σ
  let E := hmsosSampledShell_vacuumOccurrenceWords t A
  let z (k : Fin (_ + _ + _)) :=
    let u := (jetKernelOneStepInputEnum F).symm (σ k)
    y u.1 u.2
  have hz : E.symm z = y := by
    funext i j
    let slot := Fin.cast (t.length i).symm j
    have hj : (t.family.words i).get slot = σ.symm (jetKernelOneStepInputEnum F ⟨i, j⟩) := by
      let f (k : Fin (F i)) := jetKernelOneStepInputEnum F ⟨i, k⟩
      have hs : j.val < (List.map σ.symm (List.ofFn f)).length := by
        rw [List.length_map, List.length_ofFn]
        exact j.isLt
      change (List.map σ.symm (List.ofFn f))[j.val]'hs = _
      simp only [List.getElem_map, List.getElem_ofFn, f]
      exact Eq.refl _
    change z ((t.family.words i).get slot) = y i j
    rw [hj]
    dsimp only [z]
    rw [σ.apply_symm_apply, (jetKernelOneStepInputEnum F).symm_apply_apply]
  exact (congrArg E hz).symm.trans (E.apply_symm_apply z)

/-- The colour tests on the table are exactly the native word masks. -/
theorem hmsosSampledShell_vacuumOccurrenceWords_mask
    {r : ℕ} (t : SourceRGVacuumColorDatum r) {A : Type*}
    (y : (i : Fin r) → Fin (t.degree i + 2) → JetLeg × A) :
    (∀ i j, decide ((y i j).1.1.val % 2 = 0) = t.color i j) ↔
      ∀ i, t.mask i (fun l => (hmsosSampledShell_vacuumOccurrenceWords t (JetLeg × A) y ((t.family.words i).get l)).1) := by
  constructor
  · intro hm i l
    dsimp only
    rw [hmsosSampledShell_vacuumOccurrenceWords_child]
    rw [← hm i (Fin.cast (t.length i) l)]
    simp only [decide_eq_true_eq]
  · intro hm i j
    have h := hm i (Fin.cast (t.length i).symm j)
    dsimp only at h
    rw [hmsosSampledShell_vacuumOccurrenceWords_child, Fin.cast_cast, Fin.cast_eq_self] at h
    cases hb : t.color i j with
    | false => exact decide_eq_false (fun hz => Bool.false_ne_true (hb ▸ h.mp hz))
    | true => exact decide_eq_true (h.mpr hb)

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The measured slot-colour row uses the native occurrence covariance
and its signed histories. Only the original child-colour mask remains. -/
theorem hmsosSampledShell_vacuumColourEngineering_eq_native
    {r d : ℕ} (Γ : AddSubgroup (ℤ × ℤ)) (p : HmsosSampledShellVacuumRetainedIndex d (r + 1))
    (u : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (ρ c : ℝ)
    (K : (i : Fin (r + 1)) → (Fin (2 * ((p.1 i).val + 1)) → JetLeg × Q[Γ]) → ℂ)
    (y : (i : Fin (r + 1)) → Fin (2 * ((p.1 i).val + 1)) → JetLeg × Q[Γ]) :
    let t := hmsosSampledShell_vacuumRetainedDatum (Nat.succ_pos r) p
    let role := jetKernelOneStepInputRole t.selection
      (fun i j => jetKernelOneStepColorRepresentative (t.color i j))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let z := hmsosSampledShell_vacuumOccurrenceWords t (JetLeg × Q[Γ]) y
    let C := jetKernelOneStepCovariance u (z ∘ Fin.castAdd n)
    hmsosSampledShell_vacuumColourEngineering Γ p.1 p.2.val u ρ c K y =
      (((r + 1).factorial : ℂ)⁻¹ * ((c : ℂ) / (ρ : ℂ) ^ 2)^q) *
        ((∏ i, K i (y i)) *
          ∑ h : JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex,
            renormalizedVertexBBFChannel t.family C h.1.val h.2.val) := by
  intro t role q n z C
  let f := fun i => (hmsosSampledShell_completeDegreeEquiv d (p.1 i)).val
  have hr := hmsosSampledShell_vacuumInputRole_eq_choice f p.2.val
  have hbal : firstTreeRoleCount role .fastWhite = q := t.balanced
  have hRole : (firstTreeChoiceRole (fun j =>
      let slot := (jetKernelOneStepInputEnum (fun i => 2 * ((p.1 i).val + 1))).symm j
      p.2.val slot.1 slot.2) Finset.univ) = role := hr.symm
  unfold hmsosSampledShell_vacuumColourEngineering
  dsimp only
  dsimp only [q, n, role, t, hmsosSampledShell_vacuumRetainedDatum, f, hmsosSampledShell_completeDegreeEquiv, Equiv.coe_fn_mk] at hRole hbal ⊢
  rw [hRole]
  split
  next h =>
    have hZ := hmsosSampledShell_vacuumOccurrenceWords_eq_selectedLabels t y
    change z = _ at hZ
    have hC := congrArg (fun word => jetKernelOneStepCovariance u (word ∘ Fin.castAdd n)) hZ
    change C = _ at hC
    rw [hC]
    rfl
  next hn =>
    exact False.elim (hn hbal)

/-- On a compatible vacuum table the two canonical fast blocks have
the parities required by the field-free covariance. -/
theorem hmsosSampledShell_vacuumOccurrenceWords_fastParity
    {r d : ℕ} (p : HmsosSampledShellVacuumRetainedIndex d (r + 1)) {A : Type}
    (y : (i : Fin (r + 1)) → Fin (2 * ((p.1 i).val + 1)) → JetLeg × A)
    (hy : ∀ i l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l) :
    let t := hmsosSampledShell_vacuumRetainedDatum (Nat.succ_pos r) p
    let role := jetKernelOneStepInputRole t.selection
      (fun i j => jetKernelOneStepColorRepresentative (t.color i j))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let z := hmsosSampledShell_vacuumOccurrenceWords t (JetLeg × A) y
    (∀ i : Fin q, (z (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0) ∧
      (∀ i : Fin q, (z (Fin.castAdd n (Fin.natAdd q i))).1.1.val % 2 = 1) := by
  intro t role q n z
  let f (i : Fin (r + 1)) := 2 * (p.1 i).val
  let slot := (jetKernelOneStepInputEnum (fun i => f i + 2)).symm
  let colour j := p.2.val (slot j).1 (slot j).2
  let coord j := y (slot j).1 (slot j).2
  have hrole : firstTreeChoiceRole colour Finset.univ = role :=
    (hmsosSampledShell_vacuumInputRole_eq_choice f p.2.val).symm
  have h := sampledVacuum_colour_pairRoles coord colour
    (fun j => hy (slot j).1 (slot j).2)
  have hp := hmsosSampledShell_vacuumOccurrenceWords_eq_selectedLabels t y
  have hZ : z = coord ∘ firstTreeBalancedRoleEnum role t.balanced := hp
  rw [hZ]
  have hTransport (R : Fin (Fintype.card (JetKernelOneStepInputSlots (fun i => f i + 2))) →
      FirstTreeFieldRole) (hR : R = firstTreeChoiceRole colour Finset.univ)
      (hb : firstTreeRoleCount R .fastWhite = firstTreeRoleCount R .fastBlack) :
      let a := firstTreeRoleCount R .fastBlack
      let b := firstTreeRoleCount R .external
      let σ := firstTreeBalancedRoleEnum R hb
      (∀ i : Fin a, (coord (σ (Fin.castAdd b (Fin.castAdd a i)))).1.1.val % 2 = 0) ∧
        (∀ i : Fin a, (coord (σ (Fin.castAdd b (Fin.natAdd a i)))).1.1.val % 2 = 1) := by
    subst R
    exact h hb
  exact hTransport role hrole.symm t.balanced

end TiltedIsing.Impl.Transfer

end
