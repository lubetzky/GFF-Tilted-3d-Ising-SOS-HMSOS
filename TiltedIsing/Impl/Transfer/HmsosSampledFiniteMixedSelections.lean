-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedInputWords
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAssembledLog
import Mathlib.Tactic

/-! # Measured mixed Wick selections in the canonical colour fibres -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The numbered input slots of the measured complete words correspond
to vertex and in-word position with the original order preserved. -/
@[expose] noncomputable def hmsosSampledShell_completeInputSlotEquiv
    {X : Type*} {r : ℕ} (f : Fin r → ℕ) (y : (i : Fin r) → Fin (f i) → X) :
    (Σ i : Fin r, Fin (f i)) ≃ Fin (Fintype.card (FirstTreeInputSlot (fun i => List.ofFn (y i)))) :=
  (Equiv.sigmaCongrRight (fun i => finCongr (List.length_ofFn (f := y i)).symm)).trans
    (firstTreeInputSlotEnum (fun i => List.ofFn (y i))).symm

/-- A canonical retained choice determines the measured set of fast
occurrences by taking the complement in the numbered slot order. -/
@[expose] noncomputable def hmsosSampledShell_completeFastSelection
    {X : Type*} {r : ℕ} (f : Fin r → ℕ) (y : (i : Fin r) → Fin (f i) → X)
    (S : (i : Fin r) → Finset (Fin (f i))) :
    Finset (Fin (Fintype.card (FirstTreeInputSlot (fun i => List.ofFn (y i))))) := by
  classical
  exact ((Finset.univ.sigma S).map (hmsosSampledShell_completeInputSlotEquiv f y).toEmbedding)ᶜ

set_option backward.isDefEq.respectTransparency false in
/-- Reindex measured complete-word sums into original degrees, retained
choices, and actual colour fibres. The marked-child Boolean is carried
unchanged and there is exactly one copy of every assignment
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sum_completeMixedSelections
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d r : ℕ)
    {R : Type*} [AddCommMonoid R]
    (term : (p : Fin r → Bool × HmsosSampledShellAbsoluteWord Γ d) →
      Finset (Fin (Fintype.card (FirstTreeInputSlot (fun i => List.ofFn (p i).2.2)))) → R) :
    let F (k : Fin r → Fin d) (i : Fin r) := 2 * ((k i).val + 1)
    let p (m : Fin r → Bool) (k : Fin r → Fin d) (y : (i : Fin r) → Fin (F k i) → JetLeg × Q[Γ])
        (i : Fin r) : Bool × HmsosSampledShellAbsoluteWord Γ d := (m i, ⟨k i, y i⟩)
    (∑ a, ∑ S, term a S) =
      ∑ m : Fin r → Bool, ∑ k : Fin r → Fin d,
        ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (F k i + 1))},
          ∑ S : JetKernelOneStepSelections (F k) e.val,
            ∑ c : (i : Fin r) → Fin (F k i) → Bool,
              ∑ y : {y : (i : Fin r) → Fin (F k i) → JetLeg × Q[Γ] //
                  (fun i j => decide ((y i j).1.1.val % 2 = 0)) = c},
                term (p m k y.val)
                  (hmsosSampledShell_completeFastSelection (F k) y.val (fun i => (S i).val)) := by
  classical
  intro F p
  let e : (Fin r → Bool × HmsosSampledShellAbsoluteWord Γ d) ≃
      (Fin r → Bool) × (Σ k : Fin r → Fin d, (i : Fin r) → Fin (F k i) → JetLeg × Q[Γ]) :=
    { toFun := fun a => (fun i => (a i).1, ⟨fun i => (a i).2.1, fun i => (a i).2.2⟩)
      invFun := fun a => p a.1 a.2.1 a.2.2
      left_inv := fun a => funext fun i => by
        change ((a i).1, ⟨(a i).2.1, (a i).2.2⟩) = a i
        cases a i with | mk b q => cases q; rfl
      right_inv := fun ⟨m, k, y⟩ => rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro k _
  let Y := (i : Fin r) → Fin (F k i) → JetLeg × Q[Γ]
  change (∑ y : Y, ∑ S, term (p m k y) S) = _
  let fast (y : Y) :=
    (finiteVolumeBBFRetainedSelectionEquiv (F k)).symm.trans
      (finiteVolumeBBFSlotSelectionsEquiv _ (hmsosSampledShell_completeInputSlotEquiv (F k) y))
  have hfast (y : Y) : (∑ S, term (p m k y) S) =
      ∑ a : (Σ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (F k i + 1))},
        JetKernelOneStepSelections (F k) e.val), term (p m k y) (hmsosSampledShell_completeFastSelection (F k) y (fun i => (a.2 i).val)) := by
    rw [← (fast y).sum_comp (term (p m k y))]
    rfl
  simp_rw [hfast, Fintype.sum_sigma]
  let colour (y : Y) := fun i j => decide ((y i j).1.1.val % 2 = 0)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← (Equiv.sigmaFiberEquiv colour).sum_comp
    (fun y => term (p m k y) (hmsosSampledShell_completeFastSelection (F k) y (fun i => (S i).val))),
    Fintype.sum_sigma]
  rfl

/-- An individual measured Wick choice can emit at most one ordered
word in the finite length range. Its output contributes the weight
of that word just once. Choices outside the range have no output. -/
@[expose] noncomputable def hmsosSampledShell_outputWord
    (Γ : AddSubgroup (ℤ × ℤ)) {d f : ℕ} (x : Fin f → JetLeg × Q[Γ]) :
    Option (HmsosSampledShellAbsoluteWord Γ d) :=
  if h : ∃ k : Fin d, f = 2 * (k.val + 1) then
    some ⟨Classical.choose h, x ∘ Fin.cast (Classical.choose_spec h).symm⟩
  else none

theorem hmsosSampledShell_outputWord_eq_some
    (Γ : AddSubgroup (ℤ × ℤ)) {d f : ℕ} (x : Fin f → JetLeg × Q[Γ])
    (q : HmsosSampledShellAbsoluteWord Γ d) :
    hmsosSampledShell_outputWord Γ x = some q ↔
      ∃ h : f = 2 * (q.1.val + 1), x ∘ Fin.cast h.symm = q.2 := by
  classical
  unfold hmsosSampledShell_outputWord
  by_cases h : ∃ k : Fin d, f = 2 * (k.val + 1)
  · rw [dite_eq_left h, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Classical.choose_spec h, rfl⟩
    · rintro ⟨hf, hx⟩
      have hd := Classical.choose_spec h
      have hk : Classical.choose h = q.1 := Fin.ext (by omega)
      rcases q with ⟨k, q⟩
      change Classical.choose h = k at hk
      subst k
      exact Sigma.ext rfl (heq_of_eq hx)
  · rw [dite_eq_right h]
    constructor
    · intro hv
      cases hv
    · rintro ⟨hv, _⟩
      exact (h ⟨q.1, hv⟩).elim

/-- Sum the absolute mass of signed output fibres. Moving the outgoing
sum inside the selected data charges exactly one outgoing weight per
choice and introduces no count of sites or possible words. -/
theorem hmsosSampledShell_sum_outputFibreMass_le
    {A Q : Type*} [Fintype A] [Fintype Q]
    (out : A → Option Q) (c : A → ℂ) (W : Q → ℝ) (hW : ∀ q, 0 ≤ W q) :
    (∑ q, W q * ‖∑ a with out a = some q, c a‖) ≤
      ∑ a, (out a).elim 0 (fun q => W q * ‖c a‖) := by
  classical
  calc
    _ ≤ ∑ q, W q * (∑ a with out a = some q, ‖c a‖) :=
      Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hW q))
    _ = _ := by
      simp only [Finset.sum_filter, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      cases h : out a with
      | none => simp
      | some x => simp [mul_ite]

end TiltedIsing.Impl.Transfer

end
