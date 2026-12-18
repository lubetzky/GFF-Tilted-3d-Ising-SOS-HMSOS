-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCoefficient
import Mathlib.Tactic

/-! # The two orders of the quartic and compensator children -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

@[expose] def correctionOrbitDegree (flip : Bool) (i : Fin 2) : ℕ :=
  if i = (if flip then 1 else 0) then 2 else 0

theorem correctionOrbitDegree_even (flip : Bool) (i : Fin 2) :
    Even (correctionOrbitDegree flip i + 2) := by
  by_cases h : i = (if flip then 1 else 0) <;> simp [correctionOrbitDegree, h] <;> decide

/-- The base ordering in receiving labels, with the two contracted slots first. -/
@[expose] def correctionOrbitBase : Equiv.Perm (Fin 6) :=
  Equiv.swap 1 3 * Equiv.swap 3 5 * Equiv.swap 2 4

@[expose] def correctionOrbitChildren (flip : Bool) : Equiv.Perm (Fin 6) :=
  if flip then (finRotate 6)^4 else 1

@[expose] def correctionOrbitSlots (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 2)) :
    Equiv.Perm (Fin 6) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ τ)

@[expose] def correctionOrbitFlatten (flip : Bool) :
    (Σ i : Fin 2, Fin (correctionOrbitDegree flip i + 2)) ≃ Fin 6 :=
  finSigmaFinEquiv.trans (finCongr (by cases flip <;> decide))

private theorem correctionOrbitFlatten_val (flip : Bool) (i : Fin 2)
    (j : Fin (correctionOrbitDegree flip i + 2)) :
    (correctionOrbitFlatten flip ⟨i,j⟩).val =
      (if i = 0 then 0 else correctionOrbitDegree flip 0 + 2) + j.val := by
  simp only [correctionOrbitFlatten, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply]
  fin_cases i <;> simp

/-- The ordered complete word after permuting the even children and their slots. -/
@[expose] def correctionOrbitPerm (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 6) :=
  correctionOrbitBase * correctionOrbitSlots σ τ * correctionOrbitChildren flip

@[expose] def correctionOrbitOrder (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    (Σ i : Fin 2, Fin (correctionOrbitDegree flip i + 2)) ≃ Fin 6 :=
  (correctionOrbitFlatten flip).trans (correctionOrbitPerm flip σ τ)

private theorem correctionOrbitOrder_concat_false (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    List.ofFn (correctionOrbitPerm false σ τ) =
      List.ofFn (fun j : Fin 4 => correctionOrbitOrder false σ τ ⟨0,j⟩) ++
      List.ofFn (fun j : Fin 2 => correctionOrbitOrder false σ τ ⟨1,j⟩) := by
  rw [← List.ofFn_fin_append]
  apply congrArg (fun f : Fin 6 → Fin 6 => List.ofFn f)
  funext j
  refine Fin.addCases (m := 4) (n := 2) ?_ ?_ j
  · intro k
    simp only [Fin.append_left, correctionOrbitOrder, Equiv.trans_apply]
    have he : Fin.castAdd 2 k = correctionOrbitFlatten false ⟨0, k⟩ := by
      apply Fin.ext
      simpa [correctionOrbitDegree] using (correctionOrbitFlatten_val false 0 k).symm
    exact congrArg (fun i : Fin 6 => correctionOrbitPerm false σ τ i) he
  · intro k
    simp only [Fin.append_right, correctionOrbitOrder, Equiv.trans_apply]
    have he : Fin.natAdd 4 k = correctionOrbitFlatten false ⟨1, k⟩ := by
      apply Fin.ext
      simpa [correctionOrbitDegree] using (correctionOrbitFlatten_val false 1 k).symm
    exact congrArg (fun i : Fin 6 => correctionOrbitPerm false σ τ i) he

private theorem correctionOrbitOrder_concat_true (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    List.ofFn (correctionOrbitPerm true σ τ) =
      List.ofFn (fun j : Fin 2 => correctionOrbitOrder true σ τ ⟨0,j⟩) ++
      List.ofFn (fun j : Fin 4 => correctionOrbitOrder true σ τ ⟨1,j⟩) := by
  rw [← List.ofFn_fin_append]
  apply congrArg (fun f : Fin 6 → Fin 6 => List.ofFn f)
  funext j
  refine Fin.addCases (m := 2) (n := 4) ?_ ?_ j
  · intro k
    simp only [Fin.append_left, correctionOrbitOrder, Equiv.trans_apply]
    have he : Fin.castAdd 4 k = correctionOrbitFlatten true ⟨0, k⟩ := by
      apply Fin.ext
      simpa [correctionOrbitDegree] using (correctionOrbitFlatten_val true 0 k).symm
    exact congrArg (fun i : Fin 6 => correctionOrbitPerm true σ τ i) he
  · intro k
    simp only [Fin.append_right, correctionOrbitOrder, Equiv.trans_apply]
    have he : Fin.natAdd 2 k = correctionOrbitFlatten true ⟨1,k⟩ := by
      apply Fin.ext
      simpa [correctionOrbitDegree] using (correctionOrbitFlatten_val true 1 k).symm
    exact congrArg (fun i : Fin 6 => correctionOrbitPerm true σ τ i) he

private theorem correctionOrbitOrder_concat (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    List.ofFn (correctionOrbitPerm flip σ τ) =
      List.ofFn (fun j : Fin (correctionOrbitDegree flip 0 + 2) =>
        correctionOrbitOrder flip σ τ ⟨0,j⟩) ++
      List.ofFn (fun j : Fin (correctionOrbitDegree flip 1 + 2) =>
        correctionOrbitOrder flip σ τ ⟨1,j⟩) := by
  cases flip
  · exact correctionOrbitOrder_concat_false σ τ
  · exact correctionOrbitOrder_concat_true σ τ

private theorem correctionOrbitPerm_sign (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    (correctionOrbitPerm flip σ τ).sign = -1 * (σ.sign * τ.sign) := by
  have hc : (correctionOrbitChildren flip).sign = 1 := by
    cases flip <;> norm_num [correctionOrbitChildren]
  have hb : correctionOrbitBase.sign = -1 := by
    norm_num [correctionOrbitBase, Equiv.Perm.sign_swap]
  simp [correctionOrbitPerm, correctionOrbitSlots, hc, hb, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr]

private def correctionQuarticChild (flip : Bool) : Fin 2 := if flip then 1 else 0
private def correctionQuadraticChild (flip : Bool) : Fin 2 := if flip then 0 else 1

private theorem correctionOrbitQuartic_length (flip : Bool) :
    correctionOrbitDegree flip (correctionQuarticChild flip) + 2 = 4 := by
  cases flip <;> decide

private theorem correctionOrbitQuadratic_length (flip : Bool) :
    correctionOrbitDegree flip (correctionQuadraticChild flip) + 2 = 2 := by
  cases flip <;> decide

private theorem correctionOrbitOrder_quartic (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) (j : Fin 4) :
    correctionOrbitOrder flip σ τ
        ⟨correctionQuarticChild flip, Fin.cast (correctionOrbitQuartic_length flip).symm j⟩ =
      correctionOrbitBase (Fin.castAdd 2 (σ j)) := by
  have h : correctionOrbitChildren flip
      (correctionOrbitFlatten flip
        ⟨correctionQuarticChild flip, Fin.cast (correctionOrbitQuartic_length flip).symm j⟩) =
      Fin.castAdd 2 j := by
    cases flip
    · apply Fin.ext
      have h0 := correctionOrbitFlatten_val false (correctionQuarticChild false)
        (Fin.cast (correctionOrbitQuartic_length false).symm j)
      exact h0.trans (zero_add j.val)
    · have hf : correctionOrbitFlatten true
          ⟨correctionQuarticChild true, Fin.cast (correctionOrbitQuartic_length true).symm j⟩ =
          Fin.natAdd 2 j := by
        apply Fin.ext
        have h1 := correctionOrbitFlatten_val true (correctionQuarticChild true)
          (Fin.cast (correctionOrbitQuartic_length true).symm j)
        simpa [correctionQuarticChild, correctionOrbitDegree] using h1
      rw [hf]
      fin_cases j <;> decide
  change correctionOrbitBase (correctionOrbitSlots σ τ
    (correctionOrbitChildren flip (correctionOrbitFlatten flip _))) = _
  rw [h]
  congr 1
  change correctionOrbitSlots σ τ ((@finSumFinEquiv 4 2) (Sum.inl j)) = _
  simp [correctionOrbitSlots] <;> rfl

private theorem correctionOrbitOrder_quadratic (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) (j : Fin 2) :
    correctionOrbitOrder flip σ τ
        ⟨correctionQuadraticChild flip, Fin.cast (correctionOrbitQuadratic_length flip).symm j⟩ =
      correctionOrbitBase (Fin.natAdd 4 (τ j)) := by
  have h : correctionOrbitChildren flip
      (correctionOrbitFlatten flip
        ⟨correctionQuadraticChild flip, Fin.cast (correctionOrbitQuadratic_length flip).symm j⟩) =
      Fin.natAdd 4 j := by
    cases flip
    · apply Fin.ext
      have h1 := correctionOrbitFlatten_val false (correctionQuadraticChild false)
        (Fin.cast (correctionOrbitQuadratic_length false).symm j)
      simpa [correctionOrbitChildren, correctionQuadraticChild, correctionOrbitDegree] using h1
    · have hf : correctionOrbitFlatten true
          ⟨correctionQuadraticChild true, Fin.cast (correctionOrbitQuadratic_length true).symm j⟩ =
          Fin.castAdd 4 j := by
        apply Fin.ext
        have h0 := correctionOrbitFlatten_val true (correctionQuadraticChild true)
          (Fin.cast (correctionOrbitQuadratic_length true).symm j)
        exact h0.trans (zero_add j.val)
      rw [hf]
      fin_cases j <;> decide
  change correctionOrbitBase (correctionOrbitSlots σ τ
    (correctionOrbitChildren flip (correctionOrbitFlatten flip _))) = _
  rw [h]
  congr 1
  change correctionOrbitSlots σ τ ((@finSumFinEquiv 4 2) (Sum.inr j)) = _
  simp [correctionOrbitSlots] <;> rfl

private theorem correctionOrbitOrder_join (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    ((correctionOrbitOrder flip σ τ).symm 0).1 ≠ ((correctionOrbitOrder flip σ τ).symm 1).1 := by
  let e := correctionOrbitOrder flip σ τ
  have hb : (e.symm 0).1 = correctionQuarticChild flip := by
    have h := correctionOrbitOrder_quartic flip σ τ (σ.symm 0)
    rw [σ.apply_symm_apply, show correctionOrbitBase (Fin.castAdd 2 (0 : Fin 4)) = 0 by decide] at h
    exact congrArg Sigma.fst (e.symm_apply_eq.mpr h.symm)
  have hw : (e.symm 1).1 = correctionQuadraticChild flip := by
    have h := correctionOrbitOrder_quadratic flip σ τ (τ.symm 1)
    rw [τ.apply_symm_apply, show correctionOrbitBase (Fin.natAdd 4 (1 : Fin 2)) = 1 by decide] at h
    exact congrArg Sigma.fst (e.symm_apply_eq.mpr h.symm)
  change (e.symm 0).1 ≠ (e.symm 1).1
  rw [hb, hw]
  cases flip <;> decide

private theorem correctionOrbitSlots_left (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) (j : Fin 4) :
    correctionOrbitSlots σ τ (Fin.castAdd 2 j) = Fin.castAdd 2 (σ j) := by
  change correctionOrbitSlots σ τ ((@finSumFinEquiv 4 2) (Sum.inl j)) = _
  simp [correctionOrbitSlots] <;> rfl

private theorem correctionOrbitSlots_right (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) (j : Fin 2) :
    correctionOrbitSlots σ τ (Fin.natAdd 4 j) = Fin.natAdd 4 (τ j) := by
  change correctionOrbitSlots σ τ ((@finSumFinEquiv 4 2) (Sum.inr j)) = _
  simp [correctionOrbitSlots] <;> rfl

private theorem correctionOrbitPerm_injective :
    Function.Injective (fun k : Bool × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2) =>
      correctionOrbitPerm k.1 k.2.1 k.2.2) := by
  rintro ⟨f,σ,τ⟩ ⟨f',σ',τ'⟩ h
  have hflip : f = f' := by
    suffices hne : ∀ (s s' : Equiv.Perm (Fin 4)) (t t' : Equiv.Perm (Fin 2)),
        correctionOrbitPerm false s t ≠ correctionOrbitPerm true s' t' by
      cases f <;> cases f'
      · rfl
      · exact (hne σ σ' τ τ' h).elim
      · exact (hne σ' σ τ' τ h.symm).elim
      · rfl
    intro s s' t t' he
    have hh := congrArg (fun k : Equiv.Perm (Fin 6) => k 0) he
    change correctionOrbitBase (correctionOrbitSlots s t (correctionOrbitChildren false 0)) =
      correctionOrbitBase (correctionOrbitSlots s' t' (correctionOrbitChildren true 0)) at hh
    have hv := correctionOrbitBase.injective hh
    rw [show correctionOrbitChildren false 0 = Fin.castAdd 2 (0 : Fin 4) by decide,
      show correctionOrbitChildren true 0 = Fin.natAdd 4 (0 : Fin 2) by decide,
      correctionOrbitSlots_left, correctionOrbitSlots_right] at hv
    have hk := congrArg Fin.val hv
    change (s 0).val = 4 + (t' 0).val at hk
    have := (s 0).isLt
    omega
  subst f'
  have hslots : correctionOrbitSlots σ τ = correctionOrbitSlots σ' τ' := by
    change correctionOrbitBase * correctionOrbitSlots σ τ * correctionOrbitChildren f =
      correctionOrbitBase * correctionOrbitSlots σ' τ' * correctionOrbitChildren f at h
    exact mul_left_cancel (mul_right_cancel h)
  have hs : σ = σ' := by
    apply Equiv.ext
    intro j
    have hj := congrArg (fun k : Equiv.Perm (Fin 6) => k (Fin.castAdd 2 j)) hslots
    rw [correctionOrbitSlots_left, correctionOrbitSlots_left] at hj
    exact Fin.ext (congrArg (fun i : Fin 6 => i.val) hj)
  have ht : τ = τ' := by
    apply Equiv.ext
    intro j
    have hj := congrArg (fun k : Equiv.Perm (Fin 6) => k (Fin.natAdd 4 j)) hslots
    rw [correctionOrbitSlots_right, correctionOrbitSlots_right] at hj
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hj))
  rw [hs, ht]

/-- The two child orders and the two independent internal slot orders. -/
abbrev CorrectionOrbitIndex := Bool × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 2)

/-- The canonical datum selected by this physical ordering. -/
@[expose] noncomputable def correctionOrbitDatum (full : Fin 6 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (k : CorrectionOrbitIndex) :=
  physicalT3BinaryQuarticCorrectionDatum (correctionOrbitDegree k.1)
    (correctionOrbitDegree_even k.1) (correctionOrbitOrder k.1 k.2.1 k.2.2)
    (Prod.fst ∘ full) hB hW

/-- The complete internal tuple selected by the common correction cut. -/
@[expose] def correctionOrbitInternal (full : Fin 6 → JetLeg × Pt)
    {q : ℕ} (hq : q = 1) (j : Fin (q+q)) : JetLeg × Pt :=
  full ⟨j.val, by have := j.isLt; omega⟩

@[expose] def correctionOrbitExternal (full : Fin 6 → JetLeg × Pt)
    {n : ℕ} (hn : n = 4) (j : Fin n) : JetLeg × Pt :=
  full ⟨2+j.val, by have := j.isLt; omega⟩

/-- The binary quartic part of a plane correction branch with its native vertex. -/
abbrev BinaryBranchAddress (F : PhysicalT3PlaneShellCutoff) :=
  Σ d : {d : JetKernelOneStepColorDatum 2 //
      (⟨0,d⟩ : Σ k : ℕ, JetKernelOneStepColorDatum (k+2)) ∈ F.branch ∧ d.external = 4},
    PhysicalT3ProductionVertex d.val.family [] (F.internal d.val.pairs)

/-- Recover the full ordered child words before exterior collection. -/
@[expose] noncomputable def binaryBranchWord (F : PhysicalT3PlaneShellCutoff)
    (full : Fin 6 → JetLeg × Pt) (b : BinaryBranchAddress F) : List (JetLeg × Pt) :=
  let ext := correctionOrbitExternal full b.1.property.2
  let y := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) b.2
  List.ofFn (y 0) ++ List.ofFn (y 1)

/-- Evaluate the two tags with the original production weight and upper test. -/
@[expose] noncomputable def binaryBranchWeight [LinearOrder FieldOccurrence]
    {p : Fin 2 → ℝ × ℝ} (F : PhysicalT3PlaneShellCutoff)
    (full : Fin 6 → JetLeg × Pt)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (J : JetKernel p)
    (test u z : ℂ) (b : BinaryBranchAddress F) : ℂ :=
  let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
  let U : SourceWord → Raw := fun _ k a x =>
    (if k = 4 then u * P k a x else 0) + (if k = 2 then z * J.value k a x else 0)
  let ext := correctionOrbitExternal full b.1.property.2
  test * physicalT3ProductionVertexWeight b.1.val.mask g U
    (Prod.fst ∘ ext) (Prod.snd ∘ ext) b.2

/-- The binary insertion on the physical correction branch. Any common
cut containing the six-slot orbit gives 96 distinct production addresses.
Their mixed tag coefficient, with the upper test fixed, is the negative
of the original quartic times the compensating covariance insertion. -/
theorem physicalT3_binaryCorrectionOrbit_sum_of_mem
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 6 → JetLeg × Pt)
    (hf : Function.Injective full)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (J : JetKernel p) (test u z : ℂ) :
    let D := correctionOrbitDatum full hB hW
    let d := fun k => (D k).val
    let P₀ : Fin 4 → JetLeg × Pt := full ∘ correctionOrbitBase ∘ Fin.castAdd 2
    let Q₀ : Fin 2 → JetLeg × Pt := full ∘ correctionOrbitBase ∘ Fin.natAdd 4
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let X := g (full 0) (full 1) * P 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀) *
      J.value 2 (Prod.fst ∘ Q₀) (Prod.snd ∘ Q₀) * test
    (∀ k : CorrectionOrbitIndex,
      (⟨0,d k⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ F.branch) →
    (∀ k, correctionOrbitInternal full (D k).property.1 ∈ F.internal (d k).pairs) →
    ∃ e : CorrectionOrbitIndex ↪ BinaryBranchAddress F,
      (∀ k, (e k).1.val = d k ∧
        binaryBranchWord F full (e k) = List.ofFn (full ∘ correctionOrbitPerm k.1 k.2.1 k.2.2) ∧
        binaryBranchWeight F full g K J test u z (e k) = u * z * (-X/96)) ∧
      (∑ k, binaryBranchWeight F full g K J test u z (e k)) = -(u * z * X) := by
  intro D d P₀ Q₀ P X hb hz
  have H (k : CorrectionOrbitIndex) :
      ∃ b : BinaryBranchAddress F, b.1.val = d k ∧
        binaryBranchWord F full b = List.ofFn (full ∘ correctionOrbitPerm k.1 k.2.1 k.2.2) ∧
        binaryBranchWeight F full g K J test u z b = u * z * (-X/96) := by
    obtain ⟨v, hv, hw, hs⟩ := physicalT3_binaryQuarticCorrectionAddress_sign_of_order
      (correctionOrbitDegree k.1) (correctionOrbitDegree_even k.1)
      (correctionOrbitOrder k.1 k.2.1 k.2.2) full hf hB hW
      (correctionOrbitOrder_join k.1 k.2.1 k.2.2)
      (correctionOrbitPerm k.1 k.2.1 k.2.2)
      (correctionOrbitOrder_concat k.1 k.2.1 k.2.2) F (hz k)
    refine ⟨⟨⟨d k, hb k, (D k).property.2⟩, v⟩, rfl, ?_, ?_⟩
    · let ext := correctionOrbitExternal full (D k).property.2
      let Y := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
      have hchild (i : Fin 2) :
          List.ofFn (Y i) = List.ofFn (fun j : Fin (correctionOrbitDegree k.1 i + 2) =>
            full (correctionOrbitOrder k.1 k.2.1 k.2.2 ⟨i,j⟩)) := by
        rw [show Y i = (fun j : Fin (correctionOrbitDegree k.1 i + 2) =>
          full (correctionOrbitOrder k.1 k.2.1 k.2.2 ⟨i,j⟩)) ∘ Fin.cast ((d k).length i)
          from funext (hw i)]
        exact (List.ofFn_congr ((d k).length i).symm
        (fun j : Fin (correctionOrbitDegree k.1 i + 2) =>
          full (correctionOrbitOrder k.1 k.2.1 k.2.2 ⟨i,j⟩))).symm
      change List.ofFn (Y 0) ++ List.ofFn (Y 1) = _
      refine (congrArg₂ List.append (hchild 0) (hchild 1)).trans ?_
      rw [← List.map_ofFn, correctionOrbitOrder_concat, List.map_append]
      simp only [List.map_ofFn]
      rfl
    · let ext := correctionOrbitExternal full (D k).property.2
      let Y := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
      let i₄ := correctionQuarticChild k.1
      let i₂ := correctionQuadraticChild k.1
      have hi : i₄ ≠ i₂ := by
        dsimp [i₄, i₂]
        cases k.1 <;> decide
      have h₄ : (((d k).family).words i₄).length = 4 :=
        ((d k).length i₄).trans (correctionOrbitQuartic_length k.1)
      have h₂ : (((d k).family).words i₂).length = 2 :=
        ((d k).length i₂).trans (correctionOrbitQuadratic_length k.1)
      have hm (i : Fin 2) : (d k).mask i (Prod.fst ∘ Y i) := by
        have hh := physicalT3_binaryQuarticCorrectionDatum_mask (correctionOrbitDegree k.1)
          (correctionOrbitDegree_even k.1) (correctionOrbitOrder k.1 k.2.1 k.2.2)
          (Prod.fst ∘ full) hB hW i
        have hY := congrArg (fun f => Prod.fst ∘ f) (funext (hw i))
        exact hY.symm ▸ hh
      have hp : Y i₄ = P₀ ∘ k.2.1 ∘ Fin.cast h₄ := by
        funext j
        change _ = full (correctionOrbitBase (Fin.castAdd 2 (k.2.1 (Fin.cast h₄ j))))
        refine (hw i₄ j).trans ?_
        exact congrArg full (correctionOrbitOrder_quartic k.1 k.2.1 k.2.2 (Fin.cast h₄ j))
      have hq : Y i₂ = Q₀ ∘ k.2.2 ∘ Fin.cast h₂ := by
        funext j
        change _ = full (correctionOrbitBase (Fin.natAdd 4 (k.2.2 (Fin.cast h₂ j))))
        refine (hw i₂ j).trans ?_
        exact congrArg full (correctionOrbitOrder_quadratic k.1 k.2.1 k.2.2 (Fin.cast h₂ j))
      have hsign : (v.2.1.sign : ℂ) * (d k).family.wickSign =
          -((k.2.1.sign : ℂ) * (k.2.2.sign : ℂ)) := by
        refine hs.trans ?_
        rw [correctionOrbitPerm_sign]
        simp [Units.val_mul, Int.cast_mul]
      have h := physicalT3_binaryQuarticCorrectionWeight_of_orderedChildren
        (D k).property.1 (D k).property.2 v (d k).mask g (Prod.fst ∘ ext) (Prod.snd ∘ ext)
        i₄ i₂ hi h₄ h₂ hm P₀ Q₀ k.2.1 k.2.2 hp hq hsign K J test u z
      rw [hv] at h
      exact h
  choose f hf' using H
  refine ⟨⟨f, ?_⟩, hf', ?_⟩
  · intro l r he
    have hw := congrArg (binaryBranchWord F full) he
    rw [(hf' l).2.1, (hf' r).2.1] at hw
    apply correctionOrbitPerm_injective
    apply Equiv.ext
    intro i
    exact hf (congrFun (List.ofFn_injective hw) i)
  · change (∑ k, binaryBranchWeight F full g K J test u z (f k)) = _
    simp_rw [fun k => (hf' k).2.2]
    simp [CorrectionOrbitIndex, Fintype.card_perm, Nat.factorial] <;> ring

end TiltedIsing.Impl.RG.Packet3
