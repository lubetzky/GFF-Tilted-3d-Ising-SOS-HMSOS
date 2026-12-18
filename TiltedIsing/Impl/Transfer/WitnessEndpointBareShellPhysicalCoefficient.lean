-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePhysicalReadout
import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import Mathlib.Tactic

/-! # Physical readout of the selected winding input -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Restoring the field weight at the distinguished input gives the
physical unit-contraction coefficient. The two descriptions use the
same ordered marked word, with its colour mask transported along the
length equality (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_scale_eq_physicalContraction
    {T : RGTorusShape} {r sites : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ s : ℝ) (markScale : Fin (r + 1) → ℂ)
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra sites)
    (u : Fin (r + 1) → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (J : JetLeg × Q[torusFirstStepModePeriodLattice T] →
      JetLeg × Q[torusFirstStepModePeriodLattice T] → ℂ)
    (αout : Fin a.external → JetLeg) (xout : Fin a.external → Q[torusFirstStepModePeriodLattice T]) :
    let Γ := torusFirstStepModePeriodLattice T
    let Kq (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
        (x : Fin (a.family.words i).length → Q[Γ]) :=
      if i = root then
        if (fun l => decide ((α l).1.val % 2 = 0)) = a.color i ∘ finCongr (a.length i) then
          ∑ j : WitnessBareSiteWords sites,
            if witnessBareSiteWord out j = List.ofFn (fun l => (α l, x l)) then
              witnessBareSiteCoefficient y rB rW out Y j else 0
        else 0
      else ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
    let physical (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
        (x : Fin (a.family.words i).length → Q[Γ]) :=
      if i = root then
        if a.mask i α then markScale i *
          ∑ j : WitnessBareSiteWords sites, if witnessBareSiteWord out j = List.ofFn
            (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))) then
              witnessBareSiteCoefficient y rB rW out Y j else 0
        else 0
      else ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
    markScale root * jetKernelOneStepContraction a.family J Kq αout xout =
      jetKernelOneStepContraction a.family J physical αout xout := by
  intro Γ Kq physical
  let C (i : Fin (r + 1)) : ℂ := if i = root then markScale i else 1
  have hscale : (∏ i, C i) = markScale root := by simp [C]
  have hinput (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) : C i * Kq i α x = physical i α x := by
    by_cases hi : i = root
    · have hmask :
          ((fun l => decide ((α l).1.val % 2 = 0)) = a.color i ∘ finCongr (a.length i)) ↔
            a.mask i α := by
        constructor
        · intro h l
          have hl := congrFun h l
          change decide ((α l).1.val % 2 = 0) = a.color i (Fin.cast (a.length i) l) at hl
          rw [← hl, decide_eq_true_eq]
        · intro h
          funext l
          apply Bool.eq_iff_iff.mpr
          simpa only [Function.comp_apply, finCongr_apply, decide_eq_true_eq] using h l
      have hword :
          List.ofFn (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))) =
            List.ofFn (fun l => (α l, x l)) := (List.ofFn_congr (a.length i) (fun l => (α l, x l))).symm
      by_cases hm : a.mask i α
      · simp only [C, Kq, physical, ite_eq_left hi, hmask, ite_eq_left hm]
        apply congrArg (markScale i * ·)
        exact congrArg (fun w => ∑ j : WitnessBareSiteWords sites,
          if witnessBareSiteWord out j = w then witnessBareSiteCoefficient y rB rW out Y j else 0)
          hword.symm
      · simp only [C, Kq, physical, ite_eq_left hi, hmask, ite_eq_right hm, mul_zero]
    · simp only [C, Kq, physical, hi, ite_false, one_mul]
  calc
    _ = (∏ i, C i) * jetKernelOneStepContraction a.family J Kq αout xout :=
      congrArg (fun c => c * jetKernelOneStepContraction a.family J Kq αout xout) hscale.symm
    _ = jetKernelOneStepContraction a.family J (fun i α x => C i * Kq i α x) αout xout :=
      (jetKernelOneStepContraction_smul_inputs a.family J Kq C αout xout).symm
    _ = _ := congrArg (fun K => jetKernelOneStepContraction a.family J K αout xout)
      (funext fun i => funext fun α => funext (hinput i α))

set_option backward.isDefEq.respectTransparency false in
/-- The two finite-volume pairings produce the same selected contraction
when each input row has the colour of its ordered occurrences. -/
private theorem bareShell_pairing_eq_of_colorMask
    {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ) (s cGram : ℝ)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → JetLeg) →
      (Fin (a.family.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i α x, K i α x ≠ 0 → a.mask i α)
    (α : Fin a.external → JetLeg) (x : Fin a.external → Q[Γ]) :
    jetKernelOneStepContraction a.family (witnessEndpointBareUnitPairing Γ τ g s cGram) K α x =
    jetKernelOneStepContraction a.family (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)) K α x := by
  unfold jetKernelOneStepContraction
  apply tsum_congr
  intro z
  let w := jetKernelOneStepOccurrences z α x
  by_cases hz : jetKernelOneStepInputProduct a.family K w = 0
  · rw [show jetKernelOneStepInputProduct a.family K (jetKernelOneStepOccurrences z α x) = 0 from hz, zero_mul, zero_mul]
  have hmask (i : Fin (r + 1)) : a.mask i (fun j => (w ((a.family.words i).get j)).1) := by
    apply hK i _ (fun j => (w ((a.family.words i).get j)).2)
    exact Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i)
  let E := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
  let role := jetKernelOneStepInputRole a.selection
    (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
  let en := firstTreeBalancedRoleEnum role a.balanced
  have hget (i : Fin (r + 1)) (j : Fin (a.degree i + 2)) :
      (a.family.words i).get (Fin.cast (a.length i).symm j) = en.symm (E ⟨i, j⟩) := by
    simp only [JetKernelOneStepColorDatum.family, jetKernelOneStepColorFamily,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily, jetKernelOneStepInputWords,
      List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, Fin.val_cast, E, role, en]
  have hlabel (t : Fin (a.pairs + a.pairs + a.external)) :
      let slot := E.symm (en t)
      (w t).1.1.val % 2 = 0 ↔ a.color slot.1 slot.2 = true := by
    intro slot
    have h := hmask slot.1 (Fin.cast (a.length slot.1).symm slot.2)
    dsimp only at h
    rw [hget slot.1 slot.2] at h
    have he : en.symm (E ⟨slot.1, slot.2⟩) = t := by
      dsimp only [slot, Sigma.eta]
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    simpa only [he, Fin.cast_cast, Fin.cast_eq_self] using h
  have hrole (t : Fin (a.pairs + a.pairs + a.external)) (b : Bool)
      (hr : role (en t) = if b then .fastBlack else .fastWhite) :
      a.color (E.symm (en t)).1 (E.symm (en t)).2 = b := by
    let j := E.symm (en t)
    change (if j.2 ∈ (a.selection j.1).val then FirstTreeFieldRole.external else
      if (jetKernelOneStepColorRepresentative (a.color j.1 j.2)).1.val % 2 = 0 then .fastBlack
      else .fastWhite) = (if b then .fastBlack else .fastWhite) at hr
    change a.color j.1 j.2 = b
    by_cases hj : j.2 ∈ (a.selection j.1).val
    · rw [ite_eq_left hj] at hr
      cases b <;> cases hr
    · rw [ite_eq_right hj] at hr
      cases b <;> cases hc : a.color j.1 j.2 <;>
        simp_all [jetKernelOneStepColorRepresentative]
  have hb (i : Fin a.pairs) : (z (Fin.castAdd a.pairs i)).1.1.val % 2 = 0 := by
    let t := Fin.castAdd a.external (Fin.castAdd a.pairs i)
    have hc := hrole t true (firstTreeBalancedRoleEnum_black role a.balanced i)
    have ht := (hlabel t).mpr hc
    simpa only [w, t, jetKernelOneStepOccurrences, Fin.append_left] using ht
  have hw (i : Fin a.pairs) : (z (Fin.natAdd a.pairs i)).1.1.val % 2 = 1 := by
    let t := Fin.castAdd a.external (Fin.natAdd a.pairs i)
    have hc := hrole t false (firstTreeBalancedRoleEnum_white role a.balanced i)
    have ht : (w t).1.1.val % 2 ≠ 0 := fun h => Bool.false_ne_true (hc.symm.trans ((hlabel t).mp h))
    have ht' : (w t).1.1.val % 2 = 1 := by omega
    simpa only [w, t, jetKernelOneStepOccurrences, Fin.append_left] using ht'
  have hmatrix :
      jetKernelOneStepCovariance (witnessEndpointBareUnitPairing Γ τ g s cGram) z =
        jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)) z := by
    apply Matrix.ext
    intro i j
    let l := z (Fin.castAdd a.pairs i)
    let m := z (Fin.natAdd a.pairs j)
    have hl : jetBlackLabel (infraredLabelFlavor l.1.1) = l.1.1 := by
      apply Fin.ext
      have h := hb i
      change 2 * (l.1.1.val / 2) = l.1.1.val
      change l.1.1.val % 2 = 0 at h
      omega
    have hm : jetWhiteLabel (infraredLabelFlavor m.1.1) = m.1.1 := by
      apply Fin.ext
      have h := hw j
      change 2 * (m.1.1.val / 2) + 1 = m.1.1.val
      change m.1.1.val % 2 = 1 at h
      omega
    change witnessEndpointBareUnitPairing Γ τ g s cGram l m = _
    rw [witnessEndpointBareUnitPairing, hl, hm]
    rfl
  rw [hmatrix]

set_option backward.isDefEq.respectTransparency false in
/-- The winding comparison's unscaled physical input, multiplied by
the marked field factor, recovers the unit contractions of the actual
nonconstant physical degree block (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_physicalDegreeBlock_eq_scaledContractions
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2)) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 < cGram)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    let Γ := torusFirstStepModePeriodLattice T
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let P := witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err τ g κ ρ s X U v
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let M (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (f i + 2) * (Real.sqrt s) ^ (f i + 2) : ℝ) : ℂ)
    P - grassmannScalarPart d P • 1 =
      ∑ e : {e // e ∈ jetKernelOneStepRetainedBox f},
        ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
          ∑ b : JetKernelOneStepColorFiber f e.val S,
            let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
            let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
                (x : Fin (a.family.words i).length → Q[Γ]) :=
              if i = root then
                if (fun l => decide ((α l).1.val % 2 = 0)) = a.color i ∘ finCongr (a.length i) then
                  ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn
                    (fun l => (α l, x l)) then
                      witnessBareSiteCoefficient y rB rW out Y j else 0
                else 0
              else ((f i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
            ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
              (((∏ i, M i) * (((cGram * s : ℝ) : ℂ)⁻¹) ^ a.pairs *
                  ∏ j, (s : ℂ) ^ (α j).2.order)⁻¹ *
                (M root * jetKernelOneStepContraction a.family J K α x)) •
                ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j)) := by
  intro Γ u P J M
  rw [show P - grassmannScalarPart d P • 1 = _ from
    witnessEndpoint_bareMixedDegreeBlock_sub_scalar_eq_unitContractions
      y rB rW out Y f hf root err τ g κ ρ s cGram hρ hs hGram X U v]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun x _ => ?_
  let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
  let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :=
    if i = root then
      if (fun l => decide ((α l).1.val % 2 = 0)) = a.color i ∘ finCongr (a.length i) then
        ∑ j : WitnessBareSiteWords k,
          if witnessBareSiteWord out j = List.ofFn (fun l => (α l, x l)) then
            witnessBareSiteCoefficient y rB rW out Y j else 0
      else 0
    else ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
  have hK (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) (hn : K i α x ≠ 0) : a.mask i α := by
    by_cases hi : i = root
    · have h : (fun l => decide ((α l).1.val % 2 = 0)) = a.color i ∘ finCongr (a.length i) := by
        by_contra hc
        exact hn (by simp only [K, ite_eq_left hi, ite_eq_right hc])
      intro l
      have hl := congrFun h l
      change decide ((α l).1.val % 2 = 0) = a.color i (Fin.cast (a.length i) l) at hl
      rw [← hl, decide_eq_true_eq]
    · have hm : jetKernelOneStepWordColorMask (a.color i) (α ∘ Fin.cast (a.length i).symm) := by
        by_contra hc
        exact hn (by simp only [K, ite_eq_right hi, JetKernelOneStepColorDatum.quotientInput,
          finiteVolumeBBFRescaledInput, ite_eq_right hc, mul_zero])
      have hh := (a.mask_original i (α ∘ Fin.cast (a.length i).symm)).mpr hm
      simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using hh
  let J' := witnessEndpointBareUnitPairing Γ τ g s cGram
  have he := witnessEndpoint_bareShell_scale_eq_physicalContraction
    a root τ κ s M y rB rW out Y u J' α x
  have hJ := bareShell_pairing_eq_of_colorMask a Γ τ g s cGram K hK α x
  have h' : M root * jetKernelOneStepContraction a.family J K α x =
      M root * jetKernelOneStepContraction a.family J' K α x :=
    congrArg (M root * ·) hJ.symm
  exact congrArg (fun c : ℂ =>
    (((∏ i, M i) * (((cGram * s : ℝ) : ℂ)⁻¹) ^ a.pairs *
      ∏ j, (s : ℂ) ^ (α j).2.order)⁻¹ * c) •
        ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) (h'.trans he).symm

set_option backward.isDefEq.respectTransparency false in
/-- When every ordinary vertex is fed the periodized chart, the signed
physical degree block has the quotient coefficients used in the winding
comparison, with the same marked field factor. -/
theorem witnessEndpoint_bareShell_periodizedDegreeBlock_eq_scaledContractions
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2)) (root : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 < cGram)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    let Γ := torusFirstStepModePeriodLattice T
    let P := witnessEndpointBareMixedDegreeBlock y rB rW out Y f root (Fin.last r) τ g κ ρ s U 0 v
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let M (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (f i + 2) * (Real.sqrt s) ^ (f i + 2) : ℝ) : ℂ)
    P - grassmannScalarPart d P • 1 =
      ∑ e : {e // e ∈ jetKernelOneStepRetainedBox f},
        ∑ S : JetKernelOneStepSelections (fun i => f i + 2) e.val,
          ∑ b : JetKernelOneStepColorFiber f e.val S,
            let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
            let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
                (x : Fin (a.family.words i).length → Q[Γ]) :=
              if i = root then
                if (fun l => decide ((α l).1.val % 2 = 0)) = a.color i ∘ finCongr (a.length i) then
                  ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn
                    (fun l => (α l, x l)) then
                      witnessBareSiteCoefficient y rB rW out Y j else 0
                else 0
              else ((f i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s (fun _ => U) i α x
            ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
              (((∏ i, M i) * (((cGram * s : ℝ) : ℂ)⁻¹) ^ a.pairs *
                  ∏ j, (s : ℂ) ^ (α j).2.order)⁻¹ *
                (M root * jetKernelOneStepContraction a.family J K α x)) •
                ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j)) := by
  have hu :
      (fun i : Fin (r + 1) => if i = Fin.last r then U - 0
        else if i.val < (Fin.last r).val then U else 0) = fun _ => U := by
    funext i
    by_cases h : i = Fin.last r
    · simp only [ite_eq_left h, sub_zero]
    · have hi : i.val ≠ r := fun he => h (Fin.ext he)
      have hl : i.val < r := by have := i.isLt; omega
      simp only [ite_eq_right h, Fin.val_last, ite_eq_left hl]
  simpa only [hu] using
    witnessEndpoint_bareShell_physicalDegreeBlock_eq_scaledContractions
      y rB rW out Y f hf root (Fin.last r) τ g κ ρ s cGram hρ hs hGram U 0 v

end TiltedIsing.Impl.Transfer
