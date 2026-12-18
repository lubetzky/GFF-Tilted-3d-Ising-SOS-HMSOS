-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionVacuumChild
import TiltedIsing.Impl.RG.CoefficientRgSourceInitialRunningBudget
import Mathlib.Tactic

/-! # Moving the root of a native emitted child -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The relative mass of the corrected coefficient is unchanged when
the selected contractions demand a different pivot. Every labelled
source offset undergoes the same shift as the field coordinates. -/
theorem correctionRelativeSourceMass_reanchor
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    {n m : ℕ} (start finish : Fin n) (typ : Fin m → Fin 3) (κ s : ℝ) :
    let A := sourceRGReanchorFieldOffsets (I := Fin n) (J := Fin m) (L := JetLeg)
      (X := Pt) start finish
    ∀ u : CorrectionRetainedWord start m,
      correctionRelativeSourceMass U finish typ κ s (A u) =
        correctionRelativeSourceMass U start typ κ s u := by
  intro A u
  let t := -(u.1.val finish).2
  have hField (j : Fin n) : (A u).1.val j = ((u.1.val j).1, (u.1.val j).2 + t) := rfl
  have hMark (j : Fin m) : (A u).2 j = u.2 j + t := rfl
  have hInt (v : Pt) : rgIntegerDisplacement (v + t) =
      rgIntegerDisplacement v + rgIntegerDisplacement t :=
    Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)
  have hFourier (v : Pt) : selectedPatchFourierCoord (v + t) =
      selectedPatchFourierCoord v + selectedPatchFourierCoord t := by
    ext <;> simp [selectedPatchFourierCoord, add_comm]
  let S (v : Fin n → JetLeg × Pt) (m' : Fin m → Pt) :=
    Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ v) ∪ Set.range (rgIntegerDisplacement ∘ m')
  have hSet : S (A u).1.val (A u).2 =
      (fun v => v + rgIntegerDisplacement t) '' S u.1.val u.2 := by
    simp only [S, Set.image_union, ← Set.range_comp]
    congr 1 <;> apply congrArg Set.range <;> funext j <;>
      simp only [Function.comp_apply, hField, hMark, hInt]
  have hD := congrArg Metric.diam hSet
  rw [(isometry_add_right _).diam_image] at hD
  have hList : List.ofFn (fun j => (selectedPatchFourierCoord ((A u).2 j),typ j)) =
      (List.ofFn (fun j => (selectedPatchFourierCoord (u.2 j),typ j))).map
        (fun f : CoefficientRgEdge => (f.1 + selectedPatchFourierCoord t,f.2)) := by
    rw [List.map_ofFn]
    congr 1
    funext j
    rw [hMark, hFourier]
    rfl
  have hα : (Prod.fst ∘ (A u).1.val) = (Prod.fst ∘ u.1.val) := rfl
  have hx : (Prod.snd ∘ (A u).1.val) = (fun j => (Prod.snd ∘ u.1.val) j + t) :=
    funext fun j => congrArg Prod.snd (hField j)
  unfold correctionRelativeSourceMass correctionRetainedWordWeight
  rw [hList, hα, hx, hU]
  change (s^jetWordOrder (Prod.fst ∘ u.1.val) *
    Real.exp (κ * Real.sqrt (s * Metric.diam (S (A u).1.val (A u).2))) / (n.factorial : ℝ)) * _ =
    (s^jetWordOrder (Prod.fst ∘ u.1.val) *
    Real.exp (κ * Real.sqrt (s * Metric.diam (S u.1.val u.2))) / (n.factorial : ℝ)) * _
  rw [hD]

/-- Change the root and enumerate the allocation fibre at a native
child. Removing the colour mask costs at most the complete child
mass, with the field factorial restored once. -/
theorem emittedNativeChild_mass_le_of_relativeMass
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    {I : Type*} {n m : ℕ} (start pivot : Fin n) (labels : Fin m ≃ I)
    (typ : I → Fin 3) (mask : (Fin n → JetLeg) → Prop) (κ : ℝ) {s : ℝ}
    (hs : 0 < s) :
    let full := correctionRelativeSourceMass U start (typ ∘ labels) κ s
    Summable full →
    let row (u : {z : Fin n → JetLeg × Pt // (z pivot).2 = 0} × (I → Pt)) :=
      let a := Prod.fst ∘ u.1.val
      let x := Prod.snd ∘ u.1.val
      let w := List.ofFn (fun j => (selectedPatchFourierCoord (u.2 (labels j)),typ (labels j)))
      let X := Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ u.2)
      ‖(s : ℂ)^jetWordOrder a * (if mask a then U w n a x else 0)‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam X))
    Summable row ∧ (∑' u, row u) ≤ (n.factorial : ℝ) * ∑' u, full u := by
  classical
  intro full hFull row
  let P := {z : Fin n → JetLeg × Pt // (z pivot).2 = 0}
  let reorder : P × (I → Pt) ≃ CorrectionRetainedWord pivot m :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr labels.symm (Equiv.refl _))
  let repin : CorrectionRetainedWord pivot m ≃ CorrectionRetainedWord start m :=
    sourceRGReanchorFieldOffsets pivot start
  let E := reorder.trans repin
  have hRow (u : P × (I → Pt)) : row u ≤ (n.factorial : ℝ) * full (E u) := by
    let a := Prod.fst ∘ u.1.val
    let x := Prod.snd ∘ u.1.val
    let w := List.ofFn (fun j => (selectedPatchFourierCoord (u.2 (labels j)), typ (labels j)))
    let X := Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ u.2)
    unfold full E
    rw [Equiv.trans_apply, correctionRelativeSourceMass_reanchor U hU pivot start]
    have hOff (j : Fin m) : (reorder u).2 j = u.2 (labels j) := by
      change u.2 (labels.symm.symm j) = _
      rw [Equiv.symm_symm]
    have hX : Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ (reorder u).1.val) ∪
        Set.range (rgIntegerDisplacement ∘ (reorder u).2) = X := by
      unfold X
      rw [show (reorder u).2 = u.2 ∘ labels from funext hOff]
      exact congrArg (Set.range (rgIntegerDisplacement ∘ x) ∪ ·)
        (labels.surjective.range_comp (rgIntegerDisplacement ∘ u.2))
    change ‖(s : ℂ)^jetWordOrder a * (if mask a then U w n a x else 0)‖ *
      Real.exp (κ * Real.sqrt (s * Metric.diam X)) ≤ _
    unfold correctionRelativeSourceMass correctionRetainedWordWeight
    rw [hX]
    simp only [hOff]
    change _ ≤ (n.factorial : ℝ) * (s^jetWordOrder a *
      Real.exp (κ * Real.sqrt (s * Metric.diam X)) / (n.factorial : ℝ) * ‖U w n a x‖)
    by_cases hm : mask a
    · rw [ite_eq_left hm, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      apply le_of_eq
      field_simp
    · rw [ite_eq_right hm, mul_zero, norm_zero, zero_mul]
      positivity
  have hE := (E.summable_iff.mpr hFull).mul_left (n.factorial : ℝ)
  have hS := hE.of_nonneg_of_le (fun u => by unfold row; positivity) hRow
  refine ⟨hS, (hS.tsum_le_tsum hRow hE).trans_eq ?_⟩
  rw [tsum_mul_left, E.tsum_eq]

end TiltedIsing.Impl.RG.Packet3

