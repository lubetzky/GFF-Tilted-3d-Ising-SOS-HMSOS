-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredColorMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedContraction
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedColorSector
import Mathlib.Tactic

/-! # Fixed black–white order in the canonical marked mass -/

public section

namespace TiltedIsing.Impl.RG

/-- Keep the ordered black–white sector of the marked child, leaving the
ordinary inputs at their original slots. This is the sector tested by
`sourceRGRawLocalizedBilinearInput` (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGOrderedMarkedChildren
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length) (U : Fin (r + 1) → SourceRGRawKernel) :
    Fin (r + 1) → SourceRGRawKernel :=
  Function.update U root (sourceRGRawSector fun α x =>
    if (α (order 0)).1.val % 2 = 0 ∧ (α (order 1)).1.val % 2 ≠ 0 then
      U root (d.family.words root).length α x
    else 0)

/-- Restricting the marked word to either ordered black–white sector
preserves its spatial and jet budget and all the ordinary child budgets.
Both original mark orderings can therefore use the same half-scale
estimates (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgCenteredColorInputs.orderedMarkedChildren
    {r : ℕ} {d : JetKernelOneStepColorDatum (r + 1)} {root : Fin (r + 1)}
    {pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length}
    {κ s b : ℝ} {U : Fin (r + 1) → SourceRGRawKernel} {N : Fin (r + 1) → ℝ}
    (h : CoefficientRgCenteredColorInputs d root pivot κ s b U N)
    (order : Fin 2 ≃ Fin (d.family.words root).length) :
    CoefficientRgCenteredColorInputs d root pivot κ s b
      (sourceRGOrderedMarkedChildren d root order U) N := by
  classical
  let V := sourceRGOrderedMarkedChildren d root order U
  have hV (j : Fin (r + 1)) (hj : j ≠ root) : V j = U j :=
    Function.update_of_ne hj _ _
  refine ⟨?_, ?_, ?_⟩
  · intro j hj α x t
    rw [show sourceRGOrderedMarkedChildren d root order U j = U j from hV j hj]
    exact h.ordinaryTranslation j hj α x t
  · intro j hj
    dsimp only [sourceRGRawMaskedInput]
    rw [show sourceRGOrderedMarkedChildren d root order U j = U j from hV j hj]
    exact h.ordinaryMass j hj
  · let mass (W : Fin (r + 1) → SourceRGRawKernel)
        (y : Fin (d.family.words root).length → JetLeg × (ℤ × ℤ)) :=
      jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
        (Fin.cons 0 (fun f => (y f).2)) *
        ((s ^ 2)⁻¹ *
          ‖(s : ℂ) ^ jetWordOrder (fun f => (y f).1) *
            sourceRGRawMaskedInput d.family d.mask W root
              (fun f => (y f).1) (fun f => (y f).2)‖)
    have hm₀ (W : Fin (r + 1) → SourceRGRawKernel) (y) : 0 ≤ mass W y := by
      unfold mass jetPositionWeight
      positivity
    have hle (y) : mass V y ≤ mass U y := by
      let α := fun f : Fin (d.family.words root).length => (y f).1
      let x := fun f : Fin (d.family.words root).length => (y f).2
      let good := (α (order 0)).1.val % 2 = 0 ∧ (α (order 1)).1.val % 2 ≠ 0
      have hroot : V root (d.family.words root).length α x =
          if good then U root (d.family.words root).length α x else 0 := by
        simp only [V, sourceRGOrderedMarkedChildren, Function.update_self, sourceRGRawSector,
          dite_eq_left True.intro, good]
      change _ * ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder α *
        (if d.mask root α then V root (d.family.words root).length α x else 0)‖) ≤ mass U y
      rw [hroot]
      by_cases hgood : good
      · rw [ite_eq_left hgood]
        exact le_rfl
      · rw [ite_eq_right hgood, ite_self, mul_zero, norm_zero, mul_zero, mul_zero]
        exact hm₀ U y
    have hU : Summable (mass U) ∧ (∑' y, mass U y) ≤ N root := h.markedMass
    have hsum := hU.1.of_nonneg_of_le (hm₀ V) hle
    exact ⟨hsum, (hsum.tsum_le_tsum hle hU.1).trans hU.2⟩

/-- Subtracting the local jet of the ordered input gives the physical
localized bilinear word. The filter can be applied once to the marked
child before either centered Wick estimate (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawLocalizedBilinearInput_eq_orderedSubtraction
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel) :
    let V := sourceRGRawMaskedInput d.family d.mask (sourceRGOrderedMarkedChildren d root order U)
    sourceRGRawLocalizedBilinearInput d root order U =
      Function.update V root fun α x =>
        let K (y : Fin 2 → ℤ × ℤ) := V root α (y ∘ order.symm)
        K (x ∘ order) - sourceBilinearLocal K (x ∘ order) := by
  classical
  intro V
  funext j α x
  by_cases hj : j = root
  · subst j
    let good := (α (order 0)).1.val % 2 = 0 ∧ (α (order 1)).1.val % 2 ≠ 0
    let K (y : Fin 2 → ℤ × ℤ) :=
      sourceRGRawMaskedInput d.family d.mask U root α (y ∘ order.symm)
    have hV (y : Fin 2 → ℤ × ℤ) :
        V root α (y ∘ order.symm) = if good ∧ d.mask root α then K y else 0 := by
      by_cases hm : d.mask root α
      · simp only [V, K, sourceRGRawMaskedInput, sourceRGOrderedMarkedChildren,
          Function.update_self, sourceRGRawSector, dite_eq_left True.intro, hm,
          and_true, ite_true, good]
      · simp only [V, sourceRGRawMaskedInput, hm, and_false, ite_false]
    unfold sourceRGRawLocalizedBilinearInput
    rw [Function.update_self, Function.update_self]
    simp only [← and_assoc]
    change (if good ∧ d.mask root α then K (x ∘ order) -
      sourceBilinearLocal K (x ∘ order) else 0) =
      V root α ((x ∘ order) ∘ order.symm) -
        sourceBilinearLocal (fun y => V root α (y ∘ order.symm)) (x ∘ order)
    simp only [hV]
    by_cases hm : good ∧ d.mask root α
    · simp only [hm, true_and, ite_true]
    · simp [hm, sourceBilinearLocal]
  · simp only [sourceRGRawLocalizedBilinearInput, Function.update_of_ne hj, V,
      sourceRGRawMaskedInput, sourceRGOrderedMarkedChildren]

/-- The one-retained alternatives of the marked Wick split provide the actual
owners and position identities required by the retained sampling estimate
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.markedBilinear_wickSector_withOwners
    {r : ℕ} (hr : 0 < r) (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (root : Fin (r + 1)) (order : Fin 2 ≃ Fin (d.family.words root).length)
    (α : Fin (d.family.words root).length → JetLeg)
    (hmask : d.mask root α) (hb : (α (order 0)).1.val % 2 = 0)
    (hw : (α (order 1)).1.val % 2 ≠ 0) :
    let first := (d.family.words root).get (order 0)
    let second := (d.family.words root).get (order 1)
    (∃ i l : Fin d.pairs,
      first = sourceBlackBlock d.pairs d.external i ∧
      second = sourceWhiteBlock d.pairs d.external l) ∨
    (∃ (contracted : Fin (d.pairs + d.pairs + d.external)) (slot : Fin d.external),
      d.family.owner contracted = root ∧
      d.family.owner (sourceRetainedBlock d.pairs d.external slot) = root ∧
      ∃ i : Fin d.pairs,
        (first = sourceBlackBlock d.pairs d.external i ∧
          second = sourceRetainedBlock d.pairs d.external slot ∧
          contracted = sourceBlackBlock d.pairs d.external i) ∨
        (first = sourceRetainedBlock d.pairs d.external slot ∧
          second = sourceWhiteBlock d.pairs d.external i ∧
          contracted = sourceWhiteBlock d.pairs d.external i)) := by
  intro first second
  have hfirst : d.family.owner first = root := d.family.support root _ (List.get_mem _ _)
  have hsecond : d.family.owner second = root := d.family.support root _ (List.get_mem _ _)
  rcases d.markedBilinear_wickSector hr h root order α hmask hb hw with
    hboth | ⟨i, slot, hi, hs⟩ | ⟨slot, i, hs, hi⟩
  · exact Or.inl hboth
  · exact Or.inr ⟨first, slot, hfirst, hs ▸ hsecond, i, Or.inl ⟨hi, hs, hi⟩⟩
  · exact Or.inr ⟨second, slot, hsecond, hs ▸ hfirst, i, Or.inr ⟨hs, hi, hi⟩⟩

end TiltedIsing.Impl.RG
