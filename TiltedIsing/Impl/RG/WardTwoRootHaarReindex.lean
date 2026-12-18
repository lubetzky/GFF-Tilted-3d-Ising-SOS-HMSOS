-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- A permutation that fixes the first two locations only changes the
order of the integrated coordinates under the product measure. -/
theorem wardTwoRoot_lintegral_reindex
    {G : Type*} [MeasurableSpace G] (μ : Measure G) [SigmaFinite μ]
    {n : ℕ} (x y : G) (σ : Fin (n+2) ≃ Fin (n+2))
    (hσ₀ : σ 0 = 0) (hσ₁ : σ 1 = 1)
    (F : (Fin (n+2) → G) → ℝ≥0∞) (hF : Measurable F) :
    let tr (z : Fin n → G) := Fin.cons (α := fun _ => G) x (Fin.cons (α := fun _ => G) y z)
    (∫⁻ z, F (tr z ∘ σ.symm) ∂Measure.pi (fun _ : Fin n => μ)) =
      ∫⁻ z, F (tr z) ∂Measure.pi (fun _ : Fin n => μ) := by
  intro tr
  let I := {i : Fin (n+2) // 2 ≤ i.val}
  let inc (i : Fin n) : I := ⟨i.succ.succ, by simp only [Fin.val_succ]; omega⟩
  let e : Fin n ≃ I := Equiv.ofBijective inc ⟨by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun t : I => t.val.val) h
    change i.val+1+1 = j.val+1+1 at hh
    omega, by
    intro i
    refine ⟨⟨i.val.val - 2, by have := i.property; have := i.val.isLt; omega⟩, ?_⟩
    apply Subtype.ext
    apply Fin.ext
    change i.val.val - 2 + 1 + 1 = i.val.val
    have := i.property
    omega⟩
  have hMem (i : Fin (n+2)) : 2 ≤ i.val ↔ i ≠ 0 ∧ i ≠ 1 := by
    have h₀ : i = 0 ↔ i.val = 0 := Fin.ext_iff
    have h₁ : i = 1 ↔ i.val = 1 := by rw [Fin.ext_iff, Fin.val_one]
    rw [ne_eq, ne_eq, h₀, h₁]
    omega
  have hσ (i : Fin (n+2)) : 2 ≤ i.val ↔ 2 ≤ (σ i).val := by
    rw [hMem, hMem]
    constructor
    · rintro ⟨h₀,h₁⟩
      exact ⟨fun h => h₀ (σ.injective (h.trans hσ₀.symm)), fun h => h₁ (σ.injective (h.trans hσ₁.symm))⟩
    · rintro ⟨h₀,h₁⟩
      exact ⟨fun h => h₀ ((congrArg σ h).trans hσ₀), fun h => h₁ ((congrArg σ h).trans hσ₁)⟩
  let p := (e.trans (σ.subtypeEquiv hσ)).trans e.symm
  have hp (i : Fin n) : σ (p.symm i).succ.succ = i.succ.succ := by
    have hh := congrArg Subtype.val (e.apply_symm_apply ((σ.subtypeEquiv hσ) (e (p.symm i))))
    change (e (p (p.symm i))).val = σ (p.symm i).succ.succ at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh.symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => G) p
  have hE := measurePreserving_piCongrLeft (fun _ : Fin n => μ) p
  have htr : Measurable tr := by
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa only [tr, Fin.cons_zero] using measurable_const (a := x)
    · refine Fin.cases ?_ (fun j => ?_) l
      · simpa only [tr, Fin.cons_succ, Fin.cons_zero] using measurable_const (a := y)
      · simpa only [tr, Fin.cons_succ] using measurable_pi_apply j
  have hEq (z : Fin n → G) : tr z ∘ σ.symm = tr (E z) := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · have hh : σ.symm 0 = 0 := σ.symm_apply_eq.mpr hσ₀.symm
      simp only [Function.comp_apply, hh, tr, Fin.cons_zero]
    · refine Fin.cases ?_ (fun j => ?_) l
      · have hh : σ.symm 1 = 1 := σ.symm_apply_eq.mpr hσ₁.symm
        change tr z (σ.symm 1) = tr (E z) 1
        rw [hh]
        rfl
      · have hh : σ.symm j.succ.succ = (p.symm j).succ.succ :=
          σ.symm_apply_eq.mpr (hp j).symm
        simp only [Function.comp_apply, hh, tr, Fin.cons_succ, E]
        have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G) p z (p.symm j)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
  simp_rw [hEq]
  exact hE.lintegral_comp (hF.comp htr)

end TiltedIsing.Impl.RG.Weak51.WardMerger
