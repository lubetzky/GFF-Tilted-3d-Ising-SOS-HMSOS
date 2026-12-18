-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedChart
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedBulkTransport
import Mathlib.Algebra.Module.Torsion.Free

/-! # Occurrence gauge for unpinned sourced rows -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The unpinned image sum in the periodic gauge is absolutely convergent.
The image characters in the twisted row come from the ambient leg
characters, leaving the product of their coset-representative values. -/
theorem sourcedRow_gauged_lifts_hasSum {ι : Type*} [Fintype ι]
    (Γ : AddSubgroup (ℤ × ℤ)) (χ : ι → AddChar (ℤ × ℤ) ℂ)
    (hχ : ∀ i y, ‖χ i y‖ = 1)
    (K : (ι → ℤ × ℤ) → ℂ) (hK : Summable (fun y => ‖K y‖))
    (x : ι → Q[Γ]) :
    let Y := {y : ι → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i}
    let F (y : Y) := (∏ i, χ i (y.val i)) * K y.val
    Summable (fun y : Y => ‖F y‖) ∧ HasSum F
      ((∏ i, χ i (infraredTorusImageEquiv Γ (x i, 0))) *
        finiteVolumeRelativePeriodization Γ
          (fun i => (χ i).compAddMonoidHom Γ.subtype) K x) := by
  intro Y F
  have hnorm : Summable (fun y : Y => ‖F y‖) := by
    refine (hK.comp_injective (Subtype.val_injective :
      Function.Injective (Subtype.val : Y → _))).congr (fun y => ?_)
    simp only [Function.comp_apply, F, norm_mul, norm_prod, hχ, Finset.prod_const_one, one_mul]
  refine ⟨hnorm, ?_⟩
  let w (γ : ι → Γ) (i : ι) := infraredTorusImageEquiv Γ (x i, γ i)
  let E : (ι → Γ) ≃ Y :=
    { toFun := fun γ => ⟨w γ, fun i => infraredTorusImageEquiv_quotient Γ (x i) (γ i)⟩
      invFun := fun y i => ((infraredTorusImageEquiv Γ).symm (y.val i)).2
      left_inv := by
        intro γ
        funext i
        simp only [w, Equiv.symm_apply_apply]
      right_inv := by
        intro y
        apply Subtype.ext
        funext i
        let p := (infraredTorusImageEquiv Γ).symm (y.val i)
        have hp : infraredTorusImageEquiv Γ p = y.val i :=
          (infraredTorusImageEquiv Γ).apply_symm_apply _
        have hq : p.1 = x i := by
          rw [← infraredTorusImageEquiv_quotient Γ p.1 p.2]
          exact (congrArg (fun z : ℤ × ℤ => (z : Q[Γ])) hp).trans (y.property i)
        change infraredTorusImageEquiv Γ (x i, p.2) = y.val i
        rw [← hq]
        exact hp }
  let value := (∏ i, χ i (infraredTorusImageEquiv Γ (x i, 0))) *
    finiteVolumeRelativePeriodization Γ (fun i => (χ i).compAddMonoidHom Γ.subtype) K x
  change HasSum F value
  suffices hval : (∑' y, F y) = value by
    rw [← hval]
    exact (Summable.of_norm hnorm).hasSum
  unfold value
  rw [← E.tsum_eq F, finiteVolumeRelativePeriodization, ← tsum_mul_left]
  apply tsum_congr
  intro γ
  change (∏ i, χ i (w γ i)) * K (w γ) =
    (∏ i, χ i (infraredTorusImageEquiv Γ (x i, 0))) *
      ((∏ i, χ i (γ i).val) * K (w γ))
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (fun p : ℂ => p * K (w γ))
  apply Finset.prod_congr rfl
  intro i _
  change χ i (infraredTorusImageEquiv Γ (x i, γ i)) = _
  rw [infraredTorusImageEquiv_add, AddChar.map_add_eq_mul]

/-- Occurrence transport leaves precisely the surviving leg characters in
the normalized output. Summing those lifts gives the physical periodized
output in the quotient gauge. -/
theorem sourcedNormalizedContraction_gauged_lifts_hasSum {L : Type*} {r q n : ℕ}
    (Γ : AddSubgroup (ℤ × ℤ))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × (ℤ × ℤ)) → (L × (ℤ × ℤ)) → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (χ : L → AddChar (ℤ × ℤ) ℂ) (hχ : ∀ l y, ‖χ l y‖ = 1)
    (α : Fin n → L) (x : Fin n → Q[Γ])
    (hK : Summable (fun y => ‖jetKernelOneStepNormalizedContraction a g K α y‖)) :
    let Y := {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i}
    HasSum (fun y : Y => jetKernelOneStepNormalizedContraction a
      (fun l m => (χ l.1 l.2)⁻¹ * (χ m.1 m.2)⁻¹ * g l m)
      (fun i β w => (∏ j, χ (β j) (w j)) * K i β w) α y.val)
      ((∏ i, χ (α i) (infraredTorusImageEquiv Γ (x i, 0))) *
        finiteVolumeRelativePeriodization Γ
          (fun i => (χ (α i)).compAddMonoidHom Γ.subtype)
          (jetKernelOneStepNormalizedContraction a g K α) x) := by
  intro Y
  have hz (l : L × (ℤ × ℤ)) : χ l.1 l.2 ≠ 0 := (AddChar.val_isUnit _ _).ne_zero
  refine (sourcedRow_gauged_lifts_hasSum Γ (fun i => χ (α i))
    (fun i => hχ (α i)) _ hK x).2.congr_fun (fun y => ?_)
  unfold jetKernelOneStepNormalizedContraction
  rw [jetKernelOneStepContraction_occurrence_transport a heven g K
    (fun l => χ l.1 l.2) hz α y.val]
  ring

/-- The pinned bulk row cannot be replaced by an absolute lift sum of a
nonzero translation-invariant row, even after multiplication by unit
characters. Each simultaneous period translate has the same mass. -/
theorem bulkRow_not_summable_on_unpinned_lifts {ι : Type*} [Nonempty ι]
    (Γ : AddSubgroup (ℤ × ℤ)) (γ : Γ) (hγ : γ ≠ 0)
    (K : (ι → ℤ × ℤ) → ℂ)
    (hK : ∀ t y, ‖K (fun i => y i + t)‖ = ‖K y‖)
    (y : ι → ℤ × ℤ) (hy : K y ≠ 0) :
    ¬ Summable (fun v : {v : ι → ℤ × ℤ // ∀ i, (v i : Q[Γ]) = (y i : Q[Γ])} =>
      ‖K v.val‖) := by
  classical
  intro hs
  let Y := {v : ι → ℤ × ℤ // ∀ i, (v i : Q[Γ]) = (y i : Q[Γ])}
  let f (k : ℤ) : Y := ⟨fun i => y i + (k • γ : Γ).val, fun i => by
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr (k • γ).property,
      add_zero]⟩
  have hf : Function.Injective f := by
    intro k l h
    let i : ι := Classical.choice ‹Nonempty ι›
    have heq : y i + k • γ.val = y i + l • γ.val :=
      congrFun (congrArg Subtype.val h) i
    apply smul_left_injective ℤ (show γ.val ≠ 0 from fun h0 => hγ (Subtype.ext h0))
    exact add_left_cancel heq
  have hc : Summable (fun _ : ℤ => ‖K y‖) := by
    exact (hs.comp_injective hf).congr (fun k => hK (k • γ).val y)
  haveI : Finite ℤ := Finite.of_summable_const (norm_pos_iff.mpr hy) hc
  exact not_finite ℤ

end TiltedIsing.Impl.RG
