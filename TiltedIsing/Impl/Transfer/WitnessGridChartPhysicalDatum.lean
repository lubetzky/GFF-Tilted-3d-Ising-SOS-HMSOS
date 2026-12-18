-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartSelectedDatum
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.JetKernelPretrimComparison
import Mathlib.Tactic

/-! # Selected shell transport from primitive planar bounds -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.Transfer
open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem phase_pinnedSummable
    (Γ : AddSubgroup (ℤ × ℤ)) {m n : ℕ} (hd : m = n + 2)
    (pin : Fin m) (hpin : pin.val = 0) (a : Fin (n + 2) → JetLeg)
    (χ : JetLeg → ℤ × ℤ → ℂ) (hχ : ∀ l z, ‖χ l z‖ = 1)
    (F : (Fin m → ℤ × ℤ) → ℂ)
    (h : Summable (fun z : {z : Fin m → ℤ × ℤ // z pin = 0} => ‖F z.val‖))
    (x : Fin (n + 1) → Q[Γ]) :
    Summable (fun z : {z : Fin (n + 1) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} =>
      (∏ j, χ (a j) ((Fin.cons (α := fun _ => ℤ × ℤ) 0 z.val) j)) * F ((Fin.cons (α := fun _ => ℤ × ℤ) 0 z.val) ∘ Fin.cast hd)) := by
  let X := {z : Fin (n + 1) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}
  let e : X → {z : Fin m → ℤ × ℤ // z pin = 0} :=
    fun z => ⟨(Fin.cons (α := fun _ => ℤ × ℤ) 0 z.val) ∘ Fin.cast hd, by
      have hp : Fin.cast hd pin = 0 := Fin.ext hpin
      simp only [Function.comp_apply, hp, Fin.cons_zero]⟩
  have he : Function.Injective e := by
    intro u v huv
    apply Subtype.ext
    funext j
    have hj := congrFun (congrArg Subtype.val huv) (Fin.cast hd.symm j.succ)
    simpa only [e, Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq, Fin.cons_succ] using hj
  apply Summable.of_norm
  simpa only [e, Function.comp_def, norm_mul, norm_prod, hχ, Finset.prod_const_one,
    one_mul] using h.comp_injective he

private theorem physicalDatum_finiteAt
    (D : AdaptedInfraredCutoffData) {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel D.shell.p)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ s c₁ cΓ : ℝ)
    (hρ : 0 < ρ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D g) κ s c₁ cΓ)
    (hV : ∀ i, (V i).FiniteAt κ ρ s) :
    (((JetKernel.oneStepColorContraction (sourceRGShellPairing D g) (r + 1) d V).smul
      (((r + 1).factorial : ℂ)⁻¹)).normalize ζ).FiniteAt κ ρ (s / 2) := by
  letI := S.normedGroup
  letI := S.innerSpace
  apply JetKernel.finiteAt_half_of_pretrimNorm_lt_top S.kappa_nonneg S.scale_pos.le
  exact (d.normalized_pretrimNorm_le _ S.left S.right κ ρ s c₁ cΓ ζ hρ S.kappa_nonneg
    S.scale_pos S.line_pos.le S.gram_pos hζ S.gram S.left_bound S.right_bound
    S.line_summable S.line_bound V hV).trans_lt ENNReal.ofReal_lt_top

/-- The physical shell controls both absolute convergence of the
ordered image row and the norm of its normalized alternating datum. -/
theorem witnessGridChartAlternating_selectedDatum
    (D : AdaptedInfraredCutoffData) {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel D.shell.p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (κ ρ s c₁ cΓ cGram : ℝ) (hρ : 0 < ρ) (hc : 0 < cGram)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D g) κ s c₁ cΓ)
    (hV : ∀ i, (V i).FiniteAt κ ρ s) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase := fun (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) =>
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    let B := ((JetKernel.oneStepColorContraction (sourceRGShellPairing D g) (r + 1) d V).smul
      (((r + 1).factorial : ℂ)⁻¹)).normalize ζ
    ∀ (hτ : ∀ w x, ‖τ w x‖ = 1) (hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1),
    ∃ hB : B.FiniteAt κ ρ (s / 2),
      let P := finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ S.scale_pos ζ r d.pairs
        d.nonconstant (finiteVolumeBBFPeriodizedSelected Γ (q := d.pairs) (n := d.external)
          d.family ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le d.nonconstant)⟩ (d.liftedInput V τ ρ s)
          (finiteVolumeBBFLiftedUnitPairing D τ g s cGram))
      witnessGridChartAlternating Γ τ hτ κ ρ (s / 2) hρ (by exact half_pos S.scale_pos) P =
        B.periodizedChart Γ phase hphase κ ρ (s / 2) S.kappa_nonneg hρ
          (by exact half_pos S.scale_pos) hB := by
  intro τ χ phase B hτ hphase
  letI := S.normedGroup
  letI := S.innerSpace
  have hB : B.FiniteAt κ ρ (s / 2) := physicalDatum_finiteAt D d V g κ ρ s c₁ cΓ hρ ζ hζ S hV
  refine ⟨hB, ?_⟩
  let n := d.external - 2
  have hd : d.external = n + 2 := (Nat.sub_add_cancel d.nonconstant).symm
  have hχ (l : JetLeg) (z : ℤ × ℤ) : ‖χ l z‖ = 1 := by
    unfold χ
    split_ifs
    · rw [AddChar.inv_apply, hτ]
    · exact hτ _ _
  let H := sourceRGShellPairing D g
  let input := jetKernelOneStepMaskedInput d.family d.mask V
  have hsum (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
      Summable (fun z : {z : Fin (n + 1) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} =>
        (∏ j, χ (a j) ((Fin.cons (α := fun _ => ℤ × ℤ) 0 z.val) j)) *
        jetKernelOneStepNormalizedContraction d.family H.value input (a ∘ Fin.cast hd)
          ((Fin.cons 0 z.val) ∘ Fin.cast hd)) := by
    let pin : Fin d.external := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le d.nonconstant)⟩
    exact phase_pinnedSummable Γ hd pin rfl a (fun l z => χ l z) hχ
      (jetKernelOneStepNormalizedContraction d.family H.value input (a ∘ Fin.cast hd))
      (witnessGridDatum_orderedPinned_summable d H S.left S.right κ ρ s c₁ cΓ hρ
        S.kappa_nonneg S.scale_pos S.line_pos.le S.gram_pos S.gram S.left_bound S.right_bound
        S.line_summable S.line_bound V hV (a ∘ Fin.cast hd)) x
  exact witnessGridChartAlternating_selectedDatum_of_summable D d hd V Γ θ g κ ρ s cGram
    S.kappa_nonneg hρ S.scale_pos hc ζ hsum hτ hphase hB

end TiltedIsing.Impl.Transfer
