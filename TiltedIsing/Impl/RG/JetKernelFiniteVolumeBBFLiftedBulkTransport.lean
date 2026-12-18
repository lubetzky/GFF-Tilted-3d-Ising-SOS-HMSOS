-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedFixedOrder
import TiltedIsing.Impl.RG.JetKernelOneStepInputScaling
import Mathlib.Tactic

/-! # Restore the physical bulk row on a pinned lift -/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- The row-column identity permits a field multiplier depending on
the full occurrence, including its lattice position. The contraction
retains exactly the product of the surviving field multipliers. -/
theorem jetKernelOneStepContraction_occurrence_transport
    {L X : Type*} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (t : L × X → ℂ) (ht : ∀ l, t l ≠ 0)
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a
      (fun l m => (t l)⁻¹ * (t m)⁻¹ * g l m)
      (fun i β y => (∏ j, t (β j, y j)) * K i β y) α x =
      (∏ j, t (α j, x j)) * jetKernelOneStepContraction a g K α x := by
  unfold jetKernelOneStepContraction
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  have hp : jetKernelOneStepInputProduct a
      (fun i β y => (∏ j, t (β j, y j)) * K i β y)
      (jetKernelOneStepOccurrences z α x) =
      (((∏ i : Fin q, t (z (Fin.castAdd q i))) *
        ∏ i : Fin q, t (z (Fin.natAdd q i))) * ∏ j, t (α j, x j)) *
      jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) := by
    simp only [jetKernelOneStepInputProduct, Finset.prod_mul_distrib]
    rw [jetKernelOneStep_prod_occurrences a
      (fun j => t (jetKernelOneStepOccurrences z α x j))]
    simp only [jetKernelOneStepOccurrences, Fin.prod_univ_add,
      Fin.append_left, Fin.append_right]
  have hc := jetKernelOneStep_cumulant_row_column a heven
    (jetKernelOneStepCovariance g z)
    (fun i => (t (z (Fin.castAdd q i)))⁻¹)
    (fun j => (t (z (Fin.natAdd q j)))⁻¹)
  change _ = _ at hc
  change jetKernelOneStepInputProduct a _ _ *
    renormalizedVertexCumulant a
      (fun i j => (t (z (Fin.castAdd q i)))⁻¹ *
        (t (z (Fin.natAdd q j)))⁻¹ *
        jetKernelOneStepCovariance g z i j) = _
  rw [hp, hc]
  simp only [Finset.prod_inv_distrib]
  have hb : (∏ i : Fin q, t (z (Fin.castAdd q i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ht _)
  have hw : (∏ i : Fin q, t (z (Fin.natAdd q i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ht _)
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- Undo the unit Gram normalization and the periodic gauge on the
actual complete lattice row. The residual phase is exactly the one on
the retained external legs. -/
theorem JetKernelOneStepColorDatum.liftedContraction_eq_physical
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel p) (D : AdaptedInfraredCutoffData)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cGram : ℝ) (hs : 0 < s)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let c : ℂ := ((cGram * s : ℝ) : ℂ)
    let U := ((ρ ^ (d.pairs + d.pairs + d.external) *
      (Real.sqrt s) ^ (d.pairs + d.pairs + d.external) : ℝ) : ℂ)
    jetKernelOneStepNormalizedContraction a (finiteVolumeBBFLiftedUnitPairing D τ g s cGram)
        (d.liftedInput V τ ρ s) α x =
      (U * c⁻¹ ^ d.pairs * (s : ℂ) ^ jetWordOrder α) *
        (∏ j, χ (α j) (x j)) *
        jetKernelOneStepNormalizedContraction a (sourceRGShellPairing D g).value
          (jetKernelOneStepMaskedInput a d.mask V) α x := by
  intro a χ c U
  let t (l : JetLeg × (ℤ × ℤ)) := (s : ℂ) ^ l.1.2.order * χ l.1 l.2
  let H := (sourceRGShellPairing D g).value
  let K := jetKernelOneStepMaskedInput a d.mask V
  let M (i : Fin (r + 1)) : ℂ :=
    ((ρ ^ (d.degree i + 2) * (Real.sqrt s) ^ (d.degree i + 2) : ℝ) : ℂ)
  have hχ (l : JetLeg) (x : ℤ × ℤ) : χ l x ≠ 0 := by
    unfold χ
    split_ifs <;> exact (AddChar.val_isUnit _ _).ne_zero
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have ht (l : JetLeg × (ℤ × ℤ)) : t l ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hsC) (hχ _ _)
  have hG : finiteVolumeBBFLiftedUnitPairing D τ g s cGram =
      fun l m => c⁻¹ * ((t l)⁻¹ * (t m)⁻¹ * H l m) := by
    funext l m
    let w := infraredLabelFlavor l.1.1
    let w' := infraredLabelFlavor m.1.1
    let Δ := l.2 - m.2
    have htrans : H (l.1, Δ) (m.1, 0) = H l m := by
      simpa only [Δ, sub_eq_add_neg, add_neg_cancel] using
        (sourceRGShellPairing D g).translate (-m.2) l m
    change τ w Δ * (c⁻¹ * (((s : ℂ) ^ l.1.2.order)⁻¹ *
      ((s : ℂ) ^ m.1.2.order)⁻¹ * H (l.1, Δ) (m.1, 0))) = _
    rw [htrans]
    by_cases h : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧ w = w'
    · have hw := h.2.2
      have hm : ¬ m.1.1.val % 2 = 0 := by omega
      have hχl : χ l.1 l.2 = (τ w l.2)⁻¹ := by
        simp only [χ, ite_eq_left h.1, AddChar.inv_apply', w]
      have hχm : χ m.1 m.2 = τ w m.2 := by
        simp only [χ, ite_eq_right hm, hw, w']
      have hΔ : τ w Δ = τ w l.2 * (τ w m.2)⁻¹ := by
        change τ w (l.2 - m.2) = _
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
      rw [hΔ]
      dsimp only [t]
      rw [hχl, hχm]
      simp only [mul_inv_rev, inv_inv]
      ring
    · have h0 : H l m = 0 := by
        simpa only [w, w'] using
          (show (sourceRGShellPairing D g).value l m = 0 by
            unfold sourceRGShellPairing jetKernelOneStepShellPairingData jetKernelOneStepShellPairing
            exact ite_eq_right h)
      rw [h0]
      simp only [mul_zero]
  have hV : d.liftedInput V τ ρ s =
      fun i β y => M i * ((∏ j, t (β j, y j)) * K i β y) := by
    funext i β y
    rw [d.liftedInput_eq_masked V τ ρ s i β y]
    change _ = M i * ((∏ j, (s : ℂ) ^ (β j).2.order * χ (β j) (y j)) * K i β y)
    rw [Finset.prod_mul_distrib]
    simp only [M, d.length, χ, K, a, mul_assoc]
  have heven (i : Fin (r + 1)) : Even (a.words i).length := (d.length i).symm ▸ d.even i
  have hscale := jetKernelOneStepContraction_occurrence_transport (q := d.pairs) (n := d.external) a heven H K t ht α x
  have hnorm :
      jetKernelOneStepNormalizedContraction a
        (fun l m => (t l)⁻¹ * (t m)⁻¹ * H l m) (fun i β y => (∏ j, t (β j, y j)) * K i β y) α x =
        (∏ j, t (α j, x j)) * jetKernelOneStepNormalizedContraction a H K α x := by
    unfold jetKernelOneStepNormalizedContraction
    rw [hscale]
    ring
  rw [hG, hV, jetKernelOneStepNormalizedContraction_input_smul,
    jetKernelOneStepNormalizedContraction_pairing_smul a heven, hnorm]
  have hprod : ∏ i, M i = U := d.input_scalar_product ρ s
  rw [hprod]
  simp only [t, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, jetWordOrder]
  ring

/-- The signed image sum of a selected lattice row carries only its
retained phases after restoring the field factors. -/
theorem JetKernelOneStepColorDatum.periodizedSelected_eq_physical_lift_sum
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → JetKernel p) (D : AdaptedInfraredCutoffData)
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cGram : ℝ) (hs : 0 < s)
    (α : Fin d.external → JetLeg) (x : Fin d.external → (ℤ × ℤ) ⧸ Γ)
    (pin : Fin d.external) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let c : ℂ := ((cGram * s : ℝ) : ℂ)
    let U := ((ρ ^ (d.pairs + d.pairs + d.external) *
      (Real.sqrt s) ^ (d.pairs + d.pairs + d.external) : ℝ) : ℂ)
    finiteVolumeBBFPeriodizedSelected Γ (q := d.pairs) a pin (d.liftedInput V τ ρ s)
      (finiteVolumeBBFLiftedUnitPairing D τ g s cGram) α x =
      (U * c⁻¹ ^ d.pairs * (s : ℂ) ^ jetWordOrder α) *
      ∑' y : {y : Fin d.external → ℤ × ℤ // y pin = 0 ∧ ∀ i, (y i : (ℤ × ℤ) ⧸ Γ) = x i},
        (∏ j, χ (α j) (y.val j)) *
          jetKernelOneStepNormalizedContraction a (sourceRGShellPairing D g).value
            (jetKernelOneStepMaskedInput a d.mask V) α y.val := by
  intro a χ c U
  unfold finiteVolumeBBFPeriodizedSelected
  rw [← tsum_mul_left]
  apply tsum_congr
  intro y
  exact (d.liftedContraction_eq_physical V D τ g ρ s cGram hs α y.val).trans
    (mul_assoc _ _ _)

/-- A pinned bulk image sum splits the retained phases into the
fixed quotient gauge and the prescribed boundary characters. -/
theorem finiteVolumeBBF_pinned_lift_tsum_eq_periodization
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {n : ℕ}
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → (ℤ × ℤ) ⧸ Γ)
    (F : (Fin (n + 2) → ℤ × ℤ) → ℂ) :
    let Q := (ℤ × ℤ) ⧸ Γ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let phase (j : Fin (n + 1)) := (χ (α j.succ)).compAddMonoidHom Γ.subtype
    let Y := {y : Fin (n + 2) → ℤ × ℤ // y 0 = 0 ∧ ∀ i, (y i : Q) = Fin.cons (α := fun _ => Q) 0 x i}
    (∑' y : Y, (∏ j, χ (α j) (y.val j)) * F y.val) =
      (∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j)) *
        finiteVolumeRelativePeriodization Γ phase (fun y => F (Fin.cons 0 y)) x := by
  intro Q χ phase Y
  let X := Fin (n + 1) → Γ
  let w (γ : X) : Fin (n + 2) → ℤ × ℤ :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (x, γ))
  let E : X ≃ Y := {
    toFun := fun γ => ⟨w γ, rfl, fun i => Fin.cases
      (by simp only [w, Fin.cons_zero, QuotientAddGroup.mk_zero])
      (fun j => infraredTorusImageEquiv_quotient Γ (x j) (γ j)) i⟩
    invFun := fun y j => ((infraredTorusImageEquiv Γ).symm (y.val j.succ)).2
    left_inv := by
      intro γ
      funext j
      change ((infraredTorusImageEquiv Γ).symm (infraredTorusImageEquiv Γ (x j, γ j))).2 = γ j
      rw [Equiv.symm_apply_apply]
    right_inv := by
      intro y
      apply Subtype.ext
      funext i
      refine Fin.cases (by exact y.property.1.symm) (fun j => ?_) i
      let e := (infraredTorusImageEquiv Γ).symm (y.val j.succ)
      have hw := (infraredTorusImageEquiv Γ).apply_symm_apply (y.val j.succ)
      have hx : e.1 = x j := by
        rw [← infraredTorusImageEquiv_quotient Γ e.1 e.2]
        exact (congrArg (fun z : ℤ × ℤ => (z : Q)) hw).trans (y.property.2 j.succ)
      change infraredTorusImageEquiv Γ (x j, e.2) = y.val j.succ
      rw [← hx]
      exact hw }
  rw [← E.tsum_eq (fun y : Y => (∏ j, χ (α j) (y.val j)) * F y.val),
    finiteVolumeRelativePeriodization, ← tsum_mul_left]
  apply tsum_congr
  intro γ
  change (∏ j, χ (α j) (w γ j)) * F (w γ) =
    (∏ j, finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j)) *
      ((∏ j, phase j (γ j)) * F (w γ))
  rw [Fin.prod_univ_succ, show w γ 0 = 0 from rfl, AddChar.map_zero_eq_one,
    one_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
  apply congrArg (fun c : ℂ => c * F (w γ))
  apply Finset.prod_congr rfl
  intro j _
  change χ (α j.succ) (infraredTorusImageEquiv Γ (x j, γ j)) =
    finiteVolumeBBFLegGauge Γ τ (α j.succ).1 (x j) * χ (α j.succ) (γ j).val
  rw [infraredTorusImageEquiv_add, AddChar.map_add_eq_mul]
  unfold χ finiteVolumeBBFLegGauge
  split_ifs <;> simp only [AddChar.inv_apply']

end TiltedIsing.Impl.RG
