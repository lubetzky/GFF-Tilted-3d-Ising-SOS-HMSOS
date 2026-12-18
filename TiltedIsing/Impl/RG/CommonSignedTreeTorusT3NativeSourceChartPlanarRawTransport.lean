-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedChild
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedBulkTransport
import TiltedIsing.Impl.RG.JetKernelOneStepInputScaling
import Mathlib.Tactic

/-! # Removing the unit Gram and leg factors from absolute planar inputs -/

public section

namespace TiltedIsing.Impl.RG

open Classical

private theorem rawKernel_value_cast (V : SourceRGRawKernel) {n m : ℕ}
    (e : m = n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    V m (a ∘ Fin.cast e) (x ∘ Fin.cast e) = V n a x := by
  subst m
  rfl

/-- The lifted absolute inputs transport a selected raw contraction with
the original mask. The retained leg phases and the engineering factors
are explicit. This allows arbitrary mixtures of raw bulk and source inputs. -/
theorem JetKernelOneStepColorDatum.liftedSourcedContraction_eq_raw
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → SourceRGRawKernel) (D : AdaptedInfraredCutoffData)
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
        (fun i => d.liftedSourcedInput (fun n => V i (n + 2)) χ ρ s i) α x =
      (U * c⁻¹ ^ d.pairs * (s : ℂ) ^ jetWordOrder α) *
        (∏ j, χ (α j) (x j)) *
        jetKernelOneStepNormalizedContraction a (sourceRGShellPairing D g).value
          (sourceRGRawMaskedInput a d.mask V) α x := by
  intro a χ c U
  let t (l : JetLeg × (ℤ × ℤ)) := (s : ℂ) ^ l.1.2.order * χ l.1 l.2
  let H := (sourceRGShellPairing D g).value
  let K := sourceRGRawMaskedInput a d.mask V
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
  have hV : (fun i => d.liftedSourcedInput (fun n => V i (n + 2)) χ ρ s i) =
      fun i β y => M i * ((∏ j, t (β j, y j)) * K i β y) := by
    funext i β y
    let E := finCongr (d.length i)
    let β' := β ∘ E.symm
    let y' := y ∘ E.symm
    have hm : jetKernelOneStepWordColorMask (d.color i) β' ↔ d.mask i β := by
      unfold jetKernelOneStepWordColorMask JetKernelOneStepColorDatum.mask
      change (∀ j, ((β (E.symm j)).1.val % 2 = 0 ↔ d.color i j = true)) ↔
        ∀ j, ((β j).1.val % 2 = 0 ↔ d.color i (E j) = true)
      constructor
      · intro h j
        simpa only [E.symm_apply_apply] using h (E j)
      · intro h j
        simpa only [E.apply_symm_apply] using h (E.symm j)
    have hv : V i (d.degree i + 2) β' y' = V i (d.family.words i).length β y :=
      rawKernel_value_cast (V i) (d.length i).symm β y
    change (if jetKernelOneStepWordColorMask (d.color i) β' then
      M i * (∏ j, (s : ℂ) ^ (β' j).2.order) *
        ((∏ j, χ (β' j) (y' j)) * V i (d.degree i + 2) β' y') else 0) = _
    by_cases h : d.mask i β
    · rw [if_pos (hm.mpr h), hv]
      simp only [K, a, sourceRGRawMaskedInput, if_pos h]
      have hp : (∏ j, t (β' j, y' j)) = ∏ j, t (β j, y j) :=
        Equiv.prod_comp E.symm (fun j => t (β j, y j))
      calc
        _ = M i * ((∏ j, t (β' j, y' j)) * V i (d.family.words i).length β y) := by
          simp only [t, Finset.prod_mul_distrib]
          ring
        _ = _ := congrArg (fun z => M i * (z * V i (d.family.words i).length β y)) hp
    · simp [K, sourceRGRawMaskedInput, h, hm]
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

end TiltedIsing.Impl.RG
