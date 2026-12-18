-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedChild
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedBulkTransport
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedWord
import Mathlib.Tactic

/-! # Removing Gram and leg factors from the complete planar word -/

public section

namespace TiltedIsing.Impl.RG

open Classical

private theorem rawKernel_value_cast (V : SourceRGRawKernel) {n m : ℕ}
    (e : m = n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    V m (a ∘ Fin.cast e) (x ∘ Fin.cast e) = V n a x := by
  subst m
  rfl

/-- Undo Gram and leg normalization before summing the raw fast sites.
The nonzero scalar depends on the retained word and is constant over the
internal occurrence slots. -/
theorem JetKernelOneStepColorDatum.liftedSourcedWord_eq_raw
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : Fin (r + 1) → SourceRGRawKernel) (D : AdaptedInfraredCutoffData)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cGram : ℝ) (hs : 0 < s)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :
    let a : GaussianOccurrenceFamily (Fin (r + 1)) (d.pairs + d.pairs + d.external) := d.family
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let c : ℂ := ((cGram * s : ℝ) : ℂ)
    let U := ((ρ ^ (d.pairs + d.pairs + d.external) *
      (Real.sqrt s) ^ (d.pairs + d.pairs + d.external) : ℝ) : ℂ)
    finiteVolumeBBFLiftedWordBulk a
      (fun i => d.liftedSourcedInput (fun n => V i (n + 2)) χ ρ s i)
      (finiteVolumeBBFLiftedUnitPairing D τ g s cGram)
      (jetKernelOneStepOccurrences z α x) =
      (U * c⁻¹ ^ d.pairs * (s : ℂ) ^ jetWordOrder α) *
        (∏ j, χ (α j) (x j)) *
        finiteVolumeBBFLiftedWordBulk a (sourceRGRawMaskedInput a d.mask V)
          (sourceRGShellPairing D g).value (jetKernelOneStepOccurrences z α x) := by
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
  let b (i : Fin d.pairs) := t (z (Fin.castAdd d.pairs i))
  let w (i : Fin d.pairs) := t (z (Fin.natAdd d.pairs i))
  let E := jetKernelOneStepOccurrences z α x
  have hp : jetKernelOneStepInputProduct a
      (fun i β y => M i * ((∏ j, t (β j, y j)) * K i β y)) E =
      U * (((∏ i, b i) * ∏ i, w i) * ∏ j, t (α j, x j)) *
        jetKernelOneStepInputProduct a K E := by
    simp only [jetKernelOneStepInputProduct, Finset.prod_mul_distrib]
    rw [d.input_scalar_product ρ s,
      jetKernelOneStep_prod_occurrences a (fun i => t (E i))]
    simp only [E, b, w, jetKernelOneStepOccurrences, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right]
    ring
  let C := jetKernelOneStepCovariance H z
  have hc := jetKernelOneStep_cumulant_row_column a heven C
    (fun i => c⁻¹ * (b i)⁻¹) (fun j => (w j)⁻¹)
  have hCov : jetKernelOneStepCovariance
      (fun l m => c⁻¹ * ((t l)⁻¹ * (t m)⁻¹ * H l m)) z =
      fun i j => (c⁻¹ * (b i)⁻¹) * (w j)⁻¹ * C i j := by
    ext i j
    change c⁻¹ * ((b i)⁻¹ * (w j)⁻¹ * C i j) = _
    ring
  unfold finiteVolumeBBFLiftedWordBulk
  simp only [jetKernelOneStepOccurrences, Fin.append_left] at ⊢
  change jetKernelOneStepInputProduct a _ E *
    renormalizedVertexCumulant a (jetKernelOneStepCovariance _ z) = _
  rw [hG, hV, hp, hCov, hc]
  have hb : (∏ i, b i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => ht _)
  have hw : (∏ i, w i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => ht _)
  simp only [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hExt : (∏ j, t (α j, x j)) =
      (s : ℂ) ^ jetWordOrder α * ∏ j, χ (α j) (x j) := by
    simp only [t, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, jetWordOrder]
  rw [hExt]
  field_simp
  simp only [K, E, C, H, jetKernelOneStepOccurrences]
  ring

private theorem summable_completeWord_of_fibres
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {N : ℕ}
    (f : (Fin N → JetLeg × (ℤ × ℤ)) → ℂ)
    (hF : ∀ w, Summable (fun v : SourcedWordFiber Γ w => ‖f v.val‖)) :
    Summable (fun v => ‖f v‖) := by
  let P (v : JetLeg × (ℤ × ℤ)) := (v.1, (v.2 : (ℤ × ℤ) ⧸ Γ))
  let L := Equiv.sigmaFiberEquiv (fun v : Fin N → JetLeg × (ℤ × ℤ) => P ∘ v)
  exact L.summable_iff.mp ((summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨hF, Summable.of_finite⟩)

private theorem summable_norm_of_const_mul_at_injection
    {X Y : Type*} (f : Y → ℂ) (raw : X → ℂ) (lift : X → Y) (b : ℂ)
    (hF : Summable fun y => ‖f y‖) (hLift : Function.Injective lift) (hb : b ≠ 0)
    (he : ∀ x, f (lift x) = b * raw x) : Summable (fun x => ‖raw x‖) := by
  refine ((hF.comp_injective hLift).div_const ‖b‖).congr fun x => ?_
  change ‖f (lift x)‖ / ‖b‖ = ‖raw x‖
  rw [he, norm_mul, mul_comm, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hb)]

private theorem completeWord_scalar_ne_zero {q n : ℕ}
    (ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg)
    (χ : JetLeg → (ℤ × ℤ) → ℂ) (hχ : ∀ l y, χ l y ≠ 0)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let c : ℂ := ((cg * s : ℝ) : ℂ)
    let U : ℂ := ((ρ ^ (q + q + n) * (Real.sqrt s) ^ (q + q + n) : ℝ) : ℂ)
    (U * c⁻¹ ^ q * (s : ℂ) ^ jetWordOrder α) * (∏ j, χ (α j) (x j)) ≠ 0 := by
  intro c U
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hcg hs).ne'
  have hU : U ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (pow_ne_zero _ hρ.ne') (pow_ne_zero _ (Real.sqrt_pos.2 hs).ne'))
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hU (pow_ne_zero _ (inv_ne_zero hc)))
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => hχ _ _))

private theorem summable_fastWord_of_fibres
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {q n : ℕ}
    (f raw : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (b : ℂ)
    (hb : b ≠ 0)
    (hF : ∀ w, Summable (fun v : SourcedWordFiber Γ w => ‖f v.val‖))
    (he : ∀ z, f (jetKernelOneStepOccurrences z α x) =
      b * raw (jetKernelOneStepOccurrences z α x)) :
    Summable (fun z : Fin (q + q) → JetLeg × (ℤ × ℤ) =>
      ‖raw (jetKernelOneStepOccurrences z α x)‖) := by
  let embed (z : Fin (q + q) → JetLeg × (ℤ × ℤ)) :=
    jetKernelOneStepOccurrences z α x
  have hi : Function.Injective embed := by
    intro z w heq
    funext i
    simpa only [embed, jetKernelOneStepOccurrences, Fin.append_left] using
      congrFun heq (Fin.castAdd n i)
  exact summable_norm_of_const_mul_at_injection f (raw ∘ embed) embed b
    (summable_completeWord_of_fibres Γ f hF) hi hb he

/-- Finite quotient words partition the complete lifted rows. Restricting
to one specified retained lift then gives the summable raw fast-site row. -/
theorem JetKernelOneStepColorDatum.rawFastRows_summable_of_liftFibres
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (V : Fin (r + 1) → SourceRGRawKernel) (D : AdaptedInfraredCutoffData)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (ρ s cg : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcg : 0 < cg) :
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let K i := d.liftedSourcedInput (fun n => V i (n + 2)) χ ρ s i
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    (∀ w, Summable (fun v : SourcedWordFiber Γ w =>
      ‖finiteVolumeBBFLiftedWordBulk (q := d.pairs) (n := d.external) d.family K G v.val‖)) →
    ∀ (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ),
      Summable (fun z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ) =>
        ‖jetKernelOneStepInputProduct (N := d.pairs + d.pairs + d.external) d.family (sourceRGRawMaskedInput d.family d.mask V)
          (jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) z α x) *
          renormalizedVertexCumulant (q := d.pairs) (n := d.external) d.family
            (jetKernelOneStepCovariance (q := d.pairs) (sourceRGShellPairing D g).value z)‖) := by
  intro χ K G hF α x
  let c : ℂ := ((cg * s : ℝ) : ℂ)
  let U : ℂ := ((ρ ^ (d.pairs + d.pairs + d.external) *
    (Real.sqrt s) ^ (d.pairs + d.pairs + d.external) : ℝ) : ℂ)
  let b := (U * c⁻¹ ^ d.pairs * (s : ℂ) ^ jetWordOrder α) *
    (∏ j, χ (α j) (x j))
  have hχ (l : JetLeg) (y : ℤ × ℤ) : χ l y ≠ 0 := by
    dsimp only [χ]
    split_ifs <;> exact (AddChar.val_isUnit _ _).ne_zero
  have hb : b ≠ 0 :=
    completeWord_scalar_ne_zero (q := d.pairs) ρ s cg hρ hs hcg (fun l y => χ l y) hχ α x
  let raw := finiteVolumeBBFLiftedWordBulk (q := d.pairs) (n := d.external)
    d.family (sourceRGRawMaskedInput d.family d.mask V) (sourceRGShellPairing D g).value
  let f := finiteVolumeBBFLiftedWordBulk (q := d.pairs) (n := d.external) d.family K G
  have h := summable_fastWord_of_fibres Γ f raw α x b hb hF
    (d.liftedSourcedWord_eq_raw V D τ g ρ s cg hs α x)
  simpa only [raw, finiteVolumeBBFLiftedWordBulk, jetKernelOneStepOccurrences, Fin.append_left] using h

end TiltedIsing.Impl.RG
