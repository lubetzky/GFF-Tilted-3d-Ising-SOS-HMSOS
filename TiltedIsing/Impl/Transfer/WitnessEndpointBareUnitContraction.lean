-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSelectedContraction
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
import TiltedIsing.Impl.RG.JetKernelOneStepInputScaling
import Mathlib.Tactic

/-! # Unit covariance coordinates for the signed endpoint contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

private theorem bareContraction_unit_transport
    {X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × X → JetLeg × X → ℂ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → X) → ℂ)
    (M : Fin (r + 1) → ℂ) (s : ℝ) (hs : 0 < s) (c : ℂ)
    (α : Fin n → JetLeg) (x : Fin n → X) :
    let t (l : JetLeg) := (s : ℂ) ^ l.2.order
    jetKernelOneStepContraction a
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
      (fun i β y => M i * ((∏ j, t (β j)) * K i β y)) α x =
      ((∏ i, M i) * c⁻¹ ^ q * ∏ j, t (α j)) *
        jetKernelOneStepContraction a g K α x := by
  intro t
  have ht (l : JetLeg) : t l ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  have hnorm : jetKernelOneStepDatumNormalization a ≠ 0 := by
    unfold jetKernelOneStepDatumNormalization
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply mul_left_cancel₀ hnorm
  change jetKernelOneStepNormalizedContraction a _ _ α x = _
  rw [jetKernelOneStepNormalizedContraction_input_smul,
    jetKernelOneStepNormalizedContraction_pairing_smul a heven]
  unfold jetKernelOneStepNormalizedContraction
  rw [jetKernelOneStepContraction_row_transport a heven g K t ht α x]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Exact signed unit-coordinate expansion of the physical selected BBF
block for one marked insertion and its separate ordinary rows. The
formula retains the input multipliers and the outgoing derivative
powers in the nonconstant sector (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareSelectedBlock_eq_unitContraction
    {X : Type*} [Fintype X] {r m d : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1))
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × X → Fin m)
    (v : JetLeg × X → GeneratorSpace d)
    (R : (i : Fin (r + 1)) → (Fin (a.degree i + 2) → JetLeg × X) → ℂ)
    (ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) :
    let D := (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × X
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let coord (z : D) j := z (slot.symm j).1 (slot.symm j).2
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let t (l : JetLeg) := (s : ℂ) ^ l.2.order
    let c : ℂ := ((cΓ * s : ℝ) : ℂ)
    let M (i : Fin (r + 1)) : ℂ :=
      ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)
    let J (l m : JetLeg × X) := c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * C (idx l) (idx m))
    let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
        (x : Fin (a.family.words i).length → X) :=
      if a.mask i α then M i * ((∏ j, t (α j)) *
        R i (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))))
      else 0
    (∑ z : D, if (fun i j => decide ((z i j).1.1.val % 2 = 0)) = a.color then
      (∏ i, R i (z i)) •
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (idx ∘ coord z) (idx ∘ coord z) (v ∘ coord z)
      else 0) =
      ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → X,
        (((∏ i, M i) * c⁻¹ ^ a.pairs * ∏ j, t (α j))⁻¹ *
          jetKernelOneStepContraction a.family J K α x) •
          ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j)) := by
  intro D slot coord role t c M J K
  rw [witnessEndpoint_bareSelectedBlock_eq_contraction a C idx v R]
  let P (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → X) :=
    if a.mask i α then R i
      (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))) else 0
  have hK : K = fun i α x => M i * ((∏ j, t (α j)) * P i α x) := by
    funext i α x
    by_cases h : a.mask i α <;> simp only [K, P, h, ite_true, ite_false, mul_zero]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro x _
  have h := bareContraction_unit_transport a.family (fun i => (a.length i).symm ▸ a.even i)
    (fun l m => C (idx l) (idx m)) P M s hs c α x
  change jetKernelOneStepContraction a.family J _ α x = _ at h
  rw [hK, h]
  have hM (i : Fin (r + 1)) : M i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by dsimp [M]; positivity)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hcΓ.ne' hs.ne')
  have ht (l : JetLeg) : t l ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  let F := (∏ i, M i) * c⁻¹ ^ a.pairs * ∏ j, t (α j)
  let Z := jetKernelOneStepContraction a.family (fun l m => C (idx l) (idx m)) P α x
  change Z • _ = (F⁻¹ * (F * Z)) • _
  have hF : F ≠ 0 := mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hM i) (pow_ne_zero _ (inv_ne_zero hc)))
    (Finset.prod_ne_zero_iff.mpr fun j _ => ht (α j))
  rw [inv_mul_cancel_left₀ hF]

/-- The colour-blind site table of the physical BBF polynomial becomes
the quotient unit Gram pairing evaluated on a black left label and
a white right label. Only the colour bit is overwritten, so the
flavour, jet, and position are preserved (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareGridPairing_unit
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (s cΓ : ℝ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (l m : JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
    let b := ((jetBlackLabel (infraredLabelFlavor l.1.1), l.1.2), l.2)
    let w := ((jetWhiteLabel (infraredLabelFlavor m.1.1), m.1.2), m.2)
    let t (a : JetLeg) := (s : ℂ) ^ a.2.order
    let c : ℂ := ((cΓ * s : ℝ) : ℂ)
    c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ *
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ l) (finiteVolumeBBFSiteLeg Γ m)) =
      finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s) b w := by
  intro b w t c
  have hbl (ω : Fin 2) : infraredLabelFlavor (jetBlackLabel ω) = ω := by
    apply Fin.ext
    simp only [infraredLabelFlavor, jetBlackLabel]
    omega
  have hwh (ω : Fin 2) : infraredLabelFlavor (jetWhiteLabel ω) = ω := by
    apply Fin.ext
    simp only [infraredLabelFlavor, jetWhiteLabel]
    omega
  have hb : finiteVolumeBBFSiteLeg Γ b = finiteVolumeBBFSiteLeg Γ l := by
    simp only [finiteVolumeBBFSiteLeg, b, hbl]
  have hw : finiteVolumeBBFSiteLeg Γ w = finiteVolumeBBFSiteLeg Γ m := by
    simp only [finiteVolumeBBFSiteLeg, w, hwh]
  have h := finiteVolumeBBFGridPairing_eq_scaled_unit Γ τ g s (cΓ * s) hs
    (mul_pos hcΓ hs) b w
    (by simp only [b, jetBlackLabel]; omega) (by simp only [w, jetWhiteLabel]; omega)
  rw [hb, hw] at h
  rw [h]
  have hscale : (((cΓ * s * s ^ (b.1.2.order + w.1.2.order) : ℝ) : ℂ)) =
      c * t l.1 * t m.1 := by
    simp only [b, w, t, c, pow_add, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [hscale]
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hcΓ.ne' hs.ne')
  have ht (a : JetLeg) : t a ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne')
  field_simp [hc, ht]

end TiltedIsing.Impl.Transfer
