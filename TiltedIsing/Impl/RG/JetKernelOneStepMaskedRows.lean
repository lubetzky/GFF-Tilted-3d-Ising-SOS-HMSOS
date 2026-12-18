-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
public import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction
public import TiltedIsing.Impl.RG.JetKernelOneStepAlternatingMass
import Mathlib.Tactic

/-!
# Rescaled rows for the actual masked input coefficients

These are identities of the signed normalized BBF
coefficient used by the concrete color operators. Neither color masks
nor factorial normalization change when derivative powers are moved
from the pairing to the complete input words.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A color mask commutes with the actual jet rescaling on the carrier. -/
theorem jetKernelOneStepMaskedInput_rescale
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (s : ℝ) (i : Fin r)
    (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ) :
    jetKernelOneStepMaskedInput a mask (fun i => (K i).rescaleJets s) i α x =
      (s : ℂ) ^ jetWordOrder α * jetKernelOneStepMaskedInput a mask K i α x := by
  unfold jetKernelOneStepMaskedInput
  split_ifs <;> simp [JetKernel.rescaleJets]

/-- The inputs are the actual masked carrier coefficients,
`g` is the actual jet-labelled covariance, and `s` is positive. The
conclusion identifies their signed, factorial-normalized contraction
with the contraction of the rescaled rows, for every retained label
and position tuple. No output bound is assumed. -/
theorem jetKernelOneStep_masked_jet_transport
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (s : ℝ) (hs : 0 < s) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepNormalizedContraction a (jetKernelOneStepJetPairing s g)
      (jetKernelOneStepMaskedInput a mask (fun i => (K i).rescaleJets s)) α x =
      (s : ℂ) ^ jetWordOrder α *
        jetKernelOneStepNormalizedContraction a g (jetKernelOneStepMaskedInput a mask K) α x := by
  have hK : jetKernelOneStepMaskedInput a mask (fun i => (K i).rescaleJets s) =
      fun i β y => (s : ℂ) ^ jetWordOrder β * jetKernelOneStepMaskedInput a mask K i β y := by
    funext i β y
    exact jetKernelOneStepMaskedInput_rescale a mask K s i β y
  rw [hK]
  exact jetKernelOneStepNormalizedContraction_jet_transport a heven g _ s hs α x

set_option backward.isDefEq.respectTransparency false in
/-- Every complete contraction has exactly `q` covariance factors,
including the factors kept inside the residual determinant. -/
theorem jetKernelOneStepNormalizedContraction_pairing_smul
    {L X : Type*} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (c : ℂ) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepNormalizedContraction a (fun l m => c * g l m) K α x =
      c ^ q * jetKernelOneStepNormalizedContraction a g K α x := by
  have hC (z : Fin (q + q) → L × X) :
      renormalizedVertexCumulant a (jetKernelOneStepCovariance (fun l m => c * g l m) z) =
        c ^ q * renormalizedVertexCumulant a (jetKernelOneStepCovariance g z) := by
    change renormalizedVertexCumulant a
      (fun i j => c * jetKernelOneStepCovariance g z i j) = _
    simpa only [one_mul, mul_one, one_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      jetKernelOneStepCovariance] using jetKernelOneStep_cumulant_row_column a heven
        (jetKernelOneStepCovariance g z) (fun _ => c) (fun _ => 1)
  unfold jetKernelOneStepNormalizedContraction jetKernelOneStepContraction
  simp_rw [hC]
  simp_rw [mul_left_comm (jetKernelOneStepInputProduct a K _) (c ^ q)]
  rw [tsum_mul_left]
  ring

/-- The exact unit-Gram normalization of the actual
masked contraction is `Γ⁻q`, where `Γ=cΓ*s`. The remaining output jet
factor is `s^|m|`. Every Wick sign and the input/output factorials are
retained, before taking absolute values or any spatial sums. -/
theorem jetKernelOneStep_masked_unit_transport
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (s cΓ : ℝ) (hs : 0 < s) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepNormalizedContraction a (jetKernelOneStepUnitPairing s cΓ g)
      (jetKernelOneStepMaskedInput a mask (fun i => (K i).rescaleJets s)) α x =
      (((cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α *
        jetKernelOneStepNormalizedContraction a g (jetKernelOneStepMaskedInput a mask K) α x := by
  unfold jetKernelOneStepUnitPairing
  rw [jetKernelOneStepNormalizedContraction_pairing_smul a heven,
    jetKernelOneStep_masked_jet_transport a heven mask K g s hs]
  ring

/-- The full label/position mass of the actual masked
unit-Gram coefficient has exactly the factor `Γ⁻q` relative to the
physical ordered mass. The unit coefficient carries `2⁻|m|`; its
physical counterpart carries `(s/2)^|m|`. Infinite masses are included. -/
theorem jetKernelOneStep_masked_unit_mass
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (s cΓ κ : ℝ) (hs : 0 < s) (hcΓ : 0 < cΓ) :
    (∑' u : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n,
      ENNReal.ofReal (‖jetKernelOneStepNormalizedContraction a
        (jetKernelOneStepUnitPairing s cΓ g)
        (jetKernelOneStepMaskedInput a mask (fun i => (K i).rescaleJets s)) u.1 u.2.val‖ *
        ((1 / 2 : ℝ) ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val))) =
      ENNReal.ofReal ((cΓ * s)⁻¹ ^ q) *
        jetKernelOneStepOrderedMass (fun α x => (1 / 2 : ℂ) ^ jetWordOrder α *
          jetKernelOneStepNormalizedContraction a g (jetKernelOneStepMaskedInput a mask K) α x) κ s := by
  unfold jetKernelOneStepOrderedMass
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro u
  rw [jetKernelOneStep_masked_unit_transport a heven mask K g s cΓ hs]
  simp only [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos hcΓ hs), abs_of_pos hs, abs_of_pos hcΓ, norm_div, norm_one,
    Complex.norm_ofNat]
  rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (mul_pos hcΓ hs).le) _)]
  congr 1
  ring

end TiltedIsing.Impl.RG
