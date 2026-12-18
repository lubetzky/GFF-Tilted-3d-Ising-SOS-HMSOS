-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeStepNormalization

import Mathlib.Tactic

/-! # Field units for untruncated recursive roots

The marked-mass induction uses the old-unit child family and puts its
normalization at the outgoing root. The common chart normalizes its
children before contraction. These are exact coefficient identities on
the same ordered occurrences, with the covariance expressed in the
corresponding units.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- Field-unit conversion for the full internal-position sum, preserving
the same factorial and Wick factors as the singleton-window identity. -/
theorem untruncatedContraction_fieldUnits {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (G : (L × X) → (L × X) → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (ζ : ℂ) (hζ : ζ ≠ 0) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a (fun l m => ζ * G l m)
      (fun i β y => ζ⁻¹ ^ ((a.words i).length / 2) * K i β y) α x =
      ζ⁻¹ ^ (n / 2) * jetKernelOneStepContraction a G K α x := by
  classical
  unfold jetKernelOneStepContraction
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  simpa only [jetKernelOneStepFiniteContraction_apply, Finset.sum_singleton] using
    finiteContraction_fieldUnits a heven G {z} K ζ hζ α x

/-- The external alternation and input/output factorial conversion retain
the exact outgoing normalization after the change of field units. -/
theorem alternatingContraction_fieldUnits {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (G : (L × X) → (L × X) → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (ζ : ℂ) (hζ : ζ ≠ 0) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternatingContraction a (fun l m => ζ * G l m)
      (fun i β y => ζ⁻¹ ^ ((a.words i).length / 2) * K i β y) α x =
      ζ⁻¹ ^ (n / 2) * jetKernelOneStepAlternatingContraction a G K α x := by
  simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
    jetKernelOneStepNormalizedContraction, untruncatedContraction_fieldUnits a heven G K ζ hζ]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- Express a pairing in the field units rescaled by a scalar. -/
@[expose] noncomputable def rescalePairing {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) : JetKernelOneStepPairingData p where
  value l m := ζ * g.value l m
  translate t l m := by rw [g.translate]
  color l m h := g.color l m (right_ne_zero_of_mul h)
  momentum l m h := g.momentum l m (right_ne_zero_of_mul h)

private theorem color_value_eq_zero_of_other_degree {p r}
    (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    {n : ℕ} (hn : n ≠ d.external) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (JetKernel.oneStepColorContraction g r d K).value n a x = 0 := by
  unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction JetKernel.oneStepSector
  exact dite_eq_right hn

/-- A canonical root contracted on normalized children is exactly the
old-unit root with outgoing normalization. It includes the actual color
mask and holds on the entire kernel carrier. -/
theorem JetKernel.oneStepColorContraction_fieldUnits {p r}
    (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (ζ : ℂ) (hζ : ζ ≠ 0) :
    JetKernel.oneStepColorContraction (rescalePairing g ζ) r d (fun i => (K i).normalize ζ) =
      (JetKernel.oneStepColorContraction g r d K).normalize ζ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt d.arity_pos)
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : n = d.external
  · subst n
    have hm (i : Fin (s + 1)) (β : Fin (d.family.words i).length → JetLeg)
        (y : Fin (d.family.words i).length → Pt) :
        jetKernelOneStepMaskedInput d.family d.mask (fun i => (K i).normalize ζ) i β y =
          ζ⁻¹ ^ ((d.family.words i).length / 2) *
            jetKernelOneStepMaskedInput d.family d.mask K i β y := by
      unfold jetKernelOneStepMaskedInput
      split_ifs <;> simp [JetKernel.normalize]
    change (JetKernel.oneStepColorContraction (rescalePairing g ζ) (s + 1) d
        (fun i => (K i).normalize ζ)).value d.external a x =
      ζ⁻¹ ^ (d.external / 2) * (JetKernel.oneStepColorContraction g (s + 1) d K).value
        d.external a x
    rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value]
    rw [show jetKernelOneStepMaskedInput d.family d.mask (fun i => (K i).normalize ζ) =
      fun i β y => ζ⁻¹ ^ ((d.family.words i).length / 2) *
        jetKernelOneStepMaskedInput d.family d.mask K i β y from
      funext fun i => funext fun β => funext fun y => hm i β y]
    exact alternatingContraction_fieldUnits d.family
      (fun i => (d.length i).symm ▸ d.even i) g.value
      (jetKernelOneStepMaskedInput d.family d.mask K) ζ hζ a x
  · rw [color_value_eq_zero_of_other_degree _ _ _ hn]
    change 0 = ζ⁻¹ ^ (n / 2) * (JetKernel.oneStepColorContraction g _ d K).value n a x
    rw [color_value_eq_zero_of_other_degree _ _ _ hn, mul_zero]

/-- Field-unit conversion at each actual carry, self or branching index.
The branching sibling factorial stays outside the child normalization. -/
theorem KernelRoots.contract_fieldUnits {p} (r : KernelRoots p)
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (hζ : ζ ≠ 0)
    (i : (r.contract g).Ix) :
    ((r.map (JetKernel.normalize ζ)).contract (rescalePairing g ζ)).term i =
      ((r.contract g).term i).normalize ζ := by
  rcases i with i | (i | i)
  · rfl
  · exact JetKernel.oneStepColorContraction_fieldUnits g i.1.datum (fun _ => r.term i.2) ζ hζ
  · let c := ((i.1 + 2).factorial : ℂ)⁻¹
    let K := fun j => r.term (i.2.2 j)
    change (JetKernel.oneStepColorContraction (rescalePairing g ζ) _ i.2.1
      (fun j => (K j).normalize ζ)).smul c =
      ((JetKernel.oneStepColorContraction g _ i.2.1 K).smul c).normalize ζ
    rw [JetKernel.oneStepColorContraction_fieldUnits g _ K ζ hζ]
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.smul, JetKernel.normalize]
    ring

/-- Rescaling the children and covariance preserves the initial-remainder
test at exactly the same recursive root index. -/
theorem KernelRoots.contract_fieldUnits_initialR {p} (r : KernelRoots p)
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (i : (r.contract g).Ix) :
    ((r.map (JetKernel.normalize ζ)).contract (rescalePairing g ζ)).initialR i =
      (r.contract g).initialR i := rfl

end TiltedIsing.Impl.RG.Packet3
