-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYBranchFromDisc
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYUnaryRootMass
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceEnvelopeCarry
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import Mathlib.Tactic

/-! # Outgoing disc mass of the complete normalized receiving field -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

private theorem coefficientRootMass_of_supportedDiscMass
    {I : Type*} (degree : I → ℕ) (f : I → Raw) {κ ρ s : ℝ}
    (hne : ∀ i (z : HmsosSampledSourceCoefficient), z.1 ≠ degree i → f i z.1 z.2.1 z.2.2 = 0)
    (h : Summable fun z : Σ i : I, (Fin (degree i) → JetLeg) × (Fin (degree i) → Pt) =>
      hmsosSampledSourceDiscWeight κ ρ s 0 ⟨degree z.1, z.2⟩ *
        ‖f z.1 (degree z.1) z.2.1 z.2.2‖) :
    Summable fun z : HmsosSampledSourceCoefficient × I =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z.1 * ‖f z.2 z.1.1 z.1.2.1 z.1.2.2‖ := by
  let X := HmsosSampledSourceCoefficient × I
  let A : Set X := {z | z.1.1 = degree z.2}
  let pack (z : Σ i : I, (Fin (degree i) → JetLeg) × (Fin (degree i) → Pt)) : A :=
    ⟨(⟨degree z.1, z.2⟩, z.1), rfl⟩
  let unpack (z : A) : Σ i : I, (Fin (degree i) → JetLeg) × (Fin (degree i) → Pt) :=
    ⟨z.val.2, z.val.1.2.1 ∘ Fin.cast z.property.symm, z.val.1.2.2 ∘ Fin.cast z.property.symm⟩
  have hinj : Function.Injective unpack := by
    have hh : Function.LeftInverse pack unpack := by
      rintro ⟨⟨⟨n, α, x⟩, i⟩, hn⟩
      change n = degree i at hn
      subst n
      rfl
    exact hh.injective
  let F (z : X) := hmsosSampledSourceDiscWeight κ ρ s 0 z.1 * ‖f z.2 z.1.1 z.1.2.1 z.1.2.2‖
  have hh : Summable (fun z : A => F z.val) := (h.comp_injective hinj).congr (by
    rintro ⟨⟨⟨n, α, x⟩, i⟩, hn⟩
    change n = degree i at hn
    subst n
    rfl)
  refine ((summable_subtype_iff_indicator (s := A) (f := F)).mp hh).congr ?_
  intro z
  by_cases hz : z ∈ A
  · exact Set.indicator_of_mem hz _
  · rw [Set.indicator_of_notMem hz]
    simp only [F, hne z.2 z.1 hz, norm_zero, mul_zero]

private theorem orderedFieldRoot_halfDiscMass_of_incomingDiscMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) (U : SourceWord → Raw)
    (hU₀ : U [] = V.value)
    (hU : ∀ v : SourceWord, 0 < v.length → Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U v z.1 z.2.1 z.2.2‖)
    (l : SourceWord) (hl : 0 < l.length) (ζ : ℂ)
    (hSmall : (c₁ / cΓ) / 2 * (V.normAt κ ρ s).toReal < 1)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) :
    Summable fun z : HmsosSampledSourceCoefficient × OrderedFieldRoot =>
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 z.1 *
        ‖sourceRGRawNormalize ζ (orderedFieldRoot g U l z.2) z.1.1 z.1.2.1 z.1.2.2‖ := by
  let X := HmsosSampledSourceCoefficient
  let S := JetKernelOneStepCanonicalSelfIndex
  let B := Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)
  let A := Unit ⊕ (S ⊕ B)
  let w := hmsosSampledSourceDiscWeight κ ρ (s / 2) 0
  let f (i : A) := sourceRGRawNormalize ζ (orderedFieldRoot g U l i)
  have hs := G.scale_pos
  have hw (z : X) : 0 ≤ w z := by
    unfold w hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hInv : ‖ζ⁻¹‖ ≤ 2 := by
    have hq : Real.sqrt (‖ζ⁻¹‖ / 2) ≤ 1 :=
      hBranch.trans' (le_add_of_nonneg_right (by positivity))
    have hq' := Real.sqrt_le_one.mp hq
    linarith
  have hC : Summable fun z : X => w z * ‖f (.inl ()) z.1 z.2.1 z.2.2‖ := by
    refine ((hU l hl).mul_left 4).of_nonneg_of_le (fun z => mul_nonneg (hw z) (norm_nonneg _)) ?_
    intro z
    simp only [f, orderedFieldRoot, sourceRGRawNormalize, norm_mul, norm_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hmsosSampledSourceDiscWeight_normalized_half_le G.kappa_nonneg hρ.le hs 0 ζ hInv z) (norm_nonneg _)
  have hS : Summable fun z : X × S => w z.1 * ‖f (.inr (.inl z.2)) z.1.1 z.1.2.1 z.1.2.2‖ := by
    refine coefficientRootMass_of_supportedDiscMass (fun i : S => i.datum.external)
      (fun i => f (.inr (.inl i))) ?_ ?_
    · intro i z hi
      simp only [f, orderedFieldRoot, sourceRGRawNormalize,
        sourceRGRawColorContraction_eq_zero_of_ne_degree g _ _ _ _ hi, mul_zero]
    · exact sourceRGRawColorContraction_selfRoots_discMass_of_incomingDiscMass G hρ (U l)
        (hU l hl) ζ hSelf
  have hB : Summable fun z : X × B => w z.1 * ‖f (.inr (.inr z.2)) z.1.1 z.1.2.1 z.1.2.2‖ := by
    refine coefficientRootMass_of_supportedDiscMass (fun i : B => i.2.external)
      (fun i => f (.inr (.inr i))) ?_ ?_
    · rintro ⟨r,i⟩ z hi
      simp only [f, orderedFieldRoot, sourceRGRawNormalize, allocate,
        sourceRGRawColorContraction_eq_zero_of_ne_degree g i _ _ _ hi, mul_zero, Finset.sum_const_zero]
    · exact orderedField_branchRoots_discMass_of_incomingDiscMass G hρ V hV U hU₀ hU l hl ζ hSmall hBranch
  let F (z : X × A) := w z.1 * ‖f z.2 z.1.1 z.1.2.1 z.1.2.2‖
  have hF : Summable F := by
    let H : (X × Unit) ⊕ ((X × S) ⊕ (X × B)) → ℝ := Sum.elim
      (fun z => F (z.1, .inl z.2)) (Sum.elim (fun z => F (z.1, .inr (.inl z.2)))
        (fun z => F (z.1, .inr (.inr z.2))))
    have hH : Summable H := Summable.sum H
      (hC.comp_injective (fun _ _ h => Prod.ext h (Subsingleton.elim _ _))) (Summable.sum _ hS hB)
    let E := (Equiv.prodSumDistrib X Unit (S ⊕ B)).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib X S B))
    exact (hH.comp_injective E.injective).congr (by rintro ⟨z, u | i | i⟩ <;> rfl)
  exact hF

/-- The outgoing normalized ordered field has a single finite disc mass.
The bound sums the actual unary and branching roots jointly over all
outgoing coefficients before taking their signed sum. -/
theorem orderedField_halfDiscMass_of_incomingDiscMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) (U : SourceWord → Raw)
    (hU₀ : U [] = V.value)
    (hU : ∀ v : SourceWord, 0 < v.length → Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U v z.1 z.2.1 z.2.2‖)
    (l : SourceWord) (hl : 0 < l.length) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hSmall : (c₁ / cΓ) / 2 * (V.normAt κ ρ s).toReal < 1)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5) :
    Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 z *
        ‖sourceRGRawNormalize ζ (orderedField g U l) z.1 z.2.1 z.2.2‖ := by
  let A := OrderedFieldRoot
  let w := hmsosSampledSourceDiscWeight κ ρ (s / 2) 0
  have hs := G.scale_pos
  have hw (z : HmsosSampledSourceCoefficient) : 0 < w z := by
    unfold w hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hF := orderedFieldRoot_halfDiscMass_of_incomingDiscMass G hρ V hV U hU₀ hU l hl ζ
    hSmall hBranch hSelf
  refine hF.prod.of_nonneg_of_le (fun z => mul_nonneg (hw z).le (norm_nonneg _)) ?_
  intro z
  let c := ζ⁻¹ ^ (z.1 / 2)
  let q (i : A) := orderedFieldRoot g U l i z.1 z.2.1 z.2.2
  have hq : Summable fun i => ‖c * q i‖ := by
    apply (summable_mul_left_iff (hw z).ne').mp
    exact hF.prod_factor z
  have hRoot : Summable fun i => ‖orderedFieldRoot g U l i z.1 z.2.1 z.2.2‖ :=
    (summable_mul_left_iff (norm_ne_zero_iff.mpr (pow_ne_zero _ (inv_ne_zero hζ)))).mp
      (hq.congr fun _ => norm_mul _ _)
  change w z * ‖c * orderedField g U l z.1 z.2.1 z.2.2‖ ≤ ∑' i, w z * ‖c * q i‖
  rw [orderedField_eq_tsum_roots_of_summable g U l _ _ _ hRoot]
  calc
    _ = w z * ‖∑' i, c * q i‖ := by rw [tsum_mul_left]
    _ ≤ w z * ∑' i, ‖c * q i‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hq) (hw z).le
    _ = _ := tsum_mul_left.symm

end TiltedIsing.Impl.RG
