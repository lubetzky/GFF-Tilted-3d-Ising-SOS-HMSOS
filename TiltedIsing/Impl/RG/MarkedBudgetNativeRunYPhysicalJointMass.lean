-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYJointMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYBranchFromDisc
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYUnaryRootMass
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import Mathlib.Tactic

/-! # Joint absolute roots and field positions for the physical receiving step -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

private theorem fixedPositions_of_supportedDiscMass
    {I : Type*} (degree : I → ℕ) (f : I → Raw) (n : ℕ) (α : Fin n → JetLeg)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hne : ∀ i x, n ≠ degree i → f i n α x = 0)
    (h : Summable fun z : Σ i : I, (Fin (degree i) → JetLeg) × (Fin (degree i) → Pt) =>
      hmsosSampledSourceDiscWeight κ ρ s 0 ⟨degree z.1, z.2⟩ *
        ‖f z.1 (degree z.1) z.2.1 z.2.2‖) :
    Summable fun z : (Fin n → Pt) × I => ‖f z.2 n α z.1‖ := by
  let X := Fin n → Pt
  let A : Set (X × I) := {z | degree z.2 = n}
  let e (z : A) : Σ i : I, (Fin (degree i) → JetLeg) × (Fin (degree i) → Pt) :=
    ⟨z.val.2, α ∘ Fin.cast z.property, z.val.1 ∘ Fin.cast z.property⟩
  have he : Function.Injective e := by
    rintro ⟨⟨x, i⟩, hi⟩ ⟨⟨y, j⟩, hj⟩ hxy
    obtain rfl : i = j := congrArg Sigma.fst hxy
    have hpos := congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp hxy).2)
    apply Subtype.ext
    exact Prod.ext (funext fun t => congrFun hpos (Fin.cast hi.symm t)) rfl
  let C := (ρ * Real.sqrt s) ^ n / (n.factorial : ℝ) * s ^ jetWordOrder α * (s ^ 2)⁻¹
  have hC : 0 < C := by unfold C; positivity
  have hBound (x : X) : C ≤ hmsosSampledSourceDiscWeight κ ρ s 0 ⟨n, α, x⟩ := by
    have hw : 1 ≤ jetPositionWeight κ s (Fin.cons 0 x) := by
      unfold jetPositionWeight
      exact Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    simpa only [C, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, zero_mul, add_zero,
      ← mul_assoc, mul_one] using mul_le_mul_of_nonneg_left hw (le_of_lt hC)
  have hCast (m : ℕ) (hm : m = n) (Q : Raw) (x : X) :
      Q m (α ∘ Fin.cast hm) (x ∘ Fin.cast hm) = Q n α x := by
    cases hm
    rfl
  have hPack (m : ℕ) (hm : m = n) (x : X) :
      (⟨m, α ∘ Fin.cast hm, x ∘ Fin.cast hm⟩ : HmsosSampledSourceCoefficient) = ⟨n, α, x⟩ := by
    cases hm
    rfl
  let F (z : X × I) := ‖f z.2 n α z.1‖
  have hh : Summable (F ∘ Subtype.val (p := (· ∈ A))) := by
    apply (summable_mul_left_iff hC.ne').mp
    refine (h.comp_injective he).of_nonneg_of_le (fun z => mul_nonneg hC.le (norm_nonneg (f z.val.2 n α z.val.1))) ?_
    intro z
    change C * F z.val ≤
      hmsosSampledSourceDiscWeight κ ρ s 0
        ⟨degree z.val.2, α ∘ Fin.cast z.property, z.val.1 ∘ Fin.cast z.property⟩ *
          ‖f z.val.2 (degree z.val.2) (α ∘ Fin.cast z.property) (z.val.1 ∘ Fin.cast z.property)‖
    rw [hPack (degree z.val.2) z.property z.val.1,
      hCast (degree z.val.2) z.property (f z.val.2) z.val.1]
    exact mul_le_mul_of_nonneg_right (hBound z.val.1) (norm_nonneg _)
  refine ((summable_subtype_iff_indicator (s := A) (f := F)).mp hh).congr ?_
  intro z
  by_cases hz : z ∈ A
  · exact Set.indicator_of_mem hz _
  · rw [Set.indicator_of_notMem hz]
    simp only [F, hne z.2 z.1 (fun hn => hz hn.symm), norm_zero]

/-- The physical ordered-field carry, unary contraction and branching series
are jointly absolutely summable over the full field positions at fixed jet
labels. All three rows use the actual incoming kernel and source words. -/
theorem orderedFieldRoot_jointPositions_of_incomingDiscMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hρ : 0 < ρ)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) (U : SourceWord → Raw)
    (hU₀ : U [] = V.value)
    (hU : ∀ v : SourceWord, 0 < v.length → Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U v z.1 z.2.1 z.2.2‖)
    (l : SourceWord) (hl : 0 < l.length) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hSmall : (c₁ / cΓ) / 2 * (V.normAt κ ρ s).toReal < 1)
    (hBranch : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hSelf : Real.sqrt (‖ζ⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    {n : ℕ} (α : Fin n → JetLeg) :
    Summable fun z : (Fin n → Pt) × OrderedFieldRoot =>
      ‖orderedFieldRoot g U l z.2 n α z.1‖ := by
  let X := Fin n → Pt
  let S := JetKernelOneStepCanonicalSelfIndex
  let B := Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)
  let hs := G.scale_pos
  have hcarry := sourceRGRawFixedDegree_anchoredMass_of_discMass hρ hs hs₁ (U l) (hU l hl) n
  let pack (x : X) : Fin n → JetLeg × Pt := fun i => (α i, x i)
  have hp : Function.Injective pack := fun _ _ h => funext fun i => congrArg Prod.snd (congrFun h i)
  have hCarry : Summable fun x : X => ‖U l n α x‖ := by
    apply (summable_mul_left_iff (inv_ne_zero (pow_ne_zero _ hs.ne'))).mp
    apply (hcarry.comp_injective hp).of_nonneg_of_le (fun _ => by positivity)
    intro x
    change (s ^ 2)⁻¹ * ‖U l n α x‖ ≤ sourceAnchoredAreaWeight κ s 0 x * ‖U l n α x‖
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg (U l n α x))
    unfold sourceAnchoredAreaWeight jetPositionWeight
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _)))
  let c (k : ℕ) := ζ⁻¹ ^ (k / 2)
  have hc : ‖c n‖ ≠ 0 := norm_ne_zero_iff.mpr (pow_ne_zero _ (inv_ne_zero hζ))
  let fS (i : S) : Raw := fun k a x => c k * orderedFieldRoot g U l (.inr (.inl i)) k a x
  let fB (i : B) : Raw := fun k a x => c k * orderedFieldRoot g U l (.inr (.inr i)) k a x
  have hS : Summable fun z : X × S => ‖fS z.2 n α z.1‖ := by
    apply fixedPositions_of_supportedDiscMass (fun i : S => i.datum.external) fS n α
      G.kappa_nonneg hρ (half_pos hs)
    · intro i x hi
      simp only [fS, orderedFieldRoot, sourceRGRawColorContraction_eq_zero_of_ne_degree g _ _ _ _ hi,
        mul_zero]
    · exact sourceRGRawColorContraction_selfRoots_discMass_of_incomingDiscMass G hρ (U l)
        (hU l hl) ζ hSelf
  have hB : Summable fun z : X × B => ‖fB z.2 n α z.1‖ := by
    apply fixedPositions_of_supportedDiscMass (fun i : B => i.2.external) fB n α
      G.kappa_nonneg hρ (half_pos hs)
    · rintro ⟨r,i⟩ x hi
      simp only [fB, orderedFieldRoot, allocate,
        sourceRGRawColorContraction_eq_zero_of_ne_degree g i _ α x hi, mul_zero, Finset.sum_const_zero]
    · exact orderedField_branchRoots_discMass_of_incomingDiscMass G hρ V hV U hU₀ hU l hl ζ hSmall hBranch
  have hS' : Summable fun z : X × S => ‖orderedFieldRoot g U l (.inr (.inl z.2)) n α z.1‖ :=
    (summable_mul_left_iff hc).mp (hS.congr fun z => norm_mul _ _)
  have hB' : Summable fun z : X × B => ‖orderedFieldRoot g U l (.inr (.inr z.2)) n α z.1‖ :=
    (summable_mul_left_iff hc).mp (hB.congr fun z => norm_mul _ _)
  let f : X × (S ⊕ B) → ℝ := fun z => ‖orderedFieldRoot g U l (.inr z.2) n α z.1‖
  have hF : Summable f := by
    let f' : (X × S) ⊕ (X × B) → ℝ := Sum.elim
      (fun z => f (z.1, .inl z.2)) (fun z => f (z.1, .inr z.2))
    have hh : Summable f' := Summable.sum f' hS' hB'
    exact (hh.comp_injective (Equiv.prodSumDistrib X S B).injective).congr
      (by rintro ⟨x, i | i⟩ <;> rfl)
  let H : (X × Unit) ⊕ (X × (S ⊕ B)) → ℝ := Sum.elim (fun z => ‖U l n α z.1‖) f
  have hH : Summable H := Summable.sum H
    (hCarry.comp_injective (fun _ _ h => Prod.ext h (Subsingleton.elim _ _))) hF
  exact (hH.comp_injective (Equiv.prodSumDistrib X Unit (S ⊕ B)).injective).congr
    (by rintro ⟨x, i | i⟩ <;> rfl)

end TiltedIsing.Impl.RG
