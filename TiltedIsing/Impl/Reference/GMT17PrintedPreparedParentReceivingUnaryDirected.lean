-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedRaw
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedRaw
import TiltedIsing.Impl.RG.JetKernelOneStepWickAnchor
import Mathlib.Tactic

/-! # Directed unary contraction for a summable prepared child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem unaryInput_pinnedNorm_summable {N : ℕ} (hN : 2 ≤ N)
    (K : JetKernel chartCellFermi) {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (pin : Fin N) :
    Summable (fun v : {v : Fin N → JetLeg × Position // (v pin).2 = 0} =>
      ‖K.value N (fun i => (v.val i).1) (fun i => (v.val i).2)‖) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  let f (v : Fin (n + 2) → JetLeg × Position) :=
    ‖K.value (n + 2) (fun i => (v i).1) (fun i => (v i).2)‖
  apply jetWick_pinned_summable_of_pinned 0 pin f
  · intro v t
    unfold f
    exact K.norm_translate _ _ _ _
  · let E : {v : Fin (n + 2) → JetLeg × Position // (v 0).2 = 0} ≃
        (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1) :=
      ⟨fun v => (fun i => (v.val i).1, ⟨fun i => (v.val i).2, v.property⟩),
        fun v => ⟨fun i => (v.1 i, v.2.val i), v.2.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    have hs' : Summable (fun a : (Fin (n + 2) → JetLeg) × RGAnchoredPositionTuple (n + 1) =>
        ‖K.value (n + 2) a.1 a.2.val‖) :=
      (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
        ⟨fun α => hK.pinned_summable hκ hρ hs n α, Summable.of_finite⟩
    exact hs'.comp_injective E.injective

private theorem unaryFixedSiteRow_summable_of_finiteAt {m N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    {κ ρ s B : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hB : 0 ≤ B) (hg : ∀ z : Fin (m + m) → JetLeg × Position,
      ‖(jetKernelOneStepCovariance g.value z).det‖ ≤ B)
    (j₀ : Fin N) (v : Fin N → JetLeg × Position)
    (P : (Fin (m + m) → JetLeg × Position) → Prop) :
    Summable (fun z => if P z then printedPreparedUnaryFixedSiteRow g K v z else 0) := by
  let pin := Fin.natAdd (m + m) j₀
  let x := (v j₀).2
  let F (z : Fin (m + m) → JetLeg × Position) :
      {u : Fin (m + m + N) → JetLeg × Position // (u pin).2 = 0} :=
    ⟨fun i => ((Fin.append z v i).1, (Fin.append z v i).2 + -x), by simp [pin, x]⟩
  have hF : Function.Injective F := by
    intro a b hab
    funext i
    have he := congrFun (congrArg Subtype.val hab) (Fin.castAdd N i)
    simp only [F, Fin.append_left] at he
    have hl : (a i).1 = (b i).1 := (Prod.mk.inj he).1
    have hx : (a i).2 + -x = (b i).2 + -x := (Prod.mk.inj he).2
    exact Prod.ext hl (add_right_cancel hx)
  have hP : Summable (fun u : {u : Fin (m + m + N) → JetLeg × Position // (u pin).2 = 0} =>
      ‖K.value (m + m + N) (fun i => (u.val i).1) (fun i => (u.val i).2)‖) := by
    by_cases h : 2 ≤ m + m + N
    · exact unaryInput_pinnedNorm_summable h K hK hκ hρ hs pin
    · exact (summable_zero).congr fun u => by
        rw [K.support _ _ (fun h' => h h'.1), norm_zero]
  apply Summable.of_norm
  apply ((hP.comp_injective hF).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  change ‖(if P z then printedPreparedUnaryFixedSiteRow g K v z else 0)‖ ≤ _
  have he : ‖K.value _ (fun i => ((F z).val i).1) (fun i => ((F z).val i).2)‖ =
      ‖K.value _ (fun i => (Fin.append z v i).1) (fun i => (Fin.append z v i).2)‖ :=
    K.norm_translate _ _ _ _
  simp only [Function.comp_apply, he]
  by_cases hz : P z
  · rw [if_pos hz, printedPreparedUnaryFixedSiteRow, norm_mul]
    exact mul_le_mul_of_nonneg_left (hg z) (norm_nonneg _)
  · rw [if_neg hz, norm_zero]
    positivity

/-- Sum the actual unary chart addresses with prescribed valences,
retaining the determinant with its two fast ordering factorials. -/
theorem printedPreparedUnaryValences_sum_value_of_finiteAt {p N : ℕ} (hp : 0 < p)
    (hN : 2 ≤ N) (he : Even N)
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (v : Fin N → JetLeg × Position)
    {κ ρ s B : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hB : 0 ≤ B) (hg : ∀ z : Fin (p + p) → JetLeg × Position,
      ‖(jetKernelOneStepCovariance g.value z).det‖ ≤ B) :
    let f := p + p + N - 2
    (∑ i : PrintedPreparedUnaryValences f N, (JetKernel.oneStepCanonicalSelf g i.val K).value N
      (fun j => (v j).1) (fun j => (v j).2)) =
      (pairNormalization p / (p.factorial : ℂ)^2) *
        ∑' z, printedPreparedUnaryDirectedRow (m := p) g K v z := by
  intro f
  have hf : f + 2 = p + p + N := by dsimp only [f]; omega
  have hEven : Even (f + 2) := hf.symm ▸ (show Even (p + p) from ⟨p, rfl⟩).add he
  change (∑ i : PrintedPreparedUnaryValences f N, (JetKernel.oneStepCanonicalSelf g i.val K).value N
    (fun j => (v j).1) (fun j => (v j).2)) = _
  rw [unaryValences_sum_eq_fiber f N (by dsimp only [f]; omega)]
  apply printedPreparedUnary_sum_masks_value_of_mask_summable hf hN hEven g K v
  intro π P
  exact unaryFixedSiteRow_summable_of_finiteAt g K hK hκ hρ hs hB hg ⟨0, by omega⟩ (v ∘ π) P

private theorem unaryDirectedRow_joint_summable {m n : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    {κ ρ s B R : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hB : 0 ≤ B) (hg : ∀ z : Fin (m + m) → JetLeg × Position,
      ‖(jetKernelOneStepCovariance g.value z).det‖ ≤ B)
    (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (π : Equiv.Perm (Fin (n + 2))) :
    Summable (fun u : (Fin (n + 2) → JetLeg × Position) × (Fin (m + m) → JetLeg × Position) =>
      printedPreparedUnaryFixedSiteRow g K (u.1 ∘ π) u.2 *
        ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2) := by
  let N := n + 2
  let X := Fin (m + m + N) → JetLeg × Position
  let pin := Fin.natAdd (m + m) (π.symm 0)
  let body (u : X) := K.value _ (fun i => (u i).1) (fun i => (u i).2)
  let fast (u : X) := (jetKernelOneStepCovariance g.value (fun i => u (Fin.castAdd N i))).det
  let keep (u : X) (i : Fin N) := u (Fin.natAdd (m + m) (π.symm i))
  let T (u : X) := fast u * ∏ i : Fin (n + 1),
    φ.jetValue i.succ (keep u i.succ).1 (keep u i.succ).2
  let mass (i : Fin N) (l : JetLeg) :=
    ∫ w, ‖((φ i l.1).jet l.2).density w‖ ∂((φ i l.1).jet l.2).spectralMeasure
  let M (x : Position) := ∑ l : JetLeg, ‖φ.jetValue 0 l x‖
  have hM : Summable M := summable_sum (fun l _ => hφ l)
  have hM₀ (x) : 0 ≤ M x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hM₁ (l x) : ‖φ.jetValue 0 l x‖ ≤ M x :=
    Finset.single_le_sum (f := fun l => ‖φ.jetValue 0 l x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  let D (i : Fin (n + 1)) := ∑ l, mass i.succ l
  have hm (i l) : 0 ≤ mass i l := MeasureTheory.integral_nonneg (fun _ => norm_nonneg _)
  have hD (i) : 0 ≤ D i := Finset.sum_nonneg (fun l _ => hm _ l)
  have hT (u) : ‖T u‖ ≤ B * ∏ i, D i := by
    simp only [T, norm_mul, norm_prod]
    apply mul_le_mul (hg _) _ (by positivity) hB
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact (((φ i.succ (keep u i.succ).1.1).jet (keep u i.succ).1.2).norm_value_le _).trans
      (Finset.single_le_sum (f := mass i.succ) (fun l _ => hm _ l) (Finset.mem_univ _))
  have hpin := unaryInput_pinnedNorm_summable (by omega : 2 ≤ m + m + (n + 2)) K hK hκ hρ hs pin
  have h := jetWick_full_summable_of_pinned pin body (fun u t => K.norm_translate _ _ _ t)
    hpin (φ.jetValue 0) M hM hM₀ hM₁ T (B * ∏ i, D i) (by positivity) hT
  let E : (Fin N → JetLeg × Position) × (Fin (m + m) → JetLeg × Position) ≃ X :=
    (Equiv.prodCongr (jetOccurrencePermute π) (Equiv.refl _)).trans
      ((Equiv.prodComm _ _).trans (Fin.appendEquiv (m + m) N))
  apply (h.of_norm.comp_injective E.injective).congr
  intro u
  change body (E u) * φ.jetValue 0 (keep (E u) 0).1 (keep (E u) 0).2 * T (E u) = _
  have hf : fast (E u) = (jetKernelOneStepCovariance g.value u.2).det := by
    have he (i : Fin (m + m)) : (E u) (Fin.castAdd N i) = u.2 i := Fin.append_left _ _ _
    simp only [fast, he]
  have hk (i : Fin N) : keep (E u) i = u.1 i := by
    change Fin.append u.2 (u.1 ∘ π) (Fin.natAdd (m + m) (π.symm i)) = _
    simp
  dsimp only [T]
  rw [hf]
  simp_rw [hk]
  have hrow : printedPreparedUnaryFixedSiteRow g K (u.1 ∘ π) u.2 =
      body (E u) * (jetKernelOneStepCovariance g.value u.2).det := rfl
  rw [hrow]
  conv_rhs => rw [Fin.prod_univ_succ]
  ring

/-- With both the fast and retained sites summed, the ordered determinant
and packet row is absolutely summable. The retained packet at slot zero
pays for the free translation. -/
theorem printedPreparedUnaryDirectedRow_joint_summable {m n : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    {κ ρ s B R : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hB : 0 ≤ B) (hg : ∀ z : Fin (m + m) → JetLeg × Position,
      ‖(jetKernelOneStepCovariance g.value z).det‖ ≤ B)
    (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) :
    Summable (fun u : (Fin (n + 2) → JetLeg × Position) × (Fin (m + m) → JetLeg × Position) =>
      printedPreparedUnaryDirectedRow g K u.1 u.2 *
        ∏ i, φ.jetValue i (u.1 i).1 (u.1 i).2) := by
  apply Summable.of_norm
  apply (summable_norm_iff.mpr (unaryDirectedRow_joint_summable g K hK hκ hρ hs hB hg φ hφ
    (Equiv.refl _))).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro u
  by_cases hu : PrintedPreparedBareOrdered (Fin.append u.2 u.1)
  · rw [printedPreparedUnaryDirectedRow, if_pos hu]
    exact le_rfl
  · simp only [printedPreparedUnaryDirectedRow, if_neg hu, zero_mul, norm_zero, norm_nonneg]

end TiltedIsing.Impl.Reference.GMT17Printed
