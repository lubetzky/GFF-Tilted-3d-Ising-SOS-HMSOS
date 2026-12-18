-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedOccurrenceExchange

/-! # Signed exchange of independently smeared slots in a split allocation -/

public section

namespace TiltedIsing.Impl.RG

private theorem completeMajorant_update_factor
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin r → SourceRGRawKernel) (i : Fin r) (R : ℝ) (hR : 0 ≤ R)
    (y : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    let a (j : Fin r) := fun t => (y ((d.words j).get t)).1
    let x (j : Fin r) := fun t => (y ((d.words j).get t)).2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : SourceRGRawKernel,
      jetKernelOneStepCompleteMajorant (q := q) (n := n) d g.value
        (sourceRGRawMaskedInput d mask (Function.update K i W)) R (fun _ _ => 1) y =
        C * ‖W (d.words i).length (a i) (x i)‖ := by
  classical
  intro a x
  let c := jetKernelOneStepWickMajorant d
    (jetKernelOneStepCovariance (q := q) g.value (fun j => y (Fin.castAdd n j))) R
  let f (j : Fin r) := ‖sourceRGRawMaskedInput d mask K j (a j) (x j)‖
  let C : ℝ := if mask i (a i) then (∏ j ∈ Finset.univ.erase i, f j) * c else 0
  have hc : 0 ≤ c := by unfold c jetKernelOneStepWickMajorant; positivity
  refine ⟨C, by unfold C; positivity, fun W => ?_⟩
  let F (j : Fin r) := ‖sourceRGRawMaskedInput d mask (Function.update K i W) j (a j) (x j)‖
  have hErase : (∏ j ∈ Finset.univ.erase i, F j) = ∏ j ∈ Finset.univ.erase i, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [F, f, sourceRGRawMaskedInput, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  unfold jetKernelOneStepCompleteMajorant jetKernelOneStepInputProduct
  simp only [one_mul, norm_prod]
  change (∏ j, F j) * c = _
  rw [← Finset.prod_erase_mul _ F (Finset.mem_univ i), hErase]
  by_cases h : mask i (a i)
  · simp only [F, C, sourceRGRawMaskedInput, Function.update_self, ite_eq_left h]
    exact mul_right_comm _ _ _
  · simp only [F, C, sourceRGRawMaskedInput, ite_eq_right h, norm_zero, mul_zero, zero_mul]

private theorem completeMajorant_update_tsum_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (d.words i).length → JetLeg) → Prop)
    {I J : Type*} (K : I → Fin r → SourceRGRawKernel)
    (i : Fin r) (V : J → SourceRGRawKernel) (R : ℝ) (hR : 0 ≤ R) :
    let Y := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let mass (u : I) (W : SourceRGRawKernel) (y : Y) :=
      jetKernelOneStepCompleteMajorant (q := q) (n := n) d g.value
        (sourceRGRawMaskedInput d mask (Function.update (K u) i W)) R (fun _ _ => 1) y
    (Summable (fun z : (I × Y) × J => mass z.1.1 (V z.2) z.1.2)) →
    Summable (fun z : I × Y => mass z.1 (fun n a x => ∑' v, V v n a x) z.2) := by
  intro Y mass hMass
  have hNonneg (u : I) (W : SourceRGRawKernel) (y : Y) : 0 ≤ mass u W y := by
    unfold mass jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    positivity
  have hSummed := ((summable_prod_of_nonneg (f := fun z : (I × Y) × J => mass z.1.1 (V z.2) z.1.2)
    (fun z => hNonneg z.1.1 _ z.1.2)).mp hMass).2
  refine hSummed.of_nonneg_of_le (fun z => hNonneg z.1 _ z.2) ?_
  rintro ⟨u,y⟩
  obtain ⟨F, hF₀, hFactor⟩ := completeMajorant_update_factor g d mask (K u) i R hR y
  change mass u (fun k a x => ∑' v, V v k a x) y ≤ ∑' v, mass u (V v) y
  simp_rw [show ∀ W, mass u W y = _ from hFactor, tsum_mul_left]
  by_cases hF : F = 0
  · simp only [hF, zero_mul, le_refl]
  · have hNorm := (summable_mul_left_iff hF).mp
        ((hMass.prod_factor (u,y)).congr (fun v => hFactor (V v)))
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hNorm) hF₀

/-- A single joint complete majorant justifies both exchanges when the two
labels belong to distinct children. The majorant for the partially summed
input follows by extracting the second child's norm from the input product. -/
theorem sourceRGRawColorContraction_two_updates_tsum_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (left right : Fin r) (hne : left ≠ right) (K : Fin r → SourceRGRawKernel)
    {I J : Type*} (U : I → SourceRGRawKernel) (V : J → SourceRGRawKernel)
    (R : ℝ) (hR : 0 ≤ R)
    (hGram : ∀ z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ),
      let C := jetKernelOneStepCovariance g.value z
      ‖renormalizedVertexCumulant d.family C‖ ≤ jetKernelOneStepWickMajorant d.family C R)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let Y := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    let US : SourceRGRawKernel := fun n a y => ∑' u, U u n a y
    let VS : SourceRGRawKernel := fun n a y => ∑' v, V v n a y
    let put (U₀ V₀ : SourceRGRawKernel) := Function.update (Function.update K left U₀) right V₀
    (Summable (fun z : (I × Y) × J => jetKernelOneStepCompleteMajorant (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawMaskedInput (q := d.pairs) (n := d.external) d.family d.mask (put (U z.1.1) (V z.2)))
      R (fun _ _ => 1) z.1.2)) →
    sourceRGRawColorContraction g r d (put US VS) d.external α x =
      ∑' u, ∑' v, sourceRGRawColorContraction g r d (put (U u) (V v)) d.external α x := by
  classical
  intro Y US VS put hMass
  let mass (u : I) (W : SourceRGRawKernel) (y : Y) :=
    jetKernelOneStepCompleteMajorant (q := d.pairs) (n := d.external) d.family g.value
      (sourceRGRawMaskedInput (q := d.pairs) (n := d.external) d.family d.mask (put (U u) W)) R (fun _ _ => 1) y
  change Summable (fun z : (I × Y) × J => mass z.1.1 (V z.2) z.1.2) at hMass
  have hPart : Summable (fun z : I × Y => mass z.1 VS z.2) :=
    completeMajorant_update_tsum_summable (q := d.pairs) (n := d.external) g d.family d.mask
      (fun u => Function.update K left (U u)) right V R hR hMass
  have hSwap (Y₀ Z₀ : SourceRGRawKernel) :
      put Y₀ Z₀ = Function.update (Function.update K right Z₀) left Y₀ := by
    exact Function.update_comm hne Y₀ Z₀ K
  have hMassLeft : Summable (fun z : I × Y =>
      jetKernelOneStepCompleteMajorant (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput (q := d.pairs) (n := d.external) d.family d.mask
          (Function.update (Function.update K right VS) left (U z.1))) R (fun _ _ => 1) z.2) := by
    apply hPart.congr
    intro z
    simp only [mass, hSwap]
  have hLeft := sourceRGRawColorContraction_update_tsum_of_completeMajorant g d left
    (Function.update K right VS) U R hGram hMassLeft α x
  have hMassRight (u : I) : Summable (fun z : J × Y => mass u (V z.1) z.2) := by
    let embed (z : J × Y) : (I × Y) × J := ((u,z.2),z.1)
    have hInjective : Function.Injective embed := by
      intro z w e
      have hv := congrArg (fun t : (I × Y) × J => t.2) e
      have hy := congrArg (fun t : (I × Y) × J => t.1.2) e
      exact Prod.ext hv hy
    refine (hMass.comp_injective hInjective).congr ?_
    rintro ⟨v,y⟩
    rfl
  rw [hSwap US VS]
  refine hLeft.trans ?_
  apply tsum_congr
  intro u
  rw [← hSwap (U u) VS]
  exact sourceRGRawColorContraction_update_tsum_of_completeMajorant g d right
    (Function.update K left (U u)) V R hGram (hMassRight u) α x

end TiltedIsing.Impl.RG
