-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedMixedOccurrenceMass

/-! # Absolute occurrence exchange for all the children of an allocation -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Classical in
/-- Restoring independent source anchors for all children preserves the
complete occurrence bound when the sum of the norms at each child pays
its absolute position mass. An ordinary child may use a one-point index. -/
theorem sourceRGRawCompleteMajorant_joint_of_childPositionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hlen : ∀ i, 2 ≤ (d.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    {I : Fin (r + 1) → Type*} (V : (i : Fin (r + 1)) → I i → SourceRGRawKernel)
    (K : Fin (r + 1) → SourceRGRawKernel)
    (marked : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ marked)
    (R : ℝ) (hR : 0 ≤ R) :
    let U : Fin (r + 1) → SourceRGRawKernel := fun i k a x =>
      if i ∈ marked then ((∑' u, ‖V i u k a x‖ : ℝ) : ℂ) else K i k a x
    (∀ i, i ∉ marked → ∃ W : JetKernel p, W.FiniteAt κ ρ s ∧ K i = W.value) →
    (∀ i, i ∈ marked → Summable (fun z : I i × (Fin (d.words i).length → JetLeg × (ℤ × ℤ)) =>
      ‖V i z.1 (d.words i).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) →
    (∀ i, i ∉ marked → ∀ (a : Fin (d.words i).length → JetLeg) x,
      Summable (fun u => ‖V i u (d.words i).length a x‖) ∧
        (∑' u, ‖V i u (d.words i).length a x‖) = ‖K i (d.words i).length a x‖) →
    Summable (fun z : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × ((i : Fin (r + 1)) → I i) =>
      jetKernelOneStepCompleteMajorant d g.value (sourceRGRawMaskedInput d mask
        (fun i => V i (z.2 i))) R (fun _ _ => 1) z.1) := by
  classical
  intro U hOrd hMark hOther
  let Y := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
  let mass (y : Y) (u : (i : Fin (r + 1)) → I i) :=
    jetKernelOneStepCompleteMajorant d g.value
      (sourceRGRawMaskedInput d mask (fun i => V i (u i))) R (fun _ _ => 1) y
  have hU (i : Fin (r + 1)) (hi : i ∈ marked) :
      Summable (fun y : Fin (d.words i).length → JetLeg × (ℤ × ℤ) =>
        ‖U i (d.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖) := by
    have h := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp
      ((hMark i hi).comp_injective (Equiv.prodComm _ _).injective)
    exact h.2.congr (fun y => by
      simp only [U, ite_eq_left hi]
      rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
      rfl)
  have hMass := sourceRGRawCompleteMajorant_of_markedPositionMass G hs hρ d hlen mask
    U marked root hroot (fun i hi => by
      simpa only [U, ite_eq_right hi] using hOrd i hi) hU R hR
  have hWick (y : Y) : 0 ≤ jetKernelOneStepWickMajorant d
      (jetKernelOneStepCovariance g.value (fun i => y (Fin.castAdd n i))) R := by
    unfold jetKernelOneStepWickMajorant
    positivity
  have hSlice (y : Y) : Summable (mass y) ∧
      (∑' u, mass y u) ≤ jetKernelOneStepCompleteMajorant d g.value
        (sourceRGRawMaskedInput d mask U) R (fun _ _ => 1) y := by
    let a i (j : Fin (d.words i).length) := (y ((d.words i).get j)).1
    let x i (j : Fin (d.words i).length) := (y ((d.words i).get j)).2
    let f i (u : I i) := ‖sourceRGRawMaskedInput d mask (fun _ => V i u) i (a i) (x i)‖
    have hPoint (i : Fin (r + 1)) :
        Summable (fun u => ‖V i u (d.words i).length (a i) (x i)‖) := by
      by_cases hi : i ∈ marked
      · exact (hMark i hi).comp_injective (fun v w e => congrArg Prod.fst e :
          Function.Injective (fun v => (v, fun l => (a i l, x i l))))
      · exact (hOther i hi (a i) (x i)).1
    have hf (i : Fin (r + 1)) : Summable (f i) := by
      by_cases h : mask i (a i)
      · simpa only [f, sourceRGRawMaskedInput, ite_eq_left h] using hPoint i
      · simp [f, sourceRGRawMaskedInput, h]
    have hNorm (i : Fin (r + 1)) : (∑' u, f i u) = ‖sourceRGRawMaskedInput d mask U i (a i) (x i)‖ := by
      by_cases h : mask i (a i)
      · by_cases hi : i ∈ marked
        · simp only [f, sourceRGRawMaskedInput, ite_eq_left h, U, ite_eq_left hi, Complex.norm_real,
            Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
        · simpa only [f, sourceRGRawMaskedInput, ite_eq_left h, U, ite_eq_right hi] using
            (hOther i hi (a i) (x i)).2
      · simp [f, sourceRGRawMaskedInput, h]
    obtain ⟨hSum, hLe⟩ := jetKernelOneStep_fintype_product_rows f
      (fun i => ‖sourceRGRawMaskedInput d mask U i (a i) (x i)‖)
      (fun _ _ => norm_nonneg _) hf (fun i => (hNorm i).le)
    let w := jetKernelOneStepWickMajorant d
      (jetKernelOneStepCovariance g.value (fun i => y (Fin.castAdd n i))) R
    have hFactor (u : (i : Fin (r + 1)) → I i) : mass y u = (∏ i, f i (u i)) * w := by
      simp only [mass, jetKernelOneStepCompleteMajorant, one_mul, jetKernelOneStepInputProduct,
        norm_prod, w]
      congr 1
    refine ⟨(hSum.mul_right w).congr (fun u => (hFactor u).symm), ?_⟩
    simp only [hFactor, tsum_mul_right]
    simpa only [jetKernelOneStepCompleteMajorant, one_mul, jetKernelOneStepInputProduct,
      norm_prod, a, x, w] using mul_le_mul_of_nonneg_right hLe (hWick y)
  have hNN (z : Y × ((i : Fin (r + 1)) → I i)) : 0 ≤ mass z.1 z.2 := by
    unfold mass jetKernelOneStepCompleteMajorant
    simp only [one_mul]
    exact mul_nonneg (norm_nonneg _) (hWick z.1)
  exact (summable_prod_of_nonneg hNN).2 ⟨fun y => (hSlice y).1,
    hMass.of_nonneg_of_le (fun y => tsum_nonneg fun u => hNN (y, u)) (fun y => (hSlice y).2)⟩

end TiltedIsing.Impl.RG
end
