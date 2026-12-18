-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityOrdinarySlot
import TiltedIsing.Impl.RG.JetKernelOneStepWickUnpin
import Mathlib.Tactic

public section

open Classical

namespace TiltedIsing.Impl.RG

private noncomputable def translateNormSum (U : SourceRGRawKernel) : SourceRGRawKernel :=
  fun n α x => ((∑' t : ℤ × ℤ, ‖U n α (fun l => x l + t)‖) : ℝ)

private theorem norm_translateNormSum (U : SourceRGRawKernel) (n : ℕ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ‖translateNormSum U n α x‖ = ∑' t : ℤ × ℤ, ‖U n α (fun l => x l + t)‖ := by
  unfold translateNormSum
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact tsum_nonneg (fun _ => norm_nonneg _)

private theorem translateNormSum_norm_translate (U : SourceRGRawKernel) (n : ℕ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    ‖translateNormSum U n α (fun i => x i + t)‖ = ‖translateNormSum U n α x‖ := by
  simp only [norm_translateNormSum, add_assoc]
  exact (Equiv.addLeft t).tsum_eq (fun u : ℤ × ℤ => ‖U n α (fun l => x l + u)‖)

private theorem translateNormSum_pinnedMass
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (U : SourceRGRawKernel) {n : ℕ} (pin : Fin n)
    (hU : Summable (fun y : Fin n → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
        ‖U n (fun j => (y j).1) (fun j => (y j).2)‖)) :
    Summable (fun y : {y : Fin n → JetLeg × (ℤ × ℤ) // (y pin).2 = 0} =>
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖translateNormSum U n (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ∧
    ∀ (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ), ‖U n α x‖ ≤ ‖translateNormSum U n α x‖ := by
  let Y := Fin n → JetLeg × (ℤ × ℤ)
  let M (y : Y) := (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y j).2)
  let N (y : Y) := ‖U n (fun j => (y j).1) (fun j => (y j).2)‖
  have hM (y : Y) : 0 < M y :=
    mul_pos (inv_pos.mpr (pow_pos hs _)) (Real.exp_pos _)
  have hle (y : Y) : M y ≤ sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) := by
    unfold M sourceAnchoredAreaWeight jetPositionWeight
    have hd := jetPositionDiameter_comap_le (Fin.cons (0 : ℤ × ℤ) (fun j => (y j).2)) Fin.succ
    have hd' : jetPositionDiameter (fun j => (y j).2) ≤
        jetPositionDiameter (Fin.cons (0 : ℤ × ℤ) (fun j => (y j).2)) := by
      simpa only [Function.comp_def, Fin.cons_succ] using hd
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hd') hs.le)) hκ))
      (inv_nonneg.mpr (pow_nonneg hs.le _))
  have h : Summable (fun y => M y * N y) := hU.of_nonneg_of_le
    (fun y => mul_nonneg (hM y).le (norm_nonneg _))
    (fun y => mul_le_mul_of_nonneg_right (hle y) (norm_nonneg _))
  let A := {y : Y // (y pin).2 = 0}
  let e : Y ≃ A × (ℤ × ℤ) := (jetWickUnpinEquiv pin).trans (Equiv.prodComm _ _)
  have he (y : A) (t : ℤ × ℤ) : e.symm (y, t) = fun j => ((y.val j).1, (y.val j).2 + t) := rfl
  have htrans (y : Y) (t : ℤ × ℤ) : M (fun j => ((y j).1, (y j).2 + t)) = M y := by
    unfold M jetPositionWeight
    rw [jetPositionDiameter_translate]
  have h' : Summable (fun v : A × (ℤ × ℤ) => M v.1 *
      ‖U n (fun j => (v.1.val j).1) (fun j => (v.1.val j).2 + v.2)‖) := by
    apply (h.comp_injective e.symm.injective).congr
    rintro ⟨y, t⟩
    change M (e.symm (y, t)) * N (e.symm (y, t)) = _
    rw [he, htrans]
  refine ⟨?_, ?_⟩
  · apply h'.prod.congr
    intro y
    change (∑' t : ℤ × ℤ, M y.val *
      ‖U n (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖) =
      M y.val * ‖translateNormSum U n (fun j => (y.val j).1) (fun j => (y.val j).2)‖
    rw [tsum_mul_left, norm_translateNormSum]
  · intro α x
    let z (t : ℤ × ℤ) : Y := fun j => (α j, x j + t)
    have hz : Function.Injective z := by
      intro t u htu
      exact add_left_cancel (congrArg Prod.snd (congrFun htu pin))
    let y₀ : Y := fun j => (α j, x j)
    have hMt (t : ℤ × ℤ) : M (z t) = M y₀ := htrans y₀ t
    have hrow : Summable (fun t => N (z t)) := by
      apply ((h.comp_injective hz).div_const (M y₀)).congr
      intro t
      change M (z t) * N (z t) / M y₀ = N (z t)
      rw [hMt, mul_div_cancel_left₀ _ (hM y₀).ne']
    rw [norm_translateNormSum]
    have hle := hrow.le_tsum (0 : ℤ × ℤ) (fun t _ => norm_nonneg (U n (fun j => (z t j).1)
      (fun j => (z t j).2)))
    simpa only [N, z, add_zero] using hle

/-- At a fixed occurrence family, one marked child supplies the absolute
anchor. Every other marked child can be bounded by its translation sum,
whose pinned mass is paid by its own absolute mass. -/
theorem sourceRGRawCompleteMajorant_of_mixed_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hlen : ∀ i, 2 ≤ (a.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → SourceRGRawKernel) (marked : Finset (Fin (r + 1)))
    (root : Fin (r + 1)) (hroot : root ∈ marked)
    (hordinary : ∀ i, i ∉ marked → ∃ V : JetKernel p, V.FiniteAt κ ρ s ∧ K i = V.value)
    (hmarked : ∀ i, i ∈ marked → Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖K i z.1 z.2.1 z.2.2‖))
    (C : ℝ) (hC : 0 ≤ C) :
    Summable (jetKernelOneStepCompleteMajorant a g.value
      (sourceRGRawMaskedInput a mask K) C (fun _ _ => 1)) := by
  let pivot (i : Fin (r + 1)) : Fin (a.words i).length := ⟨0, by have := hlen i; omega⟩
  let L (i : Fin (r + 1)) :=
    if i ∈ marked ∧ i ≠ root then translateNormSum (K i) else K i
  have hmass (i : Fin (r + 1)) (hi : i ∈ marked) :=
    sourceRGRawFixedDegree_anchoredMass_of_discMass hρ G.scale_pos hs (K i)
      (hmarked i hi) (a.words i).length
  have hbounds (i : Fin (r + 1)) (hi : i ∈ marked) :=
    translateNormSum_pinnedMass G.kappa_nonneg G.scale_pos (K i) (pivot i) (hmass i hi)
  refine sourceRGCompleteMajorant_summable_of_dominatedEndpoints G hs a
    (sourceRGRawMaskedInput a mask K) (fun i => L i (a.words i).length) ?_
    root pivot ?_ ?_ ?_ C hC
  · intro i α x
    have hb : ‖K i (a.words i).length α x‖ ≤ ‖L i (a.words i).length α x‖ := by
      by_cases hi : i ∈ marked ∧ i ≠ root
      · simp only [L, ite_eq_left hi]
        exact (hbounds i hi.1).2 α x
      · simp only [L, ite_eq_right hi, le_refl]
    unfold sourceRGRawMaskedInput
    split
    · exact hb
    · exact (norm_zero).trans_le (norm_nonneg _)
  · intro i hi α x t
    by_cases hm : i ∈ marked
    · have hc : i ∈ marked ∧ i ≠ root := ⟨hm, hi⟩
      simp only [L, ite_eq_left hc]
      exact translateNormSum_norm_translate _ _ _ _ _
    · obtain ⟨V, _, hV⟩ := hordinary i hm
      have hc : ¬(i ∈ marked ∧ i ≠ root) := fun h => hm h.1
      simp only [L, ite_eq_right hc, hV, V.norm_translate]
  · intro i hi
    by_cases hm : i ∈ marked
    · have hc : i ∈ marked ∧ i ≠ root := ⟨hm, hi⟩
      simpa only [L, ite_eq_left hc] using (hbounds i hm).1
    · obtain ⟨V, hV, he⟩ := hordinary i hm
      have hc : ¬(i ∈ marked ∧ i ≠ root) := fun h => hm h.1
      simpa only [L, ite_eq_right hc, he] using
        sourceRGRawOrdinary_pinnedMass_of_finiteAt hV hρ G.scale_pos hs _ (hlen i) (pivot i)
  · have hc : ¬(root ∈ marked ∧ root ≠ root) := fun h => h.2 rfl
    simpa only [L, ite_eq_right hc] using hmass root hroot

end TiltedIsing.Impl.RG

end
