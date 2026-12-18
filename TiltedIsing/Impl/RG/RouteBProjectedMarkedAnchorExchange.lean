-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSplitOccurrenceExchange
public import TiltedIsing.Impl.RG.RouteBProjectedMixedOccurrenceMass
import all TiltedIsing.Impl.RG.RouteBProjectedSplitOccurrenceExchange

/-! # Absolute anchor exchange in marked field allocations -/

public section

namespace TiltedIsing.Impl.RG

private theorem anchorMajorant_of_unsignedPositionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hlen : ∀ i, 2 ≤ (d.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → SourceRGRawKernel) (marked : Finset (Fin (r + 1)))
    (root : Fin (r + 1)) (hroot : root ∈ marked)
    {I : Type*} (U : I → SourceRGRawKernel)
    (hOrd : ∀ i, i ∉ marked → ∃ V : JetKernel p, V.FiniteAt κ ρ s ∧ K i = V.value)
    (hOther : ∀ i, i ∈ marked → i ≠ root → Summable (fun y :
      Fin (d.words i).length → JetLeg × (ℤ × ℤ) =>
        ‖K i (d.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖))
    (hPoint : ∀ (a : Fin (d.words root).length → JetLeg)
      (x : Fin (d.words root).length → ℤ × ℤ), Summable (fun u => ‖U u (d.words root).length a x‖))
    (hW : Summable (fun y : Fin (d.words root).length → JetLeg × (ℤ × ℤ) =>
      ∑' u, ‖U u (d.words root).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖))
    (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun z : I × (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) =>
      jetKernelOneStepCompleteMajorant (q := q) (n := n) d g.value
        (sourceRGRawMaskedInput (q := q) (n := n) d mask (Function.update K root (U z.1))) R (fun _ _ => 1) z.2) := by
  classical
  let Y := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
  let W : SourceRGRawKernel := fun k a x => (∑' u, ‖U u k a x‖ : ℝ)
  let T := Function.update K root W
  have ho (i : Fin (r + 1)) (hi : i ∉ marked) :
      ∃ V : JetKernel p, V.FiniteAt κ ρ s ∧ T i = V.value := by
    have he : i ≠ root := fun eq => hi (eq.symm ▸ hroot)
    simpa only [T, Function.update_of_ne he] using hOrd i hi
  have hm (i : Fin (r + 1)) (hi : i ∈ marked) :
      Summable (fun y : Fin (d.words i).length → JetLeg × (ℤ × ℤ) =>
        ‖T i (d.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖) := by
    by_cases he : i = root
    · subst i
      simp only [T, Function.update_self, W, Complex.norm_real,
        Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
      exact hW
    · simpa only [T, Function.update_of_ne he] using hOther i hi he
  let mass (V : SourceRGRawKernel) : Y → ℝ :=
    jetKernelOneStepCompleteMajorant (q := q) (n := n) d g.value
      (sourceRGRawMaskedInput (q := q) (n := n) d mask (Function.update K root V)) R (fun _ _ => 1)
  have hUnsigned : Summable (mass W) := by
    unfold mass
    exact sourceRGRawCompleteMajorant_of_markedPositionMass (q := q) (n := n)
      G hs hρ d hlen mask T marked root hroot ho hm R hR
  have hFactor (y : Y) : ∃ (C : ℝ), 0 ≤ C ∧ ∀ V : SourceRGRawKernel,
      mass V y = C * ‖V (d.words root).length
        (fun l => (y ((d.words root).get l)).1) (fun l => (y ((d.words root).get l)).2)‖ :=
    completeMajorant_update_factor (q := q) (n := n) g d mask K root R hR y
  have hNonneg (z : Y × I) : 0 ≤ mass (U z.2) z.1 := by
    obtain ⟨C, hC, hEq⟩ := hFactor z.1
    rw [hEq]
    exact mul_nonneg hC (norm_nonneg _)
  have hRow (y : Y) :
      Summable (fun u => mass (U u) y) ∧ (∑' u, mass (U u) y) = mass W y := by
    obtain ⟨C, _, hEq⟩ := hFactor y
    let a (l : Fin (d.words root).length) := (y ((d.words root).get l)).1
    let x (l : Fin (d.words root).length) := (y ((d.words root).get l)).2
    refine ⟨((hPoint a x).mul_left C).congr (fun u => (hEq (U u)).symm), ?_⟩
    simp only [hEq, tsum_mul_left, W, Complex.norm_real]
    let m := ∑' u, ‖U u (d.words root).length a x‖
    change C * m = C * ‖m‖
    exact congrArg (C * ·) (Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)).symm
  have hJoint : Summable (fun z : Y × I => mass (U z.2) z.1) :=
    (summable_prod_of_nonneg hNonneg).mpr
      ⟨fun y => (hRow y).1, hUnsigned.congr (fun y => (hRow y).2.symm)⟩
  exact hJoint.prod_symm

/-- Sum a marked child jointly over its anchor and all its positions.
The resulting absolute kernel pays the complete occurrence majorant,
which can then be summed jointly with the original anchor. -/
theorem sourceRGRawCompleteMajorant_anchor_summable_of_positionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hlen : ∀ i, 2 ≤ (d.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → SourceRGRawKernel) (marked : Finset (Fin (r + 1)))
    (root : Fin (r + 1)) (hroot : root ∈ marked)
    {I : Type*} (U : I → SourceRGRawKernel)
    (hOrd : ∀ i, i ∉ marked → ∃ V : JetKernel p, V.FiniteAt κ ρ s ∧ K i = V.value)
    (hOther : ∀ i, i ∈ marked → i ≠ root → Summable (fun y :
      Fin (d.words i).length → JetLeg × (ℤ × ℤ) =>
        ‖K i (d.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖))
    (hRoot : Summable (fun z : I × (Fin (d.words root).length → JetLeg × (ℤ × ℤ)) =>
      ‖U z.1 (d.words root).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun z : I × (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) =>
      jetKernelOneStepCompleteMajorant (q := q) (n := n) d g.value
        (sourceRGRawMaskedInput (q := q) (n := n) d mask (Function.update K root (U z.1))) R (fun _ _ => 1) z.2) := by
  have hSlices := (summable_prod_of_nonneg
    (f := fun z : (Fin (d.words root).length → JetLeg × (ℤ × ℤ)) × I =>
      ‖U z.2 (d.words root).length (Prod.fst ∘ z.1) (Prod.snd ∘ z.1)‖)
    (fun _ => norm_nonneg _)).mp (hRoot.comp_injective (Equiv.prodComm _ _).injective)
  have hPoint (a : Fin (d.words root).length → JetLeg) (x : Fin (d.words root).length → ℤ × ℤ) :
      Summable (fun u => ‖U u (d.words root).length a x‖) := by
    exact hSlices.1 (fun l => (a l, x l))
  exact anchorMajorant_of_unsignedPositionMass (q := q) (n := n)
    G hs hρ d hlen mask K marked root hroot U hOrd hOther hPoint hSlices.2 R hR

end TiltedIsing.Impl.RG
