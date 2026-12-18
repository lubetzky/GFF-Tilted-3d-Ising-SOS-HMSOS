-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedMarkedAnchorExchange
import TiltedIsing.Impl.RG.RouteBProjectedUnsignedOccurrenceMass

/-! # Exchange of both anchors in a split field allocation -/

public section

namespace TiltedIsing.Impl.RG

/-- The two profile-weighted singleton kernels pay a joint occurrence
majorant at their allocated degrees. Each anchor is restored independently. -/
theorem sourceRGRawCompleteMajorant_splitAnchors_summable_of_positionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hlen : ∀ i, 2 ≤ (d.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → SourceRGRawKernel) (left right : Fin (r + 1)) (hne : left ≠ right)
    {I J : Type*} (U : I → SourceRGRawKernel) (V : J → SourceRGRawKernel)
    (hOrd : ∀ i, i ≠ left → i ≠ right → ∃ W : JetKernel p, W.FiniteAt κ ρ s ∧ K i = W.value)
    (hLeft : Summable (fun z : I × (Fin (d.words left).length → JetLeg × (ℤ × ℤ)) =>
      ‖U z.1 (d.words left).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (hRight : Summable (fun z : J × (Fin (d.words right).length → JetLeg × (ℤ × ℤ)) =>
      ‖V z.1 (d.words right).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun z : (I × (Fin (q + q + n) → JetLeg × (ℤ × ℤ))) × J =>
      jetKernelOneStepCompleteMajorant (q := q) (n := n) d g.value
        (sourceRGRawMaskedInput (q := q) (n := n) d mask
          (Function.update (Function.update K left (U z.1.1)) right (V z.2))) R (fun _ _ => 1) z.1.2) := by
  classical
  let Y := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
  let Z := Fin (d.words right).length → JetLeg × (ℤ × ℤ)
  let W : SourceRGRawKernel := fun k a x => (∑' v, ‖V v k a x‖ : ℝ)
  have hSlices := (summable_prod_of_nonneg
    (f := fun z : Z × J => ‖V z.2 (d.words right).length (Prod.fst ∘ z.1) (Prod.snd ∘ z.1)‖)
    (fun _ => norm_nonneg _)).mp (hRight.comp_injective (Equiv.prodComm _ _).injective)
  have hPoint (a : Fin (d.words right).length → JetLeg) (x : Fin (d.words right).length → ℤ × ℤ) :
      Summable (fun v => ‖V v (d.words right).length a x‖) :=
    hSlices.1 (fun l => (a l, x l))
  have hW : Summable (fun y : Z =>
      ‖W (d.words right).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖) :=
    hSlices.2.congr (fun y => by
      dsimp only [W]
      rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)])
  have hOne := sourceRGRawCompleteMajorant_anchor_summable_of_positionMass
    (q := q) (n := n) G hs hρ d hlen mask (Function.update K right W) {left, right}
    left (Finset.mem_insert_self _ _) U (fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rw [Function.update_of_ne hi.2]
      exact hOrd i hi.1 hi.2) (fun i hi hiLeft => by
      simp only [Finset.mem_insert, Finset.mem_singleton, hiLeft, false_or] at hi
      subst i
      simpa only [Function.update_self] using hW) hLeft R hR
  apply sourceRGRawCompleteMajorant_joint_of_unsignedInput (q := q) (n := n)
    g d mask (fun u => Function.update K left (U u)) right V R hR hPoint
  refine hOne.congr (fun z : I × Y => ?_)
  exact congrArg (fun L : Fin (r + 1) → SourceRGRawKernel =>
    jetKernelOneStepCompleteMajorant (q := q) (n := n) d g.value
      (sourceRGRawMaskedInput (q := q) (n := n) d mask L) R (fun _ _ => 1) z.2)
    (Function.update_comm hne (U z.1) W K).symm

end TiltedIsing.Impl.RG
