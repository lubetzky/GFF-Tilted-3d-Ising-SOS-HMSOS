-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorAllocation
public import TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickTaylor
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsVertex
import Mathlib.Tactic

/-! # Absolute Wick rows for one actual fixed allocation -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

private theorem normalizedShell_channel_le_wickMajorant
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (z : Fin (q + q) → JetLeg × Pt) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    let C := jetKernelOneStepCovariance g.value z
    ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ ≤
      jetKernelOneStepWickMajorant a C (Real.sqrt (cΓ * s)) := by
  intro C
  let R := Real.sqrt (cΓ * s)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hq := renormalizedVertexBBF_residual_degree h.1.property h.2.val
  have hB := bbfChannel_norm_le_gram G a z h.1.val h.1.property h.2.val
  dsimp only at hB
  have hJet (m : ℕ) : s ^ m ≤ 1 := pow_le_one₀ G.scale_pos.le hs
  have hRpow : R ^ (2 * (q - h.1.val.toList.length)) = (cΓ * s) ^ (q - r) := by
    rw [pow_mul, hq.2.2]
    congr 1
    exact Real.sq_sqrt (mul_nonneg G.gram_pos.le G.scale_pos.le)
  refine hB.trans ?_
  have H : ‖contractionCovarianceProduct C h.2.val‖ *
      (cΓ * s) ^ (q - r) ≤ jetKernelOneStepWickMajorant a C R := by
    rw [← hRpow]
    unfold jetKernelOneStepWickMajorant
    let b (S : Finset (ForestPair (Fin (r+1)))) (c : ContractionHistory q S.toList.length) :=
      ‖contractionCovarianceProduct C c‖ * R ^ (2 * (q - S.toList.length))
    have hb (S c) : 0 ≤ b S c := by unfold b; positivity
    exact (Finset.single_le_sum (f := b h.1.val) (fun c _ => hb _ c) h.2.property).trans
      (Finset.single_le_sum (f := fun S => ∑ c ∈ compatibleContractionHistories S.toList
        a.blackVertex a.whiteVertex, b S c) (fun S _ => Finset.sum_nonneg fun c _ => hb S c) h.1.property)
  refine le_trans ?_ H
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (by positivity [G.gram_pos, G.scale_pos]) (hJet _)) (norm_nonneg _)

/-- The positive complete occurrence majorant controls the signed Wick
terms on each fixed outgoing word and each original retained permutation. -/
theorem sourceRGRawColorContraction_wickRows_summable_of_completeMajorant
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1)
    {r : ℕ} (D : JetKernelOneStepColorDatum (r + 1)) (K : Fin (r + 1) → Raw)
    (h : Summable (jetKernelOneStepCompleteMajorant D.family g.value
      (sourceRGRawMaskedInput D.family D.mask K) (Real.sqrt (cΓ * s)) (fun _ _ => 1)))
    (α : Fin D.external → JetLeg) (x : Fin D.external → Pt) :
    Summable fun u => ‖sourceRGOutgoingWickTerm g D K α x u‖ := by
  let I := Fin (D.pairs + D.pairs) → JetLeg × Pt
  let H := JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex
  let P := Equiv.Perm (Fin D.external)
  let R := Real.sqrt (cΓ * s)
  let A := sourceRGRawMaskedInput D.family D.mask K
  let f (π : P) (u : I × H) := ‖sourceRGOutgoingWickTerm g D K α x (π,u)‖
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun π : P => ?_, Summable.of_finite⟩
  apply (Equiv.prodComm H I).summable_iff.mp
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun b : H => ?_, Summable.of_finite⟩
  let e (z : I) := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
  have he : Function.Injective e := by
    intro z z' hh
    funext i
    simpa only [e, jetKernelOneStepOccurrences, Fin.append_left] using
      (congrFun hh (Fin.castAdd D.external i))
  let C : ℝ := ‖((D.external.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
    jetKernelOneStepDatumNormalization D.family‖
  refine ((h.comp_injective he).mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro z
  have hB := normalizedShell_channel_le_wickMajorant G hs D.family z b
  have hw : C * ‖jetKernelOneStepInputProduct D.family A (e z)‖ ≥ 0 :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT := mul_le_mul_of_nonneg_left hB hw
  change ‖sourceRGOutgoingWickTerm g D K α x (π,z,b)‖ ≤
    C * jetKernelOneStepCompleteMajorant (q := D.pairs) (n := D.external)
      D.family g.value A R (fun _ _ => 1)
        (jetKernelOneStepOccurrences (q := D.pairs) (n := D.external) z (α ∘ π) (x ∘ π))
  rw [jetKernelOneStepCompleteMajorant_occurrences (q := D.pairs) (n := D.external) D.family g.value A R
    (fun _ _ => 1) (α ∘ π) (x ∘ π) z]
  have hL : ‖sourceRGOutgoingWickTerm g D K α x (π,z,b)‖ =
      (C * ‖jetKernelOneStepInputProduct D.family A (e z)‖) *
        ‖renormalizedVertexBBFChannel D.family (jetKernelOneStepCovariance g.value z) b.1.val b.2.val‖ := by
    simp only [C, A, e, sourceRGOutgoingWickTerm, norm_mul]
    ac_rfl
  rw [hL, one_mul]
  unfold jetKernelOneStepKernelMajorant
  change _ ≤ C * (‖jetKernelOneStepInputProduct D.family A (e z)‖ *
    jetKernelOneStepWickMajorant D.family (jetKernelOneStepCovariance g.value z) R)
  rw [← mul_assoc]
  exact hT

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The native allocation in the signed Taylor comparison has absolutely
summable Wick rows on its original index and at each retained coordinate. -/
theorem p8YNativeAllocatedWickRows_of_colorInvariant
    (j : ℕ) {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ) (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m r : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (D : JetKernelOneStepColorDatum (r+1))
    (o : Fin (List.ofFn e).length → Fin (r+1)) (α : Fin D.external → JetLeg) (x : Fin D.external → Pt) :
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n α x => T.signedLatticeReadout j n α x l.get
    Summable fun u => ‖sourceRGOutgoingWickTerm g D (fun i => V (subword (List.ofFn e) o i)) α x u‖ := by
  intro g V
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hlen (i : Fin (r+1)) : 2 ≤ (D.family.words i).length := by rw [D.length]; omega
  apply sourceRGRawColorContraction_wickRows_summable_of_completeMajorant G hs
  exact p8YColorAllocation_completeMajorant T j H hs hρ hI hK hV e D.family o hlen D.mask
    (fun i => V (subword (List.ofFn e) o i)) (fun _ => Or.inr rfl) _ (Real.sqrt_nonneg _)

end TiltedIsing.Impl.RG
