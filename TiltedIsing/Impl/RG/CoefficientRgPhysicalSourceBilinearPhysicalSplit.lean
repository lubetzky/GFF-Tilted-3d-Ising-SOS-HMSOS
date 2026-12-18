-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearJetMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearPosition
import Mathlib.Tactic

/-! # Absolute assignment convergence for the physical bilinear subtraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators InnerProductSpace Classical

set_option backward.isDefEq.respectTransparency false in
/-- The actual jet correction can be added inside the signed Wick sum.
Absolute convergence holds on the full assignment space and hence for every
fixed retained word, including all permutations (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.bilinearJetCorrection_assignments_summable_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ b : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hb : 0 ≤ b)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N) :
    let a := d.family
    let K := Function.update (sourceRGRawMaskedInput a d.mask U) root
      (sourceRGRawBilinearJetCorrection d root order U)
    Summable fun z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) =>
      ‖jetKernelOneStepInputProduct a K z *
        renormalizedVertexCumulant a (fun i j =>
          g.value (z (sourceBlackBlock d.pairs d.external i))
            (z (sourceWhiteBlock d.pairs d.external j)))‖ := by
  intro a K
  obtain ⟨hcov, hOrd, hMark⟩ := hInputs.unweightedMasses_of_scale G.scale_pos hs₁ hb
  let M (z : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 (fun t => (z t).2) *
      ‖sourceRGRawMaskedInput a d.mask U root (fun t => (z t).1) (fun t => (z t).2)‖
  have hM₀ z : 0 ≤ M z := by
    unfold M sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hM : Summable M := hMark
  have hM' : Summable (fun z => s ^ jetWordOrder (fun t => (z t).1) * M z) :=
    hM.of_nonneg_of_le (fun z => mul_nonneg (pow_nonneg G.scale_pos.le _) (hM₀ z))
      (fun z => mul_le_of_le_one_left (hM₀ z) (pow_le_one₀ G.scale_pos.le hs₁))
  have hweighted := (sourceRGRawBilinearJetCorrection_anchoredMass_le_of_summable
    d root order U G.kappa_nonneg G.scale_pos.le
      (hM'.congr fun z => mul_left_comm _ _ _)).1
  let J (z : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    sourceAnchoredAreaWeight κ s 0 (fun t => (z t).2) *
      ‖sourceRGRawBilinearJetCorrection d root order U (fun t => (z t).1) (fun t => (z t).2)‖
  have hJ : Summable J := sourceRGJetMass_summable_of_weighted G.scale_pos hs₁
    (fun z t => (z t).1) (fun z => by unfold J sourceAnchoredAreaWeight jetPositionWeight; positivity)
    (hweighted.congr fun z => mul_left_comm _ _ _)
  let _ : NormedAddCommGroup G.gramSpace := G.normedGroup
  let _ : InnerProductSpace ℂ G.gramSpace := G.innerSpace
  let R := Real.sqrt (cΓ * s)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hA (v : JetLeg × (ℤ × ℤ)) : ‖G.left v‖ ≤ R :=
    (G.left_bound v).trans (mul_le_of_le_one_right hR (pow_le_one₀ G.scale_pos.le hs₁))
  have hB (v : JetLeg × (ℤ × ℤ)) : ‖G.right v‖ ≤ R :=
    (G.right_bound v).trans (mul_le_of_le_one_right hR (pow_le_one₀ G.scale_pos.le hs₁))
  have hmajor := sourceRGCompleteMajorant_summable_of_shellControl (q := d.pairs) (n := d.external) G hs₁ a K root pivot
    (fun i hi α x t => by simpa only [K, Function.update_of_ne hi] using hcov i hi α x t)
    (fun i hi => by simpa only [K, Function.update_of_ne hi] using hOrd i hi)
    (by simpa only [K, Function.update_self] using hJ)
  have ht := sourceRGCompleteTest_summable_of_anchoredMajorant (q := d.pairs) (n := d.external) a
    (fun i => (d.length i).symm ▸ d.even i) g.value K G.left G.right
    hR G.kappa_nonneg G.scale_pos G.gram hA hB hmajor id Function.injective_id 1 0
  have hz (v : Fin d.external → JetLeg × (ℤ × ℤ)) : sourceRGRetainedTestAngle v 0 = 0 := by
    simp [sourceRGRetainedTestAngle]
  simp only [id_eq, hz, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at ht
  exact ht

set_option backward.isDefEq.respectTransparency false in
/-- For each datum of the physical one-source branching term, the
zero-momentum-subtracted input contracts to the position-centered
term plus the supported jet correction. The shell and endpoint norms
supply convergence of both internal sums, including all retained
permutations (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.physicalBilinear_contraction_split_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ b : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1) (hb : 0 ≤ b)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (U : Fin (r + 1) → SourceRGRawKernel) (N : Fin (r + 1) → ℝ)
    (hInputs : CoefficientRgCenteredColorInputs d root pivot κ s b U N)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let a := d.family
    let K := sourceRGRawMaskedInput a d.mask U
    let T (J : (Fin (a.words root).length → JetLeg) →
        (Fin (a.words root).length → ℤ × ℤ) → ℂ) :=
      jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
        a g.value (Function.update K root J) α x
    T (sourceRGRawPhysicalBilinearWord d root order U) =
      T (sourceRGRawMixedBilinearWord d root order U) +
        T (sourceRGRawBilinearJetCorrection d root order U) := by
  intro a K T
  apply sourceRGRawPhysicalBilinear_contraction_split_of_summable g d root order U α x
  · intro π
    let f z := jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) z (α ∘ π) (x ∘ π)
    let b' := (Equiv.swap 0 1).trans order
    let R (e : Fin 2 ≃ Fin (a.words root).length) :=
      sourceRGRawLocalizedBilinearInput d root e U
    have hs (e : Fin 2 ≃ Fin (a.words root).length) :=
      (d.localizedBilinearPosition_summable_of_centeredInputs
        g G hs₁ root e U pivot hb hInputs α).1 (α ∘ π) (x ∘ π)
    refine ((hs order).add (hs b')).congr ?_
    intro z
    let W := sourceRGRawMixedBilinearWord d root order U
    have hord (e : Fin 2 ≃ Fin (a.words root).length) (i : Fin (r + 1)) (hi : i ≠ root) :
        R e i = K i := by
      simp only [R, K, sourceRGRawLocalizedBilinearInput, Function.update_of_ne hi]
      rfl
    have hp (A : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
        (Fin (a.words i).length → ℤ × ℤ) → ℂ)
        (hA : ∀ i, i ≠ root → A i = K i) :
        jetKernelOneStepInputProduct a A (f z) =
          A root (fun t => (f z ((a.words root).get t)).1)
            (fun t => (f z ((a.words root).get t)).2) *
            ∏ i ∈ Finset.univ.erase root,
              K i (fun t => (f z ((a.words i).get t)).1)
                (fun t => (f z ((a.words i).get t)).2) := by
      unfold jetKernelOneStepInputProduct
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
      congr 1
      exact Finset.prod_congr rfl (fun i hi => by rw [hA i (Finset.ne_of_mem_erase hi)])
    change _ * _ + _ * _ = jetKernelOneStepInputProduct a (Function.update K root W) (f z) * _
    rw [← add_mul, hp (R order) (hord order), hp (R b') (hord b'),
      hp (Function.update K root W) (fun i hi => Function.update_of_ne hi _ _),
      Function.update_self, ← add_mul,
      sourceRGRawLocalizedBilinearInput_root_swap_add d root order U]
    rfl
  · intro π
    let f z := jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) z (α ∘ π) (x ∘ π)
    have hf : Function.Injective f := by
      intro z z' h
      funext j
      simpa only [f, jetKernelOneStepOccurrences, Fin.append_left] using
        congrFun h (Fin.castAdd d.external j)
    have h := d.bilinearJetCorrection_assignments_summable_of_shellControl
      G hs₁ hb root order pivot U N hInputs
    refine (h.of_norm.comp_injective hf).congr ?_
    intro z
    simp only [Function.comp_apply, f, jetKernelOneStepOccurrences,
      sourceBlackBlock, sourceWhiteBlock, Function.Embedding.trans_apply,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.append_left]
    rfl

end TiltedIsing.Impl.RG
