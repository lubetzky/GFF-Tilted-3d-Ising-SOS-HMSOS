-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPolynomialExhaustion
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFullDatumPath

import Mathlib.Tactic

/-! # Physical signed derivative of a color-selected contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann
open scoped BigOperators

/-- At a pinned output, differentiate the complete internal sum in the
unit Gram normalization. The shell control supplies the absolute
convergence at each node of the finite interpolation grid. -/
theorem physicalNormalizedContraction_hasDerivAt_signedMarks
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g dg : JetKernelOneStepPairingData p) (κ b s c₁ cΓ d : ℝ)
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s (d * c₁) (d * cΓ))
    (hd : 0 < d) (hb : 0 < b)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (α : Fin a.external → JetLeg) (x : Fin a.external → ℤ × ℤ)
    (hx : x ⟨0, by have hn := a.nonconstant; change 2 ≤ a.external at hn; omega⟩ = 0) :
    let G := jetKernelOneStepUnitPairing s (2 * cΓ) g.value
    let dG := jetKernelOneStepUnitPairing s (2 * cΓ) dg.value
    let F := jetKernelOneStepMaskedInput a.family a.mask (fun i => ((K i).rescaleJets s).smul 1)
    let c : ℂ := (((2 * cΓ * s : ℝ) : ℂ)⁻¹) ^ a.pairs * (s : ℂ) ^ jetWordOrder α
    let M := fun z : Fin (a.pairs + a.pairs) → JetLeg × (ℤ × ℤ) =>
      jetWickCompleteSignedMarks a.family G dG F (jetKernelOneStepOccurrences z α x)
    Summable (fun z => ‖M z‖) ∧
      HasDerivAt (fun θ : ℂ => jetKernelOneStepNormalizedContraction a.family (g.perturb dg θ).value
        (jetKernelOneStepMaskedInput a.family a.mask K) α x)
        ((c⁻¹ * jetKernelOneStepDatumNormalization a.family) * ∑' z, M z) 0 := by
  intro G dG F c M
  let pin : Fin a.external := ⟨0, by have hn := a.nonconstant; change 2 ≤ a.external at hn; omega⟩
  let v := jetPropagatorMarkNodes d a.pairs
  have heven (i : Fin (r + 1)) : Even (a.family.words i).length := (a.length i).symm ▸ a.even i
  have hpencil (θ : ℂ) :
      jetKernelOneStepUnitPairing s (2 * cΓ) (g.perturb dg θ).value =
        fun l m => G l m + θ * dG l m := by
    funext l m
    dsimp [G, dG, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, JetKernelOneStepPairingData.perturb]
    ring
  have hnodes (j : Fin (a.pairs + 1)) :
      Summable (fun z : Fin (a.pairs + a.pairs) → JetLeg × (ℤ × ℤ) =>
        jetKernelOneStepInputProduct a.family F (jetKernelOneStepOccurrences z α x) *
          renormalizedVertexCumulant a.family
            (jetKernelOneStepCovariance (fun l m => G l m + v j * dG l m) z)) := by
    let R := S.perturb T hd (v j) (jetPropagatorMarkNodes_norm_le d a.pairs hd j)
    letI gramGroup := R.normedGroup
    letI gramSpace := R.innerSpace
    let I := fun _ : Fin (r + 1) => Unit
    let KK := fun (i : Fin (r + 1)) (_ : Unit) => K i
    have hKK (i : Fin (r + 1)) : (∑' t : I i, (KK i t).normAt κ b s) < ⊤ := by
      simpa only [tsum_fintype, Fintype.sum_unique, KK, JetKernel.FiniteAt] using hK i
    have hfull := jetKernelTreePhysical_joint_complete_summable a (g.perturb dg (v j))
      R.left R.right κ b s (2 * c₁) (2 * cΓ) hb R.kappa_nonneg R.scale_pos
      R.line_pos.le R.gram_pos R.gram R.left_bound R.right_bound R.line_summable R.line_bound I KK hKK
    have hgram := jetKernelOneStep_unit_gram s (2 * cΓ) R.scale_pos R.gram_pos
      (g.perturb dg (v j)).value R.left R.right R.gram R.left_bound R.right_bound
    have hjoint := jetKernelTreeContraction_joint_summable_of_complete_majorant
      (q := a.pairs) (n := a.external) a.family heven
      (jetKernelOneStepUnitPairing s (2 * cΓ) (g.perturb dg (v j)).value)
      (jetKernelOneStepUnitVector s (2 * cΓ) R.left)
      (jetKernelOneStepUnitVector s (2 * cΓ) R.right) 1 (by norm_num)
      hgram.1 hgram.2.1 hgram.2.2 I (fun i _ => F i)
      (fun _ y => (s ^ 2)⁻¹ * jetPositionWeight κ s y) pin
      hfull α x hx
      (mul_pos (inv_pos.mpr (sq_pos_of_pos R.scale_pos)) (Real.exp_pos _))
    have hi : Function.Injective (fun z : Fin (a.pairs + a.pairs) → JetLeg × (ℤ × ℤ) =>
        ((fun _ : Fin (r + 1) => ()), z)) := fun _ _ h => congrArg Prod.snd h
    have hh := hjoint.comp_injective hi
    simp only [hpencil, Function.comp_def] at hh
    exact hh.of_norm
  obtain ⟨hm, hder⟩ := wickContraction_hasDerivAt_signedMarks_of_node_summable
    a.family heven G dG F α x v (jetPropagatorMarkNodes_injective d a.pairs hd) hnodes
  refine ⟨hm, ?_⟩
  have hc : c ≠ 0 := by
    dsimp only [c]
    apply mul_ne_zero
    · apply pow_ne_zero
      exact inv_ne_zero (by exact_mod_cast (mul_pos (by linarith [S.gram_pos]) S.scale_pos).ne')
    · exact pow_ne_zero _ (by exact_mod_cast S.scale_pos.ne')
  apply (hder.const_mul (c⁻¹ * jetKernelOneStepDatumNormalization a.family)).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro θ
  have h := jetKernelOneStep_masked_scaled_unit_transport a.family heven a.mask K (fun _ => 1)
    (g.perturb dg θ).value s (2 * cΓ) S.scale_pos α x
  simp only [Finset.prod_const_one, one_mul] at h
  rw [hpencil θ] at h
  change jetKernelOneStepDatumNormalization a.family *
      jetKernelOneStepContraction a.family (fun l m => G l m + θ * dG l m) F α x =
    c * jetKernelOneStepNormalizedContraction a.family (g.perturb dg θ).value
      (jetKernelOneStepMaskedInput a.family a.mask K) α x at h
  dsimp only
  rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end TiltedIsing.Impl.RG.Packet3
