-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeSampledPositive
public import TiltedIsing.Impl.RG.JetKernelTreeRootSeriesIdentities
import TiltedIsing.Impl.RG.JetKernelSamplingTrimSeries
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelTrimLocalCongruence
import Mathlib.Tactic

/-! # Signed identification of the sampled tree step
 A valid sampler controls both signed
summation through trim and the representative of the resulting flow step. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

set_option backward.isDefEq.respectTransparency false in
/-- The normalized irrelevant carry appears once, while the trimming
operator applies separately to the two contracted root roles. The
finiteness premises are only the domains of the proved additivity
theorem and are discharged by the one-step norm bounds. -/
theorem jetKernelTree_sampled_trimmed_integration_split_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (D : InfraredShellData) (h : ℕ) (s : ℝ) (l : JetLocalCoefficients)
    (I : JetKernel p) (ζ : ℂ) (κ ρ : ℝ)
    (hI : I.IsIrrelevant) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hd : JetSamplingKernel.Valid D (h + 1))
    (hIf : (I.normalize ζ).FiniteAt κ ρ (s / 2))
    (hSf : ((((jetKernelCanonicalIntegration g).selfPart h
      ((JetKernel.localize p s l).add I)).normalize ζ)).FiniteAt κ ρ (s / 2))
    (hBf : ((((jetKernelCanonicalIntegration g).branchingPart h
      ((JetKernel.localize p s l).add I)).normalize ζ)).FiniteAt κ ρ (s / 2)) :
    ((((jetKernelCanonicalIntegration g).integration h
      ((JetKernel.localize p s l).add I)).normalize ζ).trim D (h + 1)) =
      ((I.normalize ζ).add
        ((((jetKernelCanonicalIntegration g).selfPart h I).normalize ζ).trim D (h + 1))).add
          ((((jetKernelCanonicalIntegration g).branchingPart h
            ((JetKernel.localize p s l).add I)).normalize ζ).trim D (h + 1)) := by
  let G := jetKernelCanonicalIntegration g
  let L := JetKernel.localize p s l
  let V := L.add I
  let S := (G.selfPart h V).normalize ζ
  let B := (G.branchingPart h V).normalize ζ
  have hLf := JetKernel.normalize_localize_finiteAt p s l ζ κ ρ (s / 2)
  have hadd {K J : JetKernel p} (hK : K.FiniteAt κ ρ (s / 2))
      (hJ : J.FiniteAt κ ρ (s / 2)) : (K.add J).FiniteAt κ ρ (s / 2) :=
    (K.add_normAt_le J κ ρ (s / 2) (by positivity)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hK,hJ⟩)
  change ((((L.add I).add (G.selfPart h V)).add (G.branchingPart h V)).normalize ζ).trim
    D (h + 1) = _
  rw [JetKernel.normalize_add, JetKernel.normalize_add, JetKernel.normalize_add]
  rw [JetKernel.trim_add_of_finiteAt (hadd (hadd hLf hIf) hSf) hBf hκ hρ (by positivity) D (h + 1) hd,
    JetKernel.trim_add_of_finiteAt (hadd hLf hIf) hSf hκ hρ (by positivity) D (h + 1) hd,
    JetKernel.trim_add_of_finiteAt hLf hIf hκ hρ (by positivity) D (h + 1) hd,
    JetKernel.trim_normalize_localize, (hI.normalize ζ).trim_eq]
  have hzero : (JetKernel.zero p).add (I.normalize ζ) = I.normalize ζ := by
    apply JetKernel.ext_value
    funext n a x
    exact zero_add _
  rw [hzero]
  rw [jetCanonicalSelfPart_trim_add_local g h s l I ζ D (h + 1)]

set_option backward.isDefEq.respectTransparency false in
/-- The explicitly expanded carry/self/branching tree step is exactly
one step of the physical integration followed by root trimming. -/
theorem jetKernelTreeSampledPositiveStepTerm_tsum_eq_of_trimBound
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (h : ℕ) (κ ρ s c₁ cΓ ε cR i : ℝ) (l : JetLocalCoefficients) (ζ : ℂ)
    (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hε : 0 ≤ ε) (hεsmall : ε ≤ 1 / 96)
    (hcR : 0 ≤ cR) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hd : JetSamplingKernel.Valid D (h + 1))
    (htrim : ∀ K : JetKernel p, (K.trim D (h + 1)).normAt κ ρ (s / 2) ≤
      ENNReal.ofReal cR * K.pretrimNorm κ ρ s)
    {I : Type*} (K : I → JetKernel p) (hI : ∀ t, (K t).IsIrrelevant)
    (hi : 0 ≤ i) (hK : (∑' t, (K t).normAt κ ρ s) ≤ ENNReal.ofReal i)
    (hnu : ∀ w, ‖l.nu w‖ ≤ ε) (hv : ∀ w a, ‖l.slope w a‖ ≤ ε)
    (hq : ‖l.quartic‖ ≤ ε)
    (hsmall : (c₁ / cΓ) * ((6 * ρ ^ 2 + ρ ^ 4) * ε + i) ≤ 1) :
    JetKernel.tsum (jetKernelTreeSampledPositiveStepTerm (jetKernelCanonicalIntegration g) D h K s l ζ) =
      ((((jetKernelCanonicalIntegration g).integration h
        ((JetKernel.localize p s l).add (JetKernel.tsum K))).normalize ζ).trim D (h + 1)) := by
  let G := jetKernelCanonicalIntegration g
  let x := (6 * ρ ^ 2 + ρ ^ 4) * ε + i
  let KI := jetKernelTreeInputFamily s l K
  let IK := JetKernel.tsum K
  let V := (JetKernel.localize p s l).add IK
  let Self := fun zi : JetKernelOneStepCanonicalSelfIndex × I =>
    (JetKernel.oneStepCanonicalSelf (g h) zi.1 (K zi.2)).normalize ζ
  let Branch := jetKernelTreeBranchingTerm G h KI ζ
  let Step := jetKernelTreeSampledPositiveStepTerm G D h K s l ζ
  have hs := S.scale_pos
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg S.line_pos.le S.gram_pos.le
  have hA : G.OneStepEstimate h κ ρ s c₁ cΓ jetKernelOneStepSelfConstant ε ζ :=
    S.oneStepEstimate ρ ε ζ hρ hεsmall
  have hKf := hK.trans_lt ENNReal.ofReal_lt_top
  have hKcoeff := jetKernelTree_coefficient_summable_all K κ ρ s hρ hs hKf
  have hKI : (∑' t, (KI t).normAt κ ρ s) ≤ ENNReal.ofReal x := by
    apply (jetKernelTreeInputFamily_sum_normAt_le s l K κ ρ ε hs hε hnu hv hq).trans
    exact (add_le_add le_rfl hK).trans_eq
      (ENNReal.ofReal_add (by positivity) hi).symm
  have hKIf := hKI.trans_lt ENNReal.ofReal_lt_top
  have hKIsum : JetKernel.tsum KI = V := jetKernelTreeInputFamily_tsum s l K hKcoeff
  have hV : V.normAt κ ρ s ≤ ENNReal.ofReal x := by
    rw [← hKIsum]
    exact (JetKernel.tsum_normAt_le KI κ ρ s).trans hKI
  have hIK : IK.IsIrrelevant := JetKernel.IsIrrelevant.tsum hI
  have hIKnorm : IK.normAt κ ρ s ≤ ENNReal.ofReal i :=
    (JetKernel.tsum_normAt_le K κ ρ s).trans hK
  have hcarry := (jetKernelTree_carry_sum K hI ζ (hζ.trans hεsmall) κ ρ s
    hκ.le hρ.le hs).trans (mul_le_mul_right hK _)
  have hcarryf : (∑' t, ((K t).normalize ζ).normAt κ ρ (s / 2)) < ⊤ :=
    hcarry.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hIf : (IK.normalize ζ).FiniteAt κ ρ (s / 2) := by
    change ((JetKernel.tsum K).normalize ζ).normAt κ ρ (s / 2) < ⊤
    rw [JetKernel.normalize_tsum]
    exact (JetKernel.tsum_normAt_le (fun t => (K t).normalize ζ) κ ρ (s / 2)).trans_lt hcarryf
  have hselfbound : (∑' zi, (Self zi).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) *
        ENNReal.ofReal i := by
    rw [ENNReal.tsum_prod']
    exact (jetKernelTree_self_sum_of_oneStepNormEstimate κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant ε ζ (G.branchingDatum h) (G.selfDatum h)
      (G.branching h) (G.self h) hA hζ hreserve K).trans (mul_le_mul_right hK _)
  have hselfpre := hselfbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hbranchpre : (∑' t, (Branch t).pretrimNorm κ ρ s) < ⊤ :=
    (jetKernelTreeBranchingTerm_sum_pretrimNorm_le G h κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant ε ζ hA hζ hreserve KI x hx hKI hlam hsmall).trans_lt
        ENNReal.ofReal_lt_top
  have hselfhalf := jetKernelTree_sum_normAt_half_lt_top_of_pretrim Self κ ρ s hκ.le hs.le hselfpre
  have hbranchhalf := jetKernelTree_sum_normAt_half_lt_top_of_pretrim Branch κ ρ s hκ.le hs.le hbranchpre
  have hselfcoeff := jetKernelTree_coefficient_summable_all Self κ ρ (s / 2) hρ
    (by positivity) hselfhalf
  have hbranchcoeff := jetKernelTree_coefficient_summable_all Branch κ ρ (s / 2) hρ
    (by positivity) hbranchhalf
  have hselfsum := jetKernelTree_selfPart_tsum_of_joint_summable g h κ ρ s c₁ cΓ S hρ K ζ hKf hselfcoeff
  have hbranchsum := jetKernelTree_branchingPart_tsum_of_joint_summable g h κ ρ s c₁ cΓ S hρ KI ζ hKIf hbranchcoeff
  have hselftrim := JetKernel.trim_tsum_of_sum_normAt_lt_top Self κ ρ (s / 2)
    hκ hρ (by positivity) hselfhalf D (h + 1) hd
  have hbranchtrim := JetKernel.trim_tsum_of_sum_normAt_lt_top Branch κ ρ (s / 2)
    hκ hρ (by positivity) hbranchhalf D (h + 1) hd
  have hSf : ((G.selfPart h V).normalize ζ).FiniteAt κ ρ (s / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
      (((G.selfPart_pretrimNorm_le_of_oneStepNormEstimate h κ ρ s c₁ cΓ
        jetKernelOneStepSelfConstant ε ζ hA hζ hreserve V).trans (mul_le_mul_right hV _)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))
  have hBf : ((G.branchingPart h V).normalize ζ).FiniteAt κ ρ (s / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le hs.le
      ((G.branchingPart_quadratic_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ
        jetKernelOneStepSelfConstant ε ζ hA hζ hreserve V x hx hV hlam hsmall).trans_lt
          ENNReal.ofReal_lt_top)
  have hstepf : (∑' t, (Step t).normAt κ ρ (s / 2)) < ⊤ :=
    (jetKernelTreeSampledPositiveStepTerm_sum_normAt_le_of_trimBound G D h κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant ε cR i l ζ hκ.le hρ.le hs hε hεsmall hcR hCs
      hA hζ hreserve htrim K hI hi hK hnu hv hq hlam hsmall).trans_lt ENNReal.ofReal_lt_top
  have hstepcoeff := jetKernelTree_coefficient_summable_all Step κ ρ (s / 2) hρ (by positivity) hstepf
  have hselfout n a x := (hstepcoeff n a x).comp_injective
    (Sum.inr_injective.comp Sum.inl_injective)
  have hbranchout n a x := (hstepcoeff n a x).comp_injective
    (Sum.inr_injective.comp Sum.inr_injective)
  have hright n a x := (hstepcoeff n a x).comp_injective Sum.inr_injective
  have hleft n a x := (hstepcoeff n a x).comp_injective Sum.inl_injective
  change JetKernel.tsum (Sum.elim (fun t => (K t).normalize ζ)
    (Sum.elim (fun zi => (Self zi).trim D (h + 1))
      (fun t => (Branch t).trim D (h + 1)))) = _
  rw [jetKernelTree_tsum_sum (fun t => (K t).normalize ζ)
      (Sum.elim (fun zi => (Self zi).trim D (h + 1))
        (fun t => (Branch t).trim D (h + 1))) hleft hright,
    jetKernelTree_tsum_sum (fun zi => (Self zi).trim D (h + 1))
      (fun t => (Branch t).trim D (h + 1)) hselfout hbranchout,
    ← JetKernel.normalize_tsum K ζ, ← hselftrim, ← hbranchtrim, hselfsum, hbranchsum, hKIsum]
  have hassoc : (IK.normalize ζ).add
      ((((G.selfPart h IK).normalize ζ).trim D (h + 1)).add
        (((G.branchingPart h V).normalize ζ).trim D (h + 1))) =
      ((IK.normalize ζ).add (((G.selfPart h IK).normalize ζ).trim D (h + 1))).add
        (((G.branchingPart h V).normalize ζ).trim D (h + 1)) := by
    apply JetKernel.ext_value
    funext n a x
    exact (add_assoc _ _ _).symm
  rw [hassoc]
  exact (jetKernelTree_sampled_trimmed_integration_split_of_finiteAt g D h s l IK ζ κ ρ hIK hκ hρ hs hd hIf hSf hBf).symm

end TiltedIsing.Impl.RG
