-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedRootMass
public import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedCanonical
import TiltedIsing.Impl.Reference.W1MarkedSums
import Mathlib.Tactic

/-! # Canonical untrimmed receiving coefficients from selected masses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference.Packet7R1

private theorem markedUnitReserve_eq :
    (2 * ‖(1 : ℂ)‖) ^ (-(1/2 : ℝ)) = Real.sqrt (1/2 : ℝ) := by
  rw [norm_one, mul_one, Real.sqrt_eq_rpow, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
    one_div, Real.inv_rpow (by norm_num : 0 ≤ (2 : ℝ))]

private theorem routeB_canonicalMarked_summable_of_finite
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (j : ℕ) {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (g j) κ s c₁ cΓ)
    (hρ : 0 < ρ) (hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V J : JetKernel p) (hV : V.FiniteAt κ ρ s) (hJ : J.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1/2)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    Summable fun r : MarkIx (jetKernelCanonicalIntegration g) j =>
      (markedTerm (jetKernelCanonicalIntegration g) j V J r).value n α x := by
  let A := jetKernelCanonicalIntegration g
  have hA : A.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    G.oneStepEstimate ρ 0 1 hρ (by norm_num)
  refine markedTerm_coefficient_summable_of_oneStepNormEstimate A j κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant 0 hA le_rfl (by rwa [markedUnitReserve_eq])
    G.kappa_nonneg hρ G.scale_pos V J (V.normAt κ ρ s).toReal (J.normAt κ ρ s).toReal
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    jetKernelOneStepSelfConstant_nonneg ?_ ?_ (div_nonneg G.line_pos.le G.gram_pos.le)
    (hSmall.trans (by norm_num)) n α x
  · rw [tsum_fintype, Fintype.sum_unique, ENNReal.ofReal_toReal hV.ne]
  · rw [tsum_fintype, Fintype.sum_unique, ENNReal.ofReal_toReal hJ.ne]

/-- The actual normalized untrimmed marginal and the canonical carry
plus marked step have identical pinned positive even coefficients. -/
theorem Item5PrimitivePrefix.zeroTransfer_untrimmed_value_eq_canonical_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ)
    (hκ : 0 < κ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (J V K : JetKernel D.p) (hJfin : J.FiniteAt κ ρ s)
    (hOrd : X.sourcePrepared j [] = V.value) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1/2)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j))
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖)
    (hPair : ∀ l m, (X.paired j).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (hPrep : ∀ w n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → X.sourcePrepared j w n a x = 0)
    (k : ℕ) (α : Fin (2*k+2) → JetLeg) (x : Fin (2*k+2) → Pt) (pin : Fin (2*k+2))
    (hPin : x pin = 0)
    (hJ : ∀ n a x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)]
      n a x) (J.value n a x)) :
    let ζ := 1 + (X.history (j+1)).2
    let A := jetKernelCanonicalIntegration X.paired
    HasSum (fun t : Pt => sourceRGRawNormalize ζ
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)])
      (2*k+2) α x) (K.value (2*k+2) α x) →
    K.value (2*k+2) α x = ((J.add (JetKernel.tsum (markedTerm A j V J))).normalize ζ).value
      (2*k+2) α x := by
  intro ζ A hK
  exact X.zeroTransfer_untrimmed_value_eq_canonical_of_rootMass j e G hs hρ J V K hCov
    hOrd hV hDisc hJ (2*k+2) α x pin hPin
    (X.untrimmedRoots_summable_of_discMass j e G hκ hρ hReserve V hV hSmall hOrd
      hDisc hPair hPrep hCov k α x)
    (routeB_canonicalMarked_summable_of_finite X.paired j G hρ hReserve V J hV hJfin hSmall
      (2*k+2) α x) hK

/-- At each retained positive even degree the untrimmed zero-transfer
symbol is the canonical marked step with its outgoing divisor. -/
theorem Item5PrimitivePrefix.zeroTransfer_untrimmed_symbol_eq_canonical_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ)
    (hκ : 0 < κ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1/2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (J V K : JetKernel D.p) (hJfin : J.FiniteAt κ ρ s)
    (hOrd : X.sourcePrepared j [] = V.value) (hV : V.FiniteAt κ ρ s)
    (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1/2)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j))
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖)
    (hPair : ∀ l m, (X.paired j).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (hPrep : ∀ w n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → X.sourcePrepared j w n a x = 0)
    (hJ : ∀ n a x, HasSum (fun t : Pt => X.sourcePrepared j [(selectedPatchFourierCoord t,e)]
      n a x) (J.value n a x))
    (hK : ∀ n a x, HasSum (fun t : Pt => sourceRGRawNormalize (1 + (X.history (j+1)).2)
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
      (K.value n a x))
    (k : ℕ) (α : Fin (2*k+2) → Fin 4) (q : Fin (2*k+2) → ℝ × ℝ) :
    let ζ := 1 + (X.history (j+1)).2
    let A := jetKernelCanonicalIntegration X.paired
    K.symbol (2*k+1) α q =
      ζ⁻¹ ^ (k+1) * (J.add (JetKernel.tsum (markedTerm A j V J))).symbol (2*k+1) α q := by
  intro ζ A
  let L := J.add (JetKernel.tsum (markedTerm A j V J))
  change K.symbol (2*k+1) α q = ζ⁻¹ ^ (k+1) * L.symbol (2*k+1) α q
  have hn : (2*k+1+1)/2 = k+1 := by omega
  rw [← hn, ← JetKernel.symbol_normalize]
  unfold JetKernel.symbol
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply tsum_congr
  intro x
  exact congrArg (fun a : ℂ => a * _)
    (X.zeroTransfer_untrimmed_value_eq_canonical_of_discMass j e G hκ hs hρ hReserve
      J V K hJfin hOrd hV hSmall hCov hDisc hPair hPrep k (fun l => (α l,m l))
      x.val 0 x.property hJ (hK (2*k+2) (fun l => (α l,m l)) x.val))

end TiltedIsing.Impl.RG.Packet3
