-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDiagonalMarginal
public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferBilinear
import TiltedIsing.Impl.RG.JetKernelForm

/-! # Conserving tests of the singleton marginal at the receiving shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- At zero transfer the entire signed source-pinned Fourier sum equals the
first-field-pinned Fourier sum of the translated singleton marginal. -/
theorem routeB_zeroTransferKernel_hasSum_of_sourcePinnedTest
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (J : JetKernel p)
    (e : Fin 3) (n : ℕ) (a : Fin (n+2) → JetLeg)
    (q : Fin (n+2) → ℝ × ℝ)
    (hU : PhysicalT2SourceCovariant p U)
    (hFermi : jetWordMomentum p a = 0)
    (hq : jetQuasiMomentum (Prod.fst ∘ a) q = 0)
    (hMass : Summable fun x : Fin (n+2) → Pt => ‖U [(0,e)] (n+2) a x‖)
    (hJ : ∀ x : RGAnchoredPositionTuple (n+1),
      HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] (n+2) a x.val)
        (J.value (n+2) a x.val)) :
    HasSum (fun x : RGAnchoredPositionTuple (n+1) =>
      J.value (n+2) a x.val * jetSymbolPhase (Prod.fst ∘ a) q x.val)
      (∑' x : Fin (n+2) → Pt, U [(0,e)] (n+2) a x * jetSymbolPhase (Prod.fst ∘ a) q x) := by
  let phase := jetSymbolPhase (Prod.fst ∘ a) q
  let F (x : Fin (n+2) → Pt) := U [(0,e)] (n+2) a x * phase x
  have hF : Summable F := by
    apply Summable.of_norm
    simpa only [F, phase, norm_mul, jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.norm_exp_I_mul_ofReal, mul_one] using hMass
  let E := jetPositionAnchorEquiv (n+1)
  have hRows : HasSum (fun z : Pt × RGAnchoredPositionTuple (n+1) =>
      U [(selectedPatchFourierCoord (-z.1),e)] (n+2) a z.2.val * phase z.2.val)
      (∑' x, F x) := by
    refine (E.symm.hasSum_iff.mpr hF.hasSum).congr_fun fun z => ?_
    have hPos : (fun i => E.symm z i + (-z.1)) = z.2.val := by
      funext i
      change z.2.val i + z.1 + (-z.1) = z.2.val i
      abel
    have hChar (t : Pt) : renormalizedLatticeCharacter 0 t = 1 := by
      simp [renormalizedLatticeCharacter, sourceMomentumDot]
    have hTranslate := hU (-z.1) [(0,e)] (n+2) a (E.symm z)
    simp only [hPos, hFermi, hChar, mul_one, List.map_cons, List.map_nil,
      physicalT2ShiftEdge, zero_add] at hTranslate
    have hPhase := jetSymbolPhase_translate (Prod.fst ∘ a) q (E.symm z) (-z.1)
    rw [hPos, hq, hChar, mul_one] at hPhase
    exact congrArg₂ (· * ·) hTranslate hPhase
  have hSwap := (Equiv.prodComm (RGAnchoredPositionTuple (n+1)) Pt).hasSum_iff.mpr hRows
  refine hSwap.prod_fiberwise fun x => ?_
  let neg : Pt ≃ Pt := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  exact (neg.hasSum_iff.mpr (hJ x)).mul_right (phase x.val)

/-- At higher even degrees the receiving preparation of the marginal
passes the signed contraction through with its prescribed field divisor. -/
theorem Item5PrimitivePrefix.zeroTransfer_succ_value_of_degree_ne_two
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {n : ℕ} (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (J : JetKernel D.p)
    (hJ : HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)] n a x)
      (J.value n a x))
    (hOut : Summable (fun t : Pt =>
      orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)] n a x)) :
    J.value n a x = ((1 + (X.history (j+1)).2)⁻¹) ^ (n/2) *
      ∑' t : Pt, orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)] n a x := by
  refine hJ.unique ((hOut.hasSum.mul_left _).congr_fun fun t => ?_)
  exact X.sourcePrepared_succ_singleton_of_degree_ne_two j _ hn a x

end TiltedIsing.Impl.RG.Packet3
