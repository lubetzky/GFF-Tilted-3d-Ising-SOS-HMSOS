-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferSuccessor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots

/-! # Summation of the ordered singleton root families at zero transfer -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Joint summability allows the translated source to be summed inside
each signed root. The root series uses the same carry, unary and
branching factors as the actual ordered successor. -/
theorem routeB_orderedField_zeroTransfer_hasSum_of_rootMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (e : Fin 3) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let row (z : Pt × OrderedFieldRoot) :=
      orderedFieldRoot g U [(selectedPatchFourierCoord z.1,e)] z.2 n a x
    Summable (fun z => ‖row z‖) →
    HasSum (fun t : Pt => orderedField g U [(selectedPatchFourierCoord t,e)] n a x)
      (∑' i : OrderedFieldRoot, ∑' t : Pt, row (t,i)) := by
  intro row hMass
  have hRoot (t : Pt) := orderedField_eq_tsum_roots_of_summable g U
    [(selectedPatchFourierCoord t,e)] n a x (hMass.prod_factor t)
  have h := hMass.of_norm.hasSum.prod_fiberwise fun t => (hMass.of_norm.prod_factor t).hasSum
  have hSwap : (∑' z, row z) = ∑' i : OrderedFieldRoot, ∑' t : Pt, row (t,i) :=
    ((Equiv.prodComm OrderedFieldRoot Pt).tsum_eq row).symm.trans hMass.of_norm.prod_symm.tsum_prod
  rw [hSwap] at h
  exact h.congr_fun (fun t => hRoot t)

/-- The nonquadratic receiving coefficients use precisely the sum of
the zero-transfer signed roots, with the outgoing field divisor in
the indicated retained degree. -/
theorem Item5PrimitivePrefix.zeroTransfer_succ_value_eq_rootSum_of_rootMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {n : ℕ} (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (J : JetKernel D.p) :
    let row (z : Pt × OrderedFieldRoot) := orderedFieldRoot (X.paired j) (X.sourcePrepared j)
      [(selectedPatchFourierCoord z.1,e)] z.2 n a x
    Summable (fun z => ‖row z‖) →
    HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)] n a x)
      (J.value n a x) →
    J.value n a x = ((1 + (X.history (j+1)).2)⁻¹) ^ (n/2) *
      ∑' i : OrderedFieldRoot, ∑' t : Pt, row (t,i) := by
  intro row hMass hJ
  have hSum := routeB_orderedField_zeroTransfer_hasSum_of_rootMass
    (X.paired j) (X.sourcePrepared j) e n a x hMass
  exact (X.zeroTransfer_succ_value_of_degree_ne_two j e hn a x J hJ hSum.summable).trans
    (congrArg (fun z : ℂ => _ * z) hSum.tsum_eq)

end TiltedIsing.Impl.RG.Packet3
