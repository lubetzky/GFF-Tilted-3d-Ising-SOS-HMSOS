-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalOrder

/-! # Canonical reference readouts by total coupling order

The actual unrescaled readout is grouped by the number of local
leaves. The fixed ratio history is preserved in the coefficients.
The order grouping uses the normal kernel series, so the signed
regrouping is valid for the quadratic and quartic readouts together.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Regroup the actual canonical local readouts by coupling order. The
unit-coupling terms are evaluated separately at each order, with the
same absorbed shell ratios as the unrescaled output. -/
theorem criticalCanonicalReferenceUnrescaled_readout_eq_orderSeries_of_childMass
    (D : AdaptedInfraredCutoffData) (t : ℝ) (z : ℕ → ℝ) (j : ℕ)
    {κ ρ c₁ cΓ ε y : ℝ} (hκ : 0 < κ) (hρ : 1 ≤ ρ)
    (ht : |t| ≤ ε) (hε : ε ≤ 1/96) (hy : 0 ≤ y) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H u := criticalCanonicalReadoutHistory (fun _ => u) z j
    let s := infraredScale D.shell j
    let K u := canonicalReferenceIrrelevantFamily g D.shell (H u) (JetKernel.zero D.shell.p) j
    let V u := jetKernelTreeInputFamily s ((H u).localCoefficients j) (K u)
    let T u := Sum.elim (V u) (jetKernelTreeContractedRootTerm G j (V u) 1)
    let x := (6*ρ^2+ρ^4)*ε + y
    JetKernelTreeShellControl (g j) κ s c₁ cΓ →
    (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    JetKernel.tsum (K t) = G.irrelevantFlow D.shell (H t) (JetKernel.zero D.shell.p) j →
    (∑' i, (K t i).normAt κ ρ s) ≤ ENNReal.ofReal y →
    (c₁ / cΓ) * x ≤ 1 →
    HasSum (fun n : ℕ => (t : ℂ)^n •
      ∑' i : {i // canonicalReferenceRootOrder G j i = n},
        jetFlowLocalEncode ((T 1 i.val).localReadout (s/2)))
      (jetFlowLocalEncode
        ((criticalCanonicalReferenceUnrescaled D (fun _ => t) z j).localReadout (s/2))) := by
  intro g G H s K V T x S hreserve htree hK hsmall
  let I := JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j
  let J := I ⊕ JetKernelTreeContractedRootIndex G j I
  let order := canonicalReferenceRootOrder G j
  let f (i : J) := jetFlowLocalEncode ((T t i).localReadout (s/2))
  let e := Equiv.sigmaFiberEquiv order
  have h := criticalCanonicalReferenceUnrescaled_eq_rootSeries_of_childMass D t z j
    hκ.le (zero_lt_one.trans_le hρ) ht hε hy S hreserve htree hK hsmall
  have hsum : HasSum f _ := h.2.2.2 hκ hρ
  have hf n (i : {i : J // order i = n}) :
      f i.val = (t : ℂ)^n • jetFlowLocalEncode ((T 1 i.val).localReadout (s/2)) := by
    change jetFlowLocalEncode ((T t i.val).localReadout (s/2)) = _
    have hh : T t i.val = (T 1 i.val).smul ((t : ℂ)^order i.val) :=
      canonicalReferenceRootTerm_eq_pow_smul D z t j i.val
    rw [hh, JetKernel.localReadout_smul, i.property]
  have hσ := e.hasSum_iff.mpr hsum
  have hσ' := hσ.sigma (fun n => (hσ.summable.sigma_factor n).hasSum)
  refine hσ'.congr_fun fun n => ?_
  symm
  change (∑' i : {i : J // order i = n}, f i.val) = _
  simp only [hf, tsum_const_smul'', order]
  rfl

end TiltedIsing.Impl.Reference
