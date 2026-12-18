-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Centre

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim

/-! # The bounded endpoint input on the full Item 4 domain -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Undo the joined spatial reweighting by a bounded linear map into the
ordinary finite-norm endpoint chart, with operator norm at most one.
The domain includes all endpoint directions at once. -/
@[expose] noncomputable def Item4EndpointCoordinates.endpointCLM {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) (J : ℕ) (hκ : 0 ≤ Q.κ) :
    Item4EndpointCoordinates p Q J →L[ℂ] JetKernelFiniteInputSpace p Q := by
  let E := Item4EndpointCoordinates p Q J
  have hbound (x : E) :
      x.endpoint.normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal ‖x.1‖ :=
    (wickNormAt_le_joinedNormAt _ _ _ _ hκ Q.scale_pos.le).trans_eq x.endpoint_joinedNorm
  let L : E →ₗ[ℂ] JetKernelFiniteInputSpace p Q :=
    { toFun := fun x => ⟨x.endpoint, (hbound x).trans_lt ENNReal.ofReal_lt_top⟩
      map_add' x y := by
        apply Subtype.ext
        apply JetKernel.ext_value
        funext n a z
        let w : ℂ := ↑(Real.exp (-Q.κ * wickSpatialLength (wickSpatialSites Q.s z)) /
          jetPositionWeight (-Q.κ) Q.s z)
        change w * (x.1.val.value n a z + y.1.val.value n a z) =
          w * x.1.val.value n a z + w * y.1.val.value n a z
        exact mul_add _ _ _
      map_smul' c x := by
        apply Subtype.ext
        apply JetKernel.ext_value
        funext n a z
        simp only [Item4EndpointCoordinates.endpoint, wickJoinedReweight,
          Submodule.coe_smul, RingHom.id_apply]
        change _ * (c * x.1.val.value n a z) = c * (_ * x.1.val.value n a z)
        rw [mul_left_comm] }
  refine L.mkContinuous 1 (fun x => ?_)
  rw [one_mul]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound x)).trans
    ((ENNReal.toReal_ofReal (norm_nonneg x.1)).le.trans (norm_fst_le x))

/-- The bounded map evaluates to the endpoint used by the canonical roots. -/
theorem Item4EndpointCoordinates.endpointCLM_val {p : Fin 2 → ℝ × ℝ}
    {Q : JetKernelTreeNormParameters} {J : ℕ} (hκ : 0 ≤ Q.κ) (x : Item4EndpointCoordinates p Q J) :
    (endpointCLM Q J hκ x).val = x.endpoint := rfl

/-- The moving physical endpoint is affine in the whole Banach variable.
This gives its Fréchet derivative before localization and contraction. -/
theorem Item4Pencil.endpoint_hasFDerivAt {D : KernelChart} {Q : JetKernelTreeNormParameters}
    {J : ℕ} (P : Item4Pencil D) (hκ : 0 ≤ Q.κ) (hV : P.V.FiniteAt Q.κ Q.ρ Q.s)
    (x : Item4EndpointCoordinates D.p Q J) :
    let V₀ : JetKernelFiniteInputSpace D.p Q := ⟨P.V, hV⟩
    let L := (P.activity : ℂ) • Item4EndpointCoordinates.endpointCLM Q J hκ
    HasFDerivAt (fun y => V₀ + L y) L x ∧
      ∀ y, (V₀ + L y).val = P.V.add (y.endpoint.smul (P.activity : ℂ)) := by
  intro V₀ L
  exact ⟨L.hasFDerivAt.const_add V₀, fun _ => rfl⟩

end TiltedIsing.Impl.RG.Packet3
