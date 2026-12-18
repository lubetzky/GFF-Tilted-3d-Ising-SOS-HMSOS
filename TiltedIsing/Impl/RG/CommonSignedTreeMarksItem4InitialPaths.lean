-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointLinear
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressSeed

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm
import TiltedIsing.Impl.RG.JetKernelLocalBound

/-! # Differentiable initial addresses for a full endpoint variable -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_embed_finiteAt (D : KernelChart) (Q : JetKernelTreeNormParameters)
    (j : ℕ) (hs : Q.s = infraredScale D.shell j) (v : JetFlowLocalVector) :
    (D.embed j (jetFlowLocalDecode v)).FiniteAt Q.κ Q.ρ Q.s := by
  cases hD : D.loc with
  | taylor =>
    rw [KernelChart.embed, hD, ← hs]
    exact (JetKernel.localize_normAt_le D.p Q.κ Q.ρ Q.s Q.scale_pos
      (jetFlowLocalDecode v)).trans_lt ENNReal.ofReal_lt_top
  | sine =>
    obtain ⟨C, _, hC⟩ := D.sineEmbed_normAt_le_at_scale hD j Q.κ Q.ρ
    rw [hs]
    exact (hC _).trans_lt ENNReal.ofReal_lt_top

/-- The actual local embedding preserves all local history directions as
a bounded linear operation into the weighted input chart. -/
theorem KernelChart.item4Embed_exists_clm (D : KernelChart) (Q : JetKernelTreeNormParameters)
    (j : ℕ) (hs : Q.s = infraredScale D.shell j) :
    ∃ L : JetFlowLocalVector →L[ℂ] JetKernelFiniteInputSpace D.p Q,
      ∀ v, (L v).val = D.embed j (jetFlowLocalDecode v) := by
  let F (v : JetFlowLocalVector) : JetKernelFiniteInputSpace D.p Q :=
    ⟨D.embed j (jetFlowLocalDecode v), item4_embed_finiteAt D Q j hs v⟩
  have ha (u v : JetFlowLocalVector) : F (u + v) = F u + F v := by
    apply Subtype.ext
    change _ = (D.embed j (jetFlowLocalDecode u)).add (D.embed j (jetFlowLocalDecode v))
    simpa only [one_smul, JetKernel.oneStep_smul_one] using D.embed_affine j u v 1
  have hz : F 0 = 0 := by
    have h := ha 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (F 0)).symm)
  have hm (z : ℂ) (v : JetFlowLocalVector) : F (z • v) = z • F v := by
    have he : F (0 + z • v) = F 0 + z • F v :=
      Subtype.ext (D.embed_affine j 0 v z)
    simpa only [zero_add, hz] using he
  let L : JetFlowLocalVector →ₗ[ℂ] JetKernelFiniteInputSpace D.p Q :=
    { toFun := F, map_add' := ha, map_smul' := hm }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

/-- The initial local and initial remainder addresses are bounded linear
operations on the endpoint space. Each address preserves the actual
local readout convention of its chart. -/
theorem KernelChart.item4InitialRoots_exists_clm (D : KernelChart) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (hρ : 1 ≤ Q.ρ) (hs : Q.s = infraredScale D.shell 0) :
    ∃ L : Bool → JetKernelFiniteInputSpace D.p Q →L[ℂ] JetKernelFiniteInputSpace D.p Q,
      ∀ V i, (L i V).val = (D.initialRoots V.val).term i := by
  let E := JetKernelFiniteInputSpace D.p Q
  let F := JetKernelTreeFullSpace D.p Q
  let I : E →L[ℂ] F :=
    ({ toFun V := ⟨V.val, V.property⟩
       map_add' _ _ := rfl
       map_smul' _ _ := rfl } : E →ₗ[ℂ] F).mkContinuous 1
      (fun _ => (one_mul _).symm.le)
  obtain ⟨_, R, _, hR, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Q hκ hρ
  obtain ⟨G, hG⟩ := D.item4Embed_exists_clm Q 0 hs
  let A := G.comp (R.comp I)
  have hA (V : E) : (A V).val = D.embed 0 (V.val.localReadout (infraredScale D.shell 0)) := by
    change (G (R (I V))).val = _
    rw [hG, hR]
    exact congrArg (fun s => D.embed 0 (V.val.localReadout s)) hs
  let L (i : Bool) : E →L[ℂ] E := if i then ContinuousLinearMap.id ℂ E + (-1 : ℂ) • A else A
  refine ⟨L, fun V i => ?_⟩
  cases i
  · exact hA V
  · change V.val.add ((A V).val.smul (-1)) = _
    rw [hA]
    rfl

/-- Both actual initial addresses have Fréchet-differentiable lifts on
the full Item 4 parameter domain, with the initial-remainder tag intact. -/
theorem Item4Pencil.initialRoots_hasDifferentiablePaths {D : KernelChart}
    (P : Item4Pencil D) (Q : JetKernelTreeNormParameters) (J : ℕ)
    (hκ : 0 < Q.κ) (hρ : 1 ≤ Q.ρ) (hs : Q.s = infraredScale D.shell 0)
    (hV : P.V.FiniteAt Q.κ Q.ρ Q.s) :
    KernelRoots.HasDifferentiablePaths
      (fun x : Item4EndpointCoordinates D.p Q J =>
        D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ))))
      (fun v : JetKernelFiniteInputSpace D.p Q => v.val) := by
  let V₀ : JetKernelFiniteInputSpace D.p Q := ⟨P.V, hV⟩
  let A : Item4EndpointCoordinates D.p Q J →L[ℂ] JetKernelFiniteInputSpace D.p Q :=
    (P.activity : ℂ) • Item4EndpointCoordinates.endpointCLM Q J hκ.le
  obtain ⟨L, hL⟩ := D.item4InitialRoots_exists_clm Q hκ hρ hs
  refine ⟨Bool, id, fun i x => L i (V₀ + A x), ?_, ?_⟩
  · intro i x
    exact ((L i).hasFDerivAt.comp x (P.endpoint_hasFDerivAt hκ.le hV x).1).differentiableAt
  · intro x
    change (D.initialRoots (P.V.add (x.endpoint.smul (P.activity : ℂ)))) =
      ⟨Bool, fun i => (L i (V₀ + A x)).val, id⟩
    simp only [hL]
    rfl

end TiltedIsing.Impl.RG.Packet3
