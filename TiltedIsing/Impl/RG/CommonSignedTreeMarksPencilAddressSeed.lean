-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilAddressStep
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSeedNorm
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.Tactic

/-! # Affine paths for the actual shell-zero root split -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem embed_affine (D : KernelChart) (j : ℕ)
    (u v : JetFlowLocalVector) (z : ℂ) :
    D.embed j (jetFlowLocalDecode (u + z • v)) =
      (D.embed j (jetFlowLocalDecode u)).add ((D.embed j (jetFlowLocalDecode v)).smul z) := by
  apply JetKernel.ext_value
  funext n a x
  cases ht : D.loc <;>
    simp only [KernelChart.embed, ht, jetFlowLocalDecode, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      JetKernel.localize, JetKernel.add, JetKernel.finSum, JetKernel.smul,
      jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, mul_zero, zero_mul,
      mul_add, add_mul, ite_mul, mul_ite, Finset.sum_add_distrib,
      Finset.mul_sum]
  all_goals
    split_ifs <;> (try omega) <;> ring_nf <;>
      simp only [Finset.sum_add_distrib, Finset.sum_const_zero, mul_assoc, mul_left_comm, mul_comm,
        zero_mul, zero_add, add_zero] <;> abel

/-- The local embedding preserves affine combinations, on either chart. -/
theorem KernelChart.embed_affine (D : KernelChart) (j : ℕ)
    (u v : JetFlowLocalVector) (z : ℂ) :
    D.embed j (jetFlowLocalDecode (u + z • v)) =
      (D.embed j (jetFlowLocalDecode u)).add ((D.embed j (jetFlowLocalDecode v)).smul z) :=
  TiltedIsing.Impl.RG.Packet3.embed_affine D j u v z

/-- The endpoint and its actual local subtraction form two affine
address paths in the incoming chart. There is no cutoff on the endpoint
degrees or on its coefficients. -/
theorem KernelChart.initialRoots_hasDifferentiablePaths_of_finiteAt
    (D : KernelChart) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (hscale : Q.s = infraredScale D.shell 0)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (θ : E → ℂ) (hθ : Differentiable ℂ θ) (V K : JetKernel D.p)
    (hV : V.FiniteAt Q.κ Q.ρ Q.s) (hK : K.FiniteAt Q.κ Q.ρ Q.s) :
    KernelRoots.HasDifferentiablePaths (F := JetKernelFiniteInputSpace D.p Q)
      (fun x => D.initialRoots (V.add (K.smul (θ x)))) Subtype.val := by
  let κ := Q.κ
  let b := Q.ρ
  let s := infraredScale D.shell 0
  have hs : 0 < s := by simpa only [hscale] using Q.scale_pos
  have hv : V.FiniteAt κ b s := by simpa only [hscale] using hV
  have hk : K.FiniteAt κ b s := by simpa only [hscale] using hK
  have hfin (c : JetLocalCoefficients) : (D.embed 0 c).FiniteAt κ b s := by
    cases hD : D.loc with
    | taylor =>
      exact (by simpa only [KernelChart.embed, hD, JetKernel.FiniteAt] using
        (JetKernel.localize_normAt_le D.p κ b s hs c).trans_lt ENNReal.ofReal_lt_top)
    | sine =>
      obtain ⟨C, _, hC⟩ := D.sineEmbed_normAt_le_at_scale hD 0 κ b
      exact (hC c).trans_lt ENNReal.ofReal_lt_top
  have hfinite (U : JetKernel D.p) (hU : U.FiniteAt κ b s) (i : Bool) :
      ((D.initialRoots U).term i).FiniteAt κ b s := by
    cases i
    · exact hfin _
    · exact hU.add ((hfin (U.localReadout s) : (D.embed 0 (U.localReadout s)).FiniteAt κ b s).smul (-1)) hs.le
  let A (i : Bool) : JetKernelFiniteInputSpace D.p Q := ⟨_, by
    change ((D.initialRoots V).term i).FiniteAt Q.κ Q.ρ Q.s
    simpa only [hscale] using hfinite V hv i⟩
  let B (i : Bool) : JetKernelFiniteInputSpace D.p Q := ⟨_, by
    change ((D.initialRoots K).term i).FiniteAt Q.κ Q.ρ Q.s
    simpa only [hscale] using hfinite K hk i⟩
  refine ⟨Bool, id, fun i x => A i + θ x • B i, fun i =>
    (differentiable_const _).add (hθ.smul_const _), ?_⟩
  intro x
  have hread :
      jetFlowLocalEncode ((V.add (K.smul (θ x))).localReadout s) =
        jetFlowLocalEncode (V.localReadout s) + θ x • jetFlowLocalEncode (K.localReadout s) := by
    rw [jetPropagatorMark_readout_add _ _ κ b s s hκ Q.rho_pos hs hv (hk.smul _),
      jetPropagatorMark_readout_smul _ _ κ b s s hκ Q.rho_pos hs hk]
  have hL :
      D.embed 0 ((V.add (K.smul (θ x))).localReadout s) =
        (D.embed 0 (V.localReadout s)).add ((D.embed 0 (K.localReadout s)).smul (θ x)) := by
    have he := congrArg (fun c => D.embed 0 (jetFlowLocalDecode c)) hread
    rw [D.embed_affine] at he
    exact he
  change KernelRoots.mk Bool (fun i => if i then
    (V.add (K.smul (θ x))).add ((D.embed 0 ((V.add (K.smul (θ x))).localReadout s)).smul (-1))
    else D.embed 0 ((V.add (K.smul (θ x))).localReadout s)) id = _
  congr 1
  funext i
  rw [hL]
  cases i
  · rfl
  · apply JetKernel.ext_value
    funext n a y
    change _ = (((D.initialRoots V).term true).add
      (((D.initialRoots K).term true).smul (θ x))).value n a y
    simp only [if_true, KernelChart.initialRoots, JetKernel.add, JetKernel.smul]
    ring

end TiltedIsing.Impl.RG.Packet3
