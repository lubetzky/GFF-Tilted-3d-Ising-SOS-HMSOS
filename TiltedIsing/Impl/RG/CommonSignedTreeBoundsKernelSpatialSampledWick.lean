-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkJoin
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickMass
import Mathlib.Tactic

/-! # The sampled branch on each actual Wick occurrence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- The connected-cover cost of the full occurrence positions. Each
child has its own cost and each selected line is paid once. -/
@[expose] noncomputable def joinedWickSpatialCost {r q n l : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ContractionHistory q l) (x : Fin (q + q + n) → Pt) (s : ℝ) : ℝ := by
  classical
  exact (∑ i, wickSpatialLength (wickSpatialSites s (fun j => x ((d.words i).get j)))) +
    ∑ k, conditionalRGScaledEdgeLength s (wickLineSites h x k).1 (wickLineSites h x k).2

/-- On a unary self-contraction the joined cost consists of the child
cost alone. The history still includes its full residual determinant. -/
theorem joinedWickSpatialCost_unary {q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (x : Fin (q + q + n) → Pt) (s : ℝ) :
    joinedWickSpatialCost d h.2.val x s =
      wickSpatialLength (wickSpatialSites s (fun j => x ((d.words 0).get j))) := by
  have hlen : h.1.val.toList.length = 0 :=
    (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  haveI emptyLines : IsEmpty (Fin h.1.val.toList.length) := by
    rw [hlen]
    infer_instance
  simp [joinedWickSpatialCost]

/-- Bound the actual Taylor term at a fixed Wick occurrence before any
contraction positions are summed. The case `r = 0` uses only the
child and the sampler. Positive-order output jets are included in the
factor `(t/s)^m.order`, while existing jets retain their own scale factors. -/
theorem wickSpatialHistory_sampleRow_le [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ (κ : ℝ), 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k →
        ∀ (s : ℝ), 0 < s → infraredScale D k ≤ s / 2 →
        ∀ {p : Fin 2 → ℝ × ℝ} {r q n outputDegree : ℕ}, n + 1 ≤ 4 →
        ∀ (hdegree : n + 1 = outputDegree)
        (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + outputDegree))
        (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
        (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
        (K : Fin (r + 1) → JetKernel p) (g : JetKernelOneStepPairingData p)
        (z : Fin (q + q + outputDegree) → JetLeg × Pt)
        (hz : (z (Fin.natAdd (q + q) ((0 : Fin (n + 1)).cast hdegree))).2 = 0)
        (j : Fin (n + 1)) (m : JetMultiIndex),
          let t := infraredScale D k
          let x : RGAnchoredPositionTuple n :=
            ⟨fun i => (z (Fin.natAdd (q + q) (i.cast hdegree))).2, hz⟩
          let F := jetKernelOneStepInputProduct d (jetKernelOneStepMaskedInput d mask
            (fun i => (K i).rescaleJets s)) z *
            renormalizedVertexBBFChannel d
              (jetKernelOneStepCovariance (jetKernelOneStepJetPairing s g.value)
                (fun i => z (Fin.castAdd outputDegree i))) h.1.val h.2.val
          (∑' y : Pt, ENNReal.ofReal (t ^ m.order * Real.exp (κ *
            wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
            ‖F * (jetTaylorMonomial (x.val j) m * (m.order.factorial : ℂ) *
              jetTaylorSampling D k m.order (x.val j) y)‖ₑ) ≤
            ENNReal.ofReal (C * (t / s) ^ m.order *
              Real.exp (κ * joinedWickSpatialCost d h.2.val (fun i => (z i).2) s)) * ‖F‖ₑ := by
  classical
  obtain ⟨c, hc, h⟩ := wickSpatialSample_mass_le
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, hrow⟩ := h κ hκ hκc
  refine ⟨C, hC, ?_⟩
  intro D k hd s hs hts p r q n outputDegree hn hdegree
  subst outputDegree
  intro d hW mask K g z hz j m t x F
  have hL : wickSpatialLength (wickSpatialSites s x.val) ≤
      joinedWickSpatialCost d hW.2.val (fun i => (z i).2) s :=
    wickSpatialLength_external_le_of_history d hW s hs.le (fun i => (z i).2)
  have hb := hrow D k hd s hs hts n hn x j m
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  calc
    _ = (∑' y : Pt, ENNReal.ofReal (t ^ m.order * Real.exp (κ *
          wickSpatialLength (wickSpatialSites t (jetTaylorOutput x j y)))) *
          ‖jetTaylorMonomial (x.val j) m * (m.order.factorial : ℂ) *
            jetTaylorSampling D k m.order (x.val j) y‖ₑ) * ‖F‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro y
      rw [enorm_mul F]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_left
      refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL hκ.le)) (by positivity)

end TiltedIsing.Impl.RG.Packet3
