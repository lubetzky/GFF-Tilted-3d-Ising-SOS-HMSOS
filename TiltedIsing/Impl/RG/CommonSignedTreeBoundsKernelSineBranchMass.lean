-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTags
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim

import Mathlib.Tactic

/-! # Positive branching sums on the recursive sine addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem sineBranch_tsum_le_of_uniformTrim {I : Type} (G W : I → ENNReal)
    (C N : ℝ) (hC : 0 ≤ C) (hpoint : ∀ i, G i ≤ ENNReal.ofReal C * W i)
    (hN : (∑' i, W i) ≤ ENNReal.ofReal N) :
    (∑' i, G i) ≤ ENNReal.ofReal (C * N) := by
  refine (ENNReal.tsum_le_tsum hpoint).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC]
  exact mul_le_mul_right hN _

/-- The positive fixed-sine remainder sums over the actual canonical
branching addresses. Every initial-tagged tuple is charged at one
initial child slot, with the other slots paid by the full split input. -/
theorem KernelChart.sinePreparedBranch_joinedMass_of_splitBudget (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 1 ≤ b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance (D.oldUnitPair H).value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        let ζ := 1 + KernelChart.z H
        ζ ≠ 0 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (D.pair H)
        let B := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → U.Ix)
        let F (a : I) := ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s radius
        ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
          (∑' i, F i) ≤ ENNReal.ofReal x →
          (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤
            ENNReal.ofReal m →
        let G (a : B) := wickJoinedNormAt (D.rem (j + 2) (O.term (.inr (.inr a))))
          κ b (infraredScale D.shell (j + 2))
        let W (a : B) := (wickJoinedReweight (O.term (.inr (.inr a))) κ s).pretrimNorm κ b s
        ((∑' a, G a) ≤ ENNReal.ofReal (C * (c₁ / cΓ) * x ^ 2) ∧
          (∑' a : {a : B // O.initialR (.inr (.inr a)) = true}, G a.val) ≤
            ENNReal.ofReal (C * (c₁ / cΓ) * x * m)) ∧
        (∑' a, W a) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) ∧
          (∑' a : {a : B // O.initialR (.inr (.inr a)) = true}, W a.val) ≤
            ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
  letI sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap₁, hcap₁, htuple⟩ := KernelChart.sinePreparedBranch_tuple_pretrimMass_le_of_joined
  obtain ⟨cap₂, hcap₂, htrim⟩ := D.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt hD
  refine ⟨min cap₁ cap₂, lt_min hcap₁ hcap₂, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ (hκcap.trans (min_le_right _ _))
  refine ⟨C * 2, by positivity, ?_⟩
  intro j H R hvalid s c₁ cΓ radius b S hS hr hs hb hR hline ζ hζ hreserve I U O B F x m hx hm hsmall
    hF hR₀ G W
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let Q := ((R.insert (D.oldLocal H)).insert ((D.kin (j + 1) (KernelChart.z H)).smul (-1))).insert
    ((jetLocalQuartic D.p (H (Fin.last (j + 1))).1.2.2).normalize ζ⁻¹)
  obtain ⟨hQ, htag⟩ := D.sineInputActivity_initial_sum_eq_of_joined H R κ b s radius hb'
    S.scale_pos hR
  have hU : U = Q.map (JetKernel.normalize ζ) :=
    (D.rootInput_eq_oldUnitMap H (R.insert (D.oldLocal H)) hζ).trans
      (congrArg (fun q => q.map (JetKernel.normalize ζ)) hQ)
  have ht : ∀ (r : ℕ) (a : Fin (r + 2) → Q.Ix),
      (∑' d, (wickJoinedReweight
        (((JetKernel.oneStepColorContraction (D.pair H) (r + 2) d
          (fun i => (Q.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹)) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) * ∏ i, F (a i) := by
    intro r a
    have hfin i : F (a i) < ⊤ := (ENNReal.le_tsum (a i)).trans_lt (hF.trans_lt ENNReal.ofReal_lt_top)
    have h := htuple κ hκ (hκcap.trans (min_le_left _ _)) D hD H R hvalid S hS hr hs hb' hR hline
      hζ hreserve a hfin
    change (∑' d, (wickJoinedReweight
        (((JetKernel.oneStepColorContraction (D.pair H) (r + 2) d
          (fun i => (Q.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹)) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, F (a i) at h
    simpa only [one_div, inv_pow] using h
  have hQtag : (∑' i : {i : Q.Ix // Q.initialR i = true}, F i.val) ≤ ENNReal.ofReal m :=
    htag.le.trans hR₀
  have hboth := (Q.map (JetKernel.normalize ζ)).branchSeries_le_of_tuple_mass (D.pair H)
    F (c₁ / cΓ) x m (div_nonneg S.line_pos.le S.gram_pos.le) hx hm hsmall hF hQtag
    (fun z => (wickJoinedReweight
      (((Q.map (JetKernel.normalize ζ)).contract (D.pair H)).term (.inr (.inr z))) κ s).pretrimNorm κ b s)
    ht
  have hW : (∑' a, W a) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) ∧
      (∑' a : {a : B // O.initialR (.inr (.inr a)) = true}, W a.val) ≤
        ENNReal.ofReal (2 * (c₁ / cΓ) * x * m) := by
    dsimp only [W, B, O]
    rw [hU]
    exact hboth
  have hg (a : B) : G a ≤ ENNReal.ofReal C * W a := by
    have hfin : W a < ⊤ := (ENNReal.le_tsum a).trans_lt (hW.1.trans_lt ENNReal.ofReal_lt_top)
    change wickJoinedNormAt (D.rem (j + 2) (O.term (.inr (.inr a)))) κ b
      (infraredScale D.shell (j + 2)) ≤
      ENNReal.ofReal C * (wickJoinedReweight (O.term (.inr (.inr a))) κ s).pretrimNorm κ b s
    rw [hs]
    exact htrim b hb (j + 1) hvalid (O.term (.inr (.inr a)))
      (by simpa only [W, hs] using hfin)
  refine ⟨⟨?_, ?_⟩, hW⟩
  · refine (sineBranch_tsum_le_of_uniformTrim G W C _ hC.le hg hW.1).trans_eq ?_
    congr 1
    ring
  · refine (sineBranch_tsum_le_of_uniformTrim
      (fun a : {a : B // O.initialR (.inr (.inr a)) = true} => G a.val)
      (fun a => W a.val) C _ hC.le (fun a => hg a.val) hW.2).trans_eq ?_
    congr 1
    ring

end TiltedIsing.Impl.RG.Packet3
