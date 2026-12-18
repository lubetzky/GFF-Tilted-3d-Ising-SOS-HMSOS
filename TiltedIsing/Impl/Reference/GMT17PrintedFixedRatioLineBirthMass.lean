-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioLineDisc
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainPairingPretrim
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksControl
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksKernelPolynomial
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksNodes
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import Mathlib.Tactic

/-! # Signed line births on complete fast addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private noncomputable def shellControlReduceWeight {p} {g : JetKernelOneStepPairingData p}
    {κ κ' s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ' s c₁ cΓ)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ κ') : JetKernelTreeShellControl g κ s c₁ cΓ := by
  have H (a b : JetLeg) (x : Position) :
      ‖g.value (a, x) (b, 0)‖ * jetKernelOneStepLineWeight κ s x ≤
        ‖g.value (a, x) (b, 0)‖ * jetKernelOneStepLineWeight κ' s x := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ' (Real.sqrt_nonneg _))
  have hSum (a b : JetLeg) := (S.line_summable a b).of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (H a b)
  exact { S with
    kappa_nonneg := hκ
    line_summable := hSum
    line_bound := fun a b => ((hSum a b).tsum_le_tsum (H a b) (S.line_summable a b)).trans
      (S.line_bound a b) }

private theorem normalizedLine_differentiable {p} {g dg : JetKernelOneStepPairingData p}
    {κ b s c₁ cΓ d : ℝ}
    (G : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (H : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (d * c₁) (d * cΓ))
    (hκ : 0 ≤ κ) (hb : 0 < b) (hd : 0 < d) {r : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1)) (K : Fin (r + 1) → JetKernel p)
    (hK : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤) (c ζ : ℂ)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Position) :
    Differentiable ℂ (fun θ =>
      (((JetKernel.oneStepColorContraction (g.perturb dg θ) (r + 1) a K).smul c).normalize ζ).value n α x) := by
  have hκ' : κ ≤ κ * Real.sqrt (Real.sqrt 2) :=
    le_mul_of_one_le_right hκ (by norm_num)
  have hFinite i : (K i).FiniteAt κ b s :=
    (wickNormAt_le_joinedNormAt (K i) κ b s hκ G.scale_pos.le).trans_lt (hK i)
  obtain ⟨P, _, he⟩ := jetPropagatorMark_colorContraction_polynomial a g dg κ b s c₁ cΓ d
    (shellControlReduceWeight G hκ hκ') (shellControlReduceWeight H hκ hκ') hd hb K hFinite
    (jetPropagatorMarkNodes d a.pairs) (jetPropagatorMarkNodes_injective d a.pairs hd)
    (jetPropagatorMarkNodes_norm_le d a.pairs hd) n α x
  simp only [JetKernel.normalize, JetKernel.smul, ← he]
  exact (P.differentiable.const_mul c).const_mul _

/-- The normalized fast output at each of the original unary and branching
addresses. The family is evaluated with one common input and covariance. -/
@[expose] noncomputable def printedFixedRatioLineRaw {p} (U : KernelRoots p)
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (i : PrintedFastIx U.Ix) : JetKernel p :=
  ((U.contract g).term (.inr i)).normalize ζ

/-- The signed fast line replacement has an absolute joined pretrim bound.
The unary part uses its linear input mass and the branching part uses the
product of ordinary input masses on the very same ordered addresses. -/
theorem printedFixedRatioLineRaw_sub_pretrim (U : KernelRoots chartCellFermi)
    {g dg : JetKernelOneStepPairingData chartCellFermi} {κ b s c₁ cΓ d x : ℝ}
    (G : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (H : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (d * c₁) (d * cΓ))
    (hκ : 0 ≤ κ) (hb : 0 < b) (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hres : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1)
    (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hU : (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x) :
    let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * cΓ) / b) ^ 2
    let N (i : PrintedFastIx U.Ix) := (wickJoinedReweight
      (printedFixedRatioLineRaw U (g.perturb dg 1) ζ i - printedFixedRatioLineRaw U g ζ i)
      κ s).pretrimNorm κ b s
    (∑' i, N (.inl i)) ≤ ENNReal.ofReal (2 * d * (L * x)) ∧
      (∑' i, N (.inr i)) ≤ ENNReal.ofReal (2 * d * (2 * (c₁ / cΓ) * x ^ 2)) := by
  intro L N
  have hz : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have hK (i : U.Ix) := (ENNReal.le_tsum i).trans_lt (hU.trans_lt ENNReal.ofReal_lt_top)
  let F (i : PrintedFastIx U.Ix) (θ : ℂ) := printedFixedRatioLineRaw U (g.perturb dg θ) ζ i
  have hθ0 : g.perturb dg 0 = g := by
    apply pairing_ext
    funext a b
    simp only [JetKernelOneStepPairingData.perturb, zero_mul, add_zero]
  have hR : 2 ≤ d⁻¹ := (le_inv_comm₀ (by norm_num) hd).mpr (by simpa using hd')
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [L]
    positivity
  have hlam : (2 * c₁) / (2 * cΓ) = c₁ / cΓ := by ring
  have hD (i : PrintedFastIx U.Ix) (n : ℕ) (α : Fin (n + 2) → JetLeg) (v : Fin (n + 2) → Position) :
      Differentiable ℂ (fun θ => (F i θ).value (n + 2) α v) := by
    rcases i with i | i
    · have h := normalizedLine_differentiable G H hκ hb hd i.1.datum (fun _ => U.term i.2)
        (fun _ => hK i.2) 1 ζ (n + 2) α v
      simpa only [F, printedFixedRatioLineRaw, KernelRoots.contract, Sum.elim_inl, Sum.elim_inr,
        JetKernel.smul, one_mul, JetKernel.normalize] using h
    · exact normalizedLine_differentiable G H hκ hb hd i.2.1 (U.term ∘ i.2.2)
        (fun j => hK (i.2.2 j)) _ ζ (n + 2) α v
  have applyDisc {J : Type} (f : J → PrintedFastIx U.Ix) (m : ℝ)
      (hm : ∀ θ, ‖θ‖ ≤ d⁻¹ →
        (∑' i, (wickJoinedReweight (F (f i) θ) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal m) :
      (∑' i, N (f i)) ≤ ENNReal.ofReal (2 * d * m) := by
    simpa only [F, N, hθ0, div_inv_eq_mul] using
      joinedPretrim_sub_le_of_disc (fun i θ => F (f i) θ) hb.le G.scale_pos.le hR
        (fun i => hD (f i)) hm
  refine ⟨applyDisc Sum.inl (L * x) ?_, applyDisc Sum.inr (2 * (c₁ / cΓ) * x ^ 2) ?_⟩
  · intro θ hθ
    let S := G.perturb H hd θ hθ
    have hself := U.self_joinedPretrimMass_of_joined S hκ hb ζ hζ hres hK
    exact (hself.trans (mul_le_mul_right hU (ENNReal.ofReal L))).trans_eq
      (ENNReal.ofReal_mul hL).symm
  · intro θ hθ
    let S := G.perturb H hd θ hθ
    have hbranch := U.branch_joinedPretrimMass_of_joined S hκ hb ζ hz hres x hx
      (hlam.symm ▸ hsmall) hU
    rw [hlam] at hbranch
    exact hbranch

end TiltedIsing.Impl.Reference.GMT17Printed
