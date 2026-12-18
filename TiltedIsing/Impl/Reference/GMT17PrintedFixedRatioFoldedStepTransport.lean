-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedIntegrationTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedOutputReassembly
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedInitialTransport
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSignedSum
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import Mathlib.Tactic

/-! # Transport of the whole and fast outputs on one positive shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- For an actual folded input, normally summing the original addresses
and applying the two contractions gives the same transported raw symbol.
The pairings come from the literal folded Taylor line and the
physical shell on the same prescribed ratios. -/
theorem printedFixedRatioFolded_rawOutput_childTransport_of_masses
    (D : AdaptedInfraredCutoffData) (cutoff : {x : ℝ // 0 < x})
    (hcutoff : cutoff.val ≤ (physicalNativeShellChart D).shell.dStar.val)
    (E : InfraredShellData) (w z : ℕ → ℝ) (hz : z 0 = 0)
    (j line cut : ℕ) (hline : j + 1 < line) (hguard : ∀ k ≤ j + 1, |z k| ≤ 1 / 96)
    {κ b c₁ cΓ x κ' b' c₁' cΓ' x' : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hκ' : 0 < κ') (hb' : 0 < b')
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hreserve' : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ' / b') ≤ 1)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hx' : 0 ≤ x') (hsmall' : c₁' / cΓ' * x' ≤ 1) :
    let D' := criticalResizeCutoff (physicalNativeShellChart D) cutoff hcutoff
    let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 line cut
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    let l := j + 1
    let s := infraredScale E l
    let t := infraredScale E (j + 2)
    let s' := infraredScale D'.shell l
    let V := S.input ζ j
    let O := V.contract (S.pair l)
    let K := JetKernel.tsum V.term
    let g (k : ℕ) := sourceRGShellPairing D' (criticalComplexShells D' (fun k => (z k : ℂ)) true k)
    JetKernelTreeShellControl (S.pair l) κ s c₁ cΓ →
    JetKernelTreeShellControl (g l) κ' s' c₁' cΓ' →
    (∑' i, (V.term i).normAt κ b s) ≤ ENNReal.ofReal x → (∑' i, (O.term i).normAt κ b t) < ⊤ →
    K.ExactMomentumSupport (chartCellSamplingRadius E l) → K.ReferenceFlavorNeutral →
    ∀ U : JetKernel D'.shell.p,
      U.normAt κ' b' s' ≤ ENNReal.ofReal x' →
      U.ExactMomentumSupport (jetEnlargedSamplingRadius D' l) → U.ReferenceFlavorNeutral →
      FoldedTaylorChildTransport D' E l K U →
      FoldedTaylorChildTransport D' E l (JetKernel.tsum O.term) ((jetKernelCanonicalIntegration g).integration l U) := by
  intro D' S ζ l s t s' V O K g C C' hV hO hKE hKC U hU hUE hUC hRel
  let gF (k : ℕ) := printedFixedRatioFoldedLine E w z k 1
  have he : S.pair l = gF l := by
    simp only [S, l, gF, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
      printedFixedRatioFoldedLineSchedule, ite_eq_left hline]
  have C₀ : JetKernelTreeShellControl (gF l) κ s c₁ cΓ := by rw [← he]; exact C
  have hK : K.normAt κ b s ≤ ENNReal.ofReal x := (JetKernel.tsum_normAt_le V.term κ b s).trans hV
  have ht : 0 < t := div_pos E.dStar.property (by positivity)
  have hout : JetKernel.tsum O.term = (jetKernelCanonicalIntegration gF).integration l K := by
    calc
      _ = (jetKernelCanonicalIntegration (fun _ => S.pair l)).integration 0 K :=
        V.contract_tsum_of_finiteMass _ C hb ht (hV.trans_lt ENNReal.ofReal_lt_top) hO
      _ = _ := foldedInitial_integration_congr (fun _ => S.pair l) gF 0 l he K
  rw [hout]
  exact foldedTaylorIntegration_transport_of_childSymbols D cutoff hcutoff E w z hz (by omega)
    hguard K C₀ hκ hb hκ' hb' hreserve hreserve' hx hsmall hK hKE hKC hx' hsmall' U C' hU hUE hUC hRel

/-- The raw fast comparison follows from the two original raw and
all-slow comparisons. The Taylor fast output consists of the signed
unary and branching kernels with their existing factorials. -/
theorem printedFixedRatioFolded_fastOutput_childTransport_of_masses
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (S : PrintedFixedRatioSchedule)
    (ζ : ℕ → ℂ) (j : ℕ) (G : JetKernelIntegration D.shell.p) (U : JetKernel D.shell.p)
    {κ b t κ' b' t' : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t)
    (hκ' : 0 ≤ κ') (hb' : 0 < b') (ht' : 0 < t') :
    let l := j + 1
    let V := S.input ζ j
    let O := V.contract (S.pair l)
    let K := JetKernel.tsum V.term
    let L := JetKernel.tsum (fun i : PrintedFastIx V.Ix => O.term (.inr i))
    let F := (G.selfPart l U).add (G.branchingPart l U)
    (∑' i, (O.term i).normAt κ b t) < ⊤ → U.FiniteAt κ' b' t' → F.FiniteAt κ' b' t' →
    FoldedTaylorChildTransport D E l K U →
    FoldedTaylorChildTransport D E l (JetKernel.tsum O.term) (G.integration l U) →
    FoldedTaylorChildTransport D E l L F := by
  intro l V O K L F hO hU hF hInput hOutput
  have h := printedFixedRatioFoldedOutput_tsum_eq_of_mass S ζ j hb ht hO
  change JetKernel.tsum O.term = K.add L at h
  have h' : G.integration l U = U.add F := by
    apply JetKernel.ext_value
    funext n a x
    exact add_assoc _ _ _
  rw [h, h'] at hOutput
  have hMass : (∑' i, (V.term i).normAt κ b t) +
      (∑' i : PrintedFastIx V.Ix, (O.term (.inr i)).normAt κ b t) < ⊤ := by
    change (∑' i : V.Ix ⊕ PrintedFastIx V.Ix, (O.term i).normAt κ b t) < ⊤ at hO
    rw [ENNReal.summable.tsum_sum ENNReal.summable] at hO
    exact hO
  obtain ⟨hK, hL⟩ := ENNReal.add_lt_top.mp hMass
  exact hInput.of_add_left hOutput hκ hb ht hκ' hb' ht'
    ((JetKernel.tsum_normAt_le V.term κ b t).trans_lt hK)
    ((JetKernel.tsum_normAt_le (fun i : PrintedFastIx V.Ix => O.term (.inr i)) κ b t).trans_lt hL) hU hF

/-- The physical trim removes the normalized fresh all-slow term and
acts identically on the normalized irrelevant carry. The remaining
trim acts on the same fast kernel used in the folded receiver step. -/
theorem foldedTaylorPhysical_trim_integration_of_masses {p : Fin 2 → Momentum} [JetSamplingKernel]
    (D : InfraredShellData) (G : JetKernelIntegration p) (j : ℕ)
    (I : JetKernel p) (v : JetLocalCoefficients) (ζ : ℂ) {κ b s t : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (ht : 0 < t) (hvalid : JetSamplingKernel.Valid D (j + 1))
    (hI : I.IsIrrelevant) (hIf : (I.normalize ζ).FiniteAt κ b t) :
    let L := JetKernel.localize p s v
    let U := L.add I
    let F := (G.selfPart j U).add (G.branchingPart j U)
    (F.normalize ζ).FiniteAt κ b t →
    ((G.integration j U).normalize ζ).trim D (j + 1) =
      (I.normalize ζ).add ((F.normalize ζ).trim D (j + 1)) := by
  intro L U F hF
  have hEq : (G.integration j U).normalize ζ =
      (L.normalize ζ).add ((I.normalize ζ).add (F.normalize ζ)) := by
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernelIntegration.integration, U, F, JetKernel.normalize, JetKernel.add]
    ring
  have hL : (L.normalize ζ).FiniteAt κ b t := JetKernel.normalize_localize_finiteAt p s v ζ κ b t
  rw [hEq, JetKernel.trim_add_of_finiteAt hL (hIf.add hF ht.le) hκ hb ht D (j + 1) hvalid,
    JetKernel.trim_add_of_finiteAt hIf hF hκ hb ht D (j + 1) hvalid,
    show (L.normalize ζ).trim D (j + 1) = JetKernel.zero p from JetKernel.trim_normalize_localize p s v ζ D (j + 1),
    (hI.normalize ζ).trim_eq D (j + 1)]
  apply JetKernel.ext_value
  funext n a x
  exact zero_add _

/-- The unary and branching parts retain a finite raw mass on the
physical receiver, with either unit normalization or the prescribed
outgoing normalization. The same one-shell estimate controls both. -/
theorem foldedTaylorPhysical_fast_normalize_finiteAt_of_shellControl
    {p : Fin 2 → Momentum} (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (K : JetKernel p)
    {κ b s c₁ cΓ x : ℝ} (S : JetKernelTreeShellControl (g j) κ s c₁ cΓ)
    (hb : 0 < b) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1) (hK : K.normAt κ b s ≤ ENNReal.ofReal x) :
    let G := jetKernelCanonicalIntegration g
    let F := (G.selfPart j K).add (G.branchingPart j K)
    (F.normalize ζ).FiniteAt κ b (s / 2) := by
  intro G F
  have hA : G.OneStepEstimate j κ b s c₁ cΓ jetKernelOneStepSelfConstant (1 / 96) ζ :=
    S.oneStepEstimate b (1 / 96) ζ hb le_rfl
  have hs := S.scale_pos
  have hpre := G.selfPart_pretrimNorm_le_of_oneStepNormEstimate j κ b s c₁ cΓ
    jetKernelOneStepSelfConstant (1 / 96) ζ hA hζ hreserve K
  have hself : ((G.selfPart j K).normalize ζ).FiniteAt κ b (s / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top S.kappa_nonneg hs.le
      (hpre.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.trans_lt ENNReal.ofReal_lt_top)))
  have hbranch := G.branchingPart_quadratic_bound_of_oneStepNormEstimate j κ b s c₁ cΓ
    jetKernelOneStepSelfConstant (1 / 96) ζ hA hζ hreserve K x hx hK
    (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
  have hbranchF : ((G.branchingPart j K).normalize ζ).FiniteAt κ b (s / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top S.kappa_nonneg hs.le
      (hbranch.trans_lt ENNReal.ofReal_lt_top)
  change (((G.selfPart j K).add (G.branchingPart j K)).normalize ζ).FiniteAt κ b (s / 2)
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  rw [JetKernel.normalize_add]
  exact hself.add hbranchF (half_pos hs).le

end TiltedIsing.Impl.Reference.GMT17Printed
