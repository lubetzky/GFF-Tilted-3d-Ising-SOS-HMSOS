-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsInitialRoot
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesUniformStatements

import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalEndpoint
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
import TiltedIsing.Impl.RG.JetKernelShortMemoryConsequences
import TiltedIsing.Impl.RG.JetKernelTreeSampledInitial
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.ReferencePlanarFlowSmallness
import TiltedIsing.Impl.RG.ReferencePlanarSignedTreeFlow
import Mathlib.Tactic

/-! # Signed root mass for the source-free action

Lemma 5.11 [`lem:rooted-tree`]; the proof of Proposition 5.12 [`prop:conditional-first-step`]. The action at scale zero is the initial
kernel. At every successor scale its terms are the normalized carry
and the signed contracted roots on the previous sampled input.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The index for the untrimmed action. There is one initial term at
scale zero. Each successor uses the prescribed endpoint and the
previous scale's sampled remainder tree family as its child indices. -/
@[expose] def sampledActionRootIndex
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) : ℕ → Type
  | 0 => Unit
  | k + 1 =>
    let G := sourceRGIntegration D g
    let I := JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit k
    I ⊕ JetKernelTreeContractedRootIndex G k I

/-- The actual signed untrimmed terms at the output scale, including
the normalized carry and with no local endpoint inserted after the root. -/
@[expose] noncomputable def sampledActionRootTerm
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p) : (h : ℕ) → sampledActionRootIndex D g h → JetKernel D.shell.p
  | 0 => fun _ => V
  | k + 1 => untrimmedRootTerms (sourceRGIntegration D g) k
    (jetKernelTreeInputFamily (infraredScale D.shell k) (H.localCoefficients k)
      (sourceRGSampledIrrelevantTree D g H V k)) (H.normalization k)

private theorem inputMajorant_le (C : JetFlowConstants) (ε δ : ℝ)
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀) (h : ℕ) :
    C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h ≤
      (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2) * ε := by
  have hu := (jetKernelTreeUnabsorbedMajorant_le_majorant C ε δ hδ h).trans
    (jetKernelTreeScalarMajorant_bound C ε δ hδ hδε hε h)
  change jetKernelTreePreabsorptionMajorant C ε δ h ≤ _ at hu
  have hdecay : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hdecay₁ : jetFlowDecay ≤ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
  have hlin := mul_le_mul_of_nonneg_left hδε (show 0 ≤ 3 * C.cS by positivity [C.cS_pos])
  have hinitial := mul_le_of_le_one_left (show 0 ≤ 3 * C.cS * δ by positivity [C.cS_pos])
    (pow_le_one₀ hdecay hdecay₁ (n := h))
  have hquad : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁ JetFlowConstants.cR
    exact div_nonneg (by positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos]) (by linarith)
  have hε₁ : ε ≤ 1 := hε.trans (C.epsilon_le.trans ((min_le_left _ _).trans (by norm_num)))
  have hεsq : ε ^ 2 ≤ ε := by nlinarith [hδ.trans hδε]
  have hquadratic := mul_le_mul_of_nonneg_left hεsq (mul_nonneg hquad (sq_nonneg C.CLoc))
  nlinarith

private theorem trim_normAt_transport {p p' : Fin 2 → ℝ × ℝ}
    [JetSamplingKernel] (hp : p = p') (V : JetKernel p) (D : InfraredShellData) (κ b : ℝ) :
    ((hp ▸ V : JetKernel p').trim D 0).normAt κ b (infraredScale D 0) =
      (V.trim D 0).normAt κ b (infraredScale D 0) := by
  cases hp
  rfl

private theorem rootNorm_transport {p p' : Fin 2 → ℝ × ℝ}
    (hp : p = p') (V : JetKernel p) (κ b s : ℝ) :
    rootNorm (hp ▸ V : JetKernel p') κ b s = V.normAt κ b s := by
  cases hp
  rfl

private theorem sampledInput_eq_and_bound_of_flow
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (A : JetFlowConstants) (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hflow : ReferencePlanarP115MarkedTreeFlow D A (sourceRGIntegration D g) H j ε δ)
    (hinit : let _sampler : JetSamplingKernel := jetF54SamplingKernel D
      (∑' _ : Unit, (V.trim D.shell 0).normAt A.κ A.ρ (infraredScale D.shell 0)) ≤
        ENNReal.ofReal (3 * A.cS * δ))
    (hShell : ∀ k ≤ j, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (g k)) A.κ (infraredScale D.shell k) A.c₁ A.cΓ))
    (k : ℕ) (hk : k ≤ j) :
    let U := jetKernelTreeInputFamily (infraredScale D.shell k) (H.localCoefficients k)
      (sourceRGSampledIrrelevantTree D g H V k)
    JetKernel.tsum U = sourceRGSampledSourceFreeInput D g H V k ∧
      (∑' i, rootNorm (U i) A.κ A.ρ (infraredScale D.shell k)) ≤
        ENNReal.ofReal (A.CLoc * ε + jetKernelTreePreabsorptionMajorant A ε δ k) := by
  let sampler : JetSamplingKernel := jetF54SamplingKernel D
  let G := sourceRGIntegration D g
  let K₀ := V.trim D.shell 0
  have hK₀ : K₀.IsIrrelevant := V.trim_isIrrelevant D.shell 0
  have hε : 0 ≤ ε := hδ.trans hflow.δε
  have hseedFlow : ∀ i, G.irrelevantFlow D.shell H K₀ i = G.irrelevantFlow D.shell H V i := by
    intro i
    induction i with
    | zero => exact hK₀.trim_eq D.shell 0
    | succ i ih => simp only [JetKernelIntegration.irrelevantFlow, ih]
  have hk' := hk.trans (Nat.le_succ j)
  have hisum := referencePlanar_p115_signedTreeFlow_of_shellControl D A
    (sourceRGPairing D g) H K₀ j ε δ hδ hflow hK₀ hinit hShell k hk'
  have hm := jetKernelTreeSampledPositiveFamily_sum_normAt_le_preabsorption_of_trimBound
    A G D.shell H (fun _ : Unit => K₀) (fun _ => hK₀) j ε δ hδ hflow.δε hflow.εbound
    hinit hflow.step hflow.norm hflow.reserve hflow.trim hflow.localBound hflow.small k hk'
  let s := infraredScale D.shell k
  let I := sourceRGSampledIrrelevantTree D g H V k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hL : 0 ≤ A.CLoc * ε := mul_nonneg (by unfold JetFlowConstants.CLoc; positivity) hε
  constructor
  · rw [jetKernelTreeInputFamily_tsum _ _ _ (jetKernelTree_coefficient_summable_all I A.κ A.ρ s
      (zero_lt_one.trans_le A.rho_ge_one) hs (hm.trans_lt ENNReal.ofReal_lt_top))]
    have he : JetKernel.tsum I = G.irrelevantFlow D.shell H V k := hisum.trans (hseedFlow k)
    rw [he]
    rfl
  · apply (jetKernelTreeInputFamily_sum_normAt_le_of_magnitude I A.κ A.ρ s ε hs
      hε (H.localCoefficients k) (hflow.localBound k hk)).trans
    exact (add_le_add le_rfl hm).trans_eq (ENNReal.ofReal_add hL
      (jetKernelTreePreabsorptionMajorant_nonneg A ε δ hδ k)).symm

private theorem sampledActionRootTerm_succ_mass
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p) (k : ℕ) {κ b c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (g k)) κ
      (infraredScale D.shell k) c₁ cΓ)
    (hb : 0 < b) (hζ : ‖H.normalization k - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖H.normalization k‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (x : ℝ) (hx : 0 ≤ x) (hsmall : (c₁ / cΓ) * x ≤ 1)
    (hinput :
      let U := jetKernelTreeInputFamily (infraredScale D.shell k) (H.localCoefficients k)
        (sourceRGSampledIrrelevantTree D g H V k)
      JetKernel.tsum U = sourceRGSampledSourceFreeInput D g H V k ∧
        (∑' i, rootNorm (U i) κ b (infraredScale D.shell k)) ≤ ENNReal.ofReal x) :
    let T := sampledActionRootTerm D g H V (k + 1)
    JetKernel.tsum T = coefficientRgSampledIntegratedKernel D g H V (k + 1) ∧
      (∑' i, rootNorm (T i) κ b (infraredScale D.shell (k + 1))) ≤
        ENNReal.ofReal ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * x) := by
  let G := sourceRGIntegration D g
  obtain ⟨he, hm⟩ := hinput
  obtain ⟨hn, ht⟩ := untrimmedRootTerms_of_shellControl (sourceRGPairing D g) k S
    hb (H.normalization k) hζ hreserve _ x hx hm hsmall
  constructor
  · rw [coefficientRgSampledIntegratedKernel_succ]
    exact ht.trans (congrArg (fun K => (G.integration k K).normalize (H.normalization k)) he)
  · rw [infraredScale_succ]
    exact hn

/-- Current prescribed local leaves are excluded from the initial
remainder subfamily. -/
@[expose] def sampledInputHasInitial
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (k : ℕ) :
    JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex (sourceRGIntegration D g) Unit k → Prop
  | .inl _ => False
  | .inr t => JetKernelTreeHasInitial (sourceRGIntegration D g) Unit k t

/-- A root of the actual sampled action uses the initial remainder
when one of its children contains a scale-zero irrelevant leaf. -/
@[expose] def sampledActionRootHasInitial
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (k : ℕ) :
    sampledActionRootIndex D g (k + 1) → Prop :=
  RootHasChild (sourceRGIntegration D g) k (sampledInputHasInitial D g k)

private theorem sampledInput_initialMass
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (A : JetFlowConstants) (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hflow : ReferencePlanarP115MarkedTreeFlow D A (sourceRGIntegration D g) H j ε δ)
    (hinit : let _sampler : JetSamplingKernel := jetF54SamplingKernel D
      (∑' _ : Unit, (V.trim D.shell 0).normAt A.κ A.ρ (infraredScale D.shell 0)) ≤
        ENNReal.ofReal (3 * A.cS * δ))
    (k : ℕ) (hk : k ≤ j) :
    let U := jetKernelTreeInputFamily (infraredScale D.shell k) (H.localCoefficients k)
      (sourceRGSampledIrrelevantTree D g H V k)
    (∑' i : {i // sampledInputHasInitial D g k i},
      rootNorm (U i.val) A.κ A.ρ (infraredScale D.shell k)) ≤
      ENNReal.ofReal (3 * A.cS * δ * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (k : ℝ))) := by
  let sampler : JetSamplingKernel := jetF54SamplingKernel D
  let G := sourceRGIntegration D g
  let I := JetKernelTreePositiveIndex G Unit k
  let J := {t : I // JetKernelTreeHasInitial G Unit k t}
  let B := {t // sampledInputHasInitial D g k t}
  let E : J ≃ B :=
    { toFun := fun t => ⟨.inr t.val, t.property⟩
      invFun := fun t => match t with
        | ⟨.inl _, ht⟩ => False.elim ht
        | ⟨.inr v, ht⟩ => ⟨v, ht⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨v | v, hv⟩
        · exact False.elim hv
        · rfl }
  intro U
  let f (t : B) := rootNorm (U t.val) A.κ A.ρ (infraredScale D.shell k)
  change (∑' t, f t) ≤ _
  rw [← E.tsum_eq f]
  have hmass := jetKernelTreeSampledInitialSubfamily_bound_of_trimBound A G D.shell H
    (fun _ : Unit => V.trim D.shell 0) (fun _ => V.trim_isIrrelevant D.shell 0)
    j ε δ hδ hflow.δε hflow.εbound hinit hflow.step hflow.norm hflow.reserve hflow.trim
    hflow.localBound hflow.small k (hk.trans (Nat.le_succ j))
  refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpw : jetFlowMemory ^ k = (2 : ℝ) ^ (-(3 / 4 : ℝ) * (k : ℝ)) := by
    rw [jetFlowMemory, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← hpw, mul_comm (3 * A.cS * δ)]
  exact mul_le_mul_of_nonneg_right (jetFlowDecay_pow_le_memory k) (by positivity [A.cS_pos])

private theorem sampledActionRoot_initialMass
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p) (A : JetFlowConstants) (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hflow : ReferencePlanarP115MarkedTreeFlow D A (sourceRGIntegration D g) H j ε δ)
    (hinit : let _sampler : JetSamplingKernel := jetF54SamplingKernel D
      (∑' _ : Unit, (V.trim D.shell 0).normAt A.κ A.ρ (infraredScale D.shell 0)) ≤
        ENNReal.ofReal (3 * A.cS * δ))
    (hShell : ∀ k ≤ j, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (g k)) A.κ (infraredScale D.shell k) A.c₁ A.cΓ))
    (k : ℕ) (hk : k ≤ j) :
    (∑' t : {t // sampledActionRootHasInitial D g k t},
      rootNorm (sampledActionRootTerm D g H V (k + 1) t.val) A.κ A.ρ
        (infraredScale D.shell (k + 1))) ≤
      ENNReal.ofReal ((8 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt A.cΓ / A.ρ) ^ 2) *
        (3 * A.cS * δ * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (k : ℝ)))) := by
  obtain ⟨S⟩ := hShell k hk
  let x := A.CLoc * ε + jetKernelTreePreabsorptionMajorant A ε δ k
  let m := 3 * A.cS * δ * (2 : ℝ) ^ (-(3 / 4 : ℝ) * (k : ℝ))
  have hx : 0 ≤ x := by
    dsimp [x]
    exact add_nonneg (mul_nonneg (by unfold JetFlowConstants.CLoc; positivity) (hδ.trans hflow.δε))
      (jetKernelTreePreabsorptionMajorant_nonneg A ε δ hδ k)
  have hm : 0 ≤ m := by dsimp [m]; positivity [A.cS_pos]
  have hζ := (hflow.norm k hk).trans (hflow.εbound.trans (A.epsilon_le.trans (min_le_left _ _)))
  have hinput := (sampledInput_eq_and_bound_of_flow D g H V A j ε δ hδ hflow hinit hShell k hk).2
  have hmarked := sampledInput_initialMass D g H V A j ε δ hδ hflow hinit k hk
  rw [infraredScale_succ]
  exact untrimmedRootTerms_restrictedMass_of_shellControl (sourceRGPairing D g) k S
    (zero_lt_one.trans_le A.rho_ge_one) (H.normalization k) hζ (hflow.reserve k hk)
    (sampledInputHasInitial D g k) _ x m hx hm hinput hmarked (hflow.small k hk)

/-- One choice of constants bounds the incoming family and the sum of
the individual untrimmed signed root norms on the full regular prefix.
The incoming and outgoing sums are the actual sampled kernels. In
particular the outgoing sum represents the physical low-form class
on the same chart. The endpoint bound is on the untrimmed initial
interaction and the history supplies only local coefficients and
primitive shell bounds. -/
theorem sampledF54_rootMass
    (D : AdaptedInfraredCutoffData) (κShell c₁ cΓ : {x : ℝ // 0 < x}) :
    ∃ (κ : {x : ℝ // 0 < x}) (b ε₀ C : ℝ), κ.val ≤ κShell.val ∧
      1 ≤ b ∧ 0 < ε₀ ∧ ε₀ ≤ b⁻¹ ∧ 0 < C ∧
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
        (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
      ∀ (j : ℕ) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory),
        SourceRGHistoryBounds D κShell.val c₁.val cΓ.val ε.val j g H →
        let V : JetKernel D.shell.p := hp ▸ W.toJetKernel
        (∀ h ≤ j,
          let U := jetKernelTreeInputFamily (infraredScale D.shell h) (H.localCoefficients h)
            (sourceRGSampledIrrelevantTree D g H V h)
          JetKernel.tsum U = sourceRGSampledSourceFreeInput D g H V h ∧
            (∑' i, rootNorm (U i) κ.val b (infraredScale D.shell h)) ≤
              ENNReal.ofReal (C * ε.val)) ∧
        (∀ h ≤ j + 1,
          let T := sampledActionRootTerm D g H V h
          JetKernel.tsum T = coefficientRgSampledIntegratedKernel D g H V h ∧
            (∑' i, rootNorm (T i) κ.val b (infraredScale D.shell h)) ≤
              ENNReal.ofReal (C * ε.val)) ∧
        (∀ k ≤ j,
          let T := sampledActionRootTerm D g H V (k + 1)
          (∑' t : {t // sampledActionRootHasInitial D g k t},
            rootNorm (T t.val) κ.val b (infraredScale D.shell (k + 1))) ≤
              ENNReal.ofReal (C * δ * (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)))) := by
  let sampler : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨cI, c₀, hI, hc₀, initialTrim⟩ := jetInitialEndpoint_trim_bound
  obtain ⟨cS, cₛ, hS, hcₛ, regularTrim⟩ := JetKernel.trim_normAt_le
  let κ : {x : ℝ // 0 < x} :=
    ⟨min κShell.val (min c₀ cₛ), lt_min κShell.property (lt_min hc₀ hcₛ)⟩
  have hκShell : κ.val ≤ κShell.val := min_le_left _ _
  have hκ₀ : κ.val ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hκₛ : κ.val ≤ cₛ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨M₁, M₂, hM₁, hM₂, trim⟩ := regularTrim κ.val κ.property hκₛ
  let cR := 6 * cS * max M₁ M₂
  have hR : 0 < cR := by
    have hm : 0 < max M₁ M₂ := zero_lt_one.trans_le (hM₁.trans (le_max_left _ _))
    dsimp [cR]
    positivity
  obtain ⟨b, hb, hgram, hself⟩ := jetFlow_choose_degree cR cΓ.val
  obtain ⟨A, hAκ, hAI, hAR, hA₁, hAΓ, hAb, _, _⟩ :=
    jetFlow_choose_constants κ.val cI cR c₁.val cΓ.val b 1 1 κ.property
      (zero_lt_one.trans_le hI) hR c₁.property cΓ.property hb
      (by norm_num) (by norm_num) hgram hself
  obtain ⟨a, ha, haA, hsmall⟩ := referencePlanar_preabsorption_smallness A
  let B := A.CLoc + 3 * A.cS + A.C₁ * A.CLoc ^ 2
  let L := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt A.cΓ / A.ρ) ^ 2
  let R := (L + 2) * (3 * A.cS) * (2 : ℝ) ^ (3 / 4 : ℝ)
  let C := max 1 (max (max B (L * B)) R)
  have hC₁ : 1 ≤ C := le_max_left _ _
  have hCbig : max B (L * B) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCB : B ≤ C := (le_max_left _ _).trans hCbig
  have hCL : L * B ≤ C := (le_max_right _ _).trans hCbig
  have hCR : R ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨κ, b, a, C, hκShell, hb, ha, ?_, zero_lt_one.trans_le hC₁, ?_⟩
  · rw [← hAb]
    exact haA.trans (A.epsilon_le.trans (min_le_right _ _))
  intro ε hε W hp δ hδ hδε hW j g H hH
  let V : JetKernel D.shell.p := hp ▸ W.toJetKernel
  let G := sourceRGIntegration D g
  let K₀ := V.trim D.shell 0
  have hεA : ε.val ≤ A.ε₀ := hε.trans haA
  have hε96 : ε.val ≤ 1 / 96 := hεA.trans (A.epsilon_le.trans (min_le_left _ _))
  have hbε : b ≤ ε.val⁻¹ := by
    have hz : ε.val ≤ b⁻¹ := hεA.trans
      (A.epsilon_le.trans ((min_le_right _ _).trans_eq (congrArg Inv.inv hAb)))
    exact (le_inv_comm₀ (zero_lt_one.trans_le hb) ε.property.1).mpr hz
  have hs₀ : (⟨infraredScale D.shell 0, div_pos D.shell.dStar.property (by positivity)⟩ :
      {x : ℝ // 0 < x}) = D.shell.dStar := by
    apply Subtype.ext
    simp [infraredScale]
  have hseed : K₀.normAt A.κ A.ρ (infraredScale D.shell 0) ≤
      ENNReal.ofReal (3 * A.cS * δ) := by
    rw [hAκ, hAb, hAI, ENNReal.ofReal_mul (by linarith : 0 ≤ 3 * cI)]
    have ht := initialTrim κ hκ₀ D.shell (jetF54SamplingKernel_valid D 0)
      ε b (zero_le_one.trans hb) hbε W
    rw [hs₀] at ht
    change ((hp ▸ W.toJetKernel : JetKernel D.shell.p).trim D.shell 0).normAt κ.val b
      (infraredScale D.shell 0) ≤ _
    rw [trim_normAt_transport hp]
    exact ht.trans (mul_le_mul_right hW _)
  have hinit : (∑' _ : Unit, K₀.normAt A.κ A.ρ (infraredScale D.shell 0)) ≤
      ENNReal.ofReal (3 * A.cS * δ) := by
    simpa only [tsum_fintype, Fintype.sum_unique] using hseed
  have hnorm (k : ℕ) (hk : k ≤ j) : ‖H.normalization k - 1‖ ≤ ε.val := (hH k hk).2.1
  have hloc (k : ℕ) (hk : k ≤ j) : ((H.localCoefficients k).magnitude : ℝ) ≤ ε.val :=
    (jetFlowLocalDecode_magnitude_le_norm (jetFlowLocalEncode (H.localCoefficients k))).trans
      (hH k hk).1
  have hShell (k : ℕ) (hk : k ≤ j) : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (g k)) A.κ (infraredScale D.shell k) A.c₁ A.cΓ) := by
    obtain ⟨S⟩ := (hH k hk).2.2.1.2
    rw [hA₁, hAΓ]
    exact referencePlanar_shellControl_mono S A.κ_pos.le (hAκ ▸ hκShell)
  have hstep (k : ℕ) (hk : k ≤ j) : G.OneStepEstimate k A.κ A.ρ (infraredScale D.shell k)
      A.c₁ A.cΓ jetKernelOneStepSelfConstant ε.val (H.normalization k) := by
    obtain ⟨S⟩ := hShell k hk
    exact S.oneStepEstimate A.ρ ε.val (H.normalization k)
      (zero_lt_one.trans_le A.rho_ge_one) hε96
  have htrim (k : ℕ) (_ : k ≤ j) (K : JetKernel D.shell.p) :
      (K.trim D.shell (k + 1)).normAt A.κ A.ρ (infraredScale D.shell k / 2) ≤
        ENNReal.ofReal A.cR * K.pretrimNorm A.κ A.ρ (infraredScale D.shell k) := by
    simpa only [hAκ, hAR, cR, infraredScale_succ] using
      trim D.shell k (jetF54SamplingKernel_valid D (k + 1)) A.ρ D.shell.p K
  have hreserve := referencePlanar_markedTree_normalization_reserve A H j ε.val hεA hnorm
  have hsmall' (k : ℕ) := hsmall ε.val δ hδ hδε hε k
  have hflow : ReferencePlanarP115MarkedTreeFlow D A G H j ε.val δ :=
    ⟨hδε, hεA, hstep, hnorm, hreserve, htrim, hloc, fun k _ => hsmall' k⟩
  let x := fun k => A.CLoc * ε.val + jetKernelTreePreabsorptionMajorant A ε.val δ k
  have hx (k : ℕ) : 0 ≤ x k := by
    dsimp only [x]
    have hCLoc : 0 ≤ A.CLoc := by unfold JetFlowConstants.CLoc; positivity
    exact add_nonneg (mul_nonneg hCLoc ε.property.1.le)
      (jetKernelTreePreabsorptionMajorant_nonneg A ε.val δ hδ k)
  have hinput (k : ℕ) (hk : k ≤ j) :=
    sampledInput_eq_and_bound_of_flow D g H V A j ε.val δ hδ hflow hinit hShell k hk
  constructor
  · intro k hk
    obtain ⟨he, hm⟩ := hinput k hk
    refine ⟨he, ?_⟩
    rw [← hAκ, ← hAb]
    exact hm.trans (ENNReal.ofReal_le_ofReal ((inputMajorant_le A ε.val δ hδ hδε hεA k).trans
      (mul_le_mul_of_nonneg_right hCB ε.property.1.le)))
  · constructor
    · intro h hh
      cases h with
      | zero =>
        constructor
        · apply JetKernel.ext_value
          funext n α z
          change (∑' _ : Unit, V.value n α z) = V.value n α z
          simp only [tsum_fintype, Fintype.sum_unique]
        · change (∑' _ : Unit, rootNorm V κ.val b (infraredScale D.shell 0)) ≤ _
          rw [tsum_fintype, Fintype.sum_unique]
          have hv : rootNorm V κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ := by
            change rootNorm (hp ▸ W.toJetKernel : JetKernel D.shell.p)
              κ.val b (infraredScale D.shell 0) ≤ _
            rw [rootNorm_transport hp]
            have hscale : infraredScale D.shell 0 = D.shell.dStar.val := by simp [infraredScale]
            rw [hscale]
            exact (W.toJetKernel.normAt_le_initialMomentNorm κ.val b D.shell.dStar.val
              D.shell.dStar.property.le).trans
              ((W.initialMomentNorm_le_endpointNorm ε D.shell.dStar κ b
                (zero_le_one.trans hb) hbε).trans hW)
          refine hv.trans (ENNReal.ofReal_le_ofReal (hδε.trans ?_))
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hC₁ ε.property.1.le
      | succ k =>
        have hk : k ≤ j := Nat.le_of_succ_le_succ hh
        obtain ⟨S⟩ := hShell k hk
        obtain ⟨he, hm⟩ := sampledActionRootTerm_succ_mass D g H V k S
          (zero_lt_one.trans_le A.rho_ge_one) ((hnorm k hk).trans hε96)
          (hreserve k hk) (x k) (hx k) (hsmall' k) (hinput k hk)
        refine ⟨he, ?_⟩
        rw [← hAκ, ← hAb]
        apply hm.trans
        apply ENNReal.ofReal_le_ofReal
        have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
          have h := jetKernelOneStep_le_self_constant 0
          norm_num at h
          linarith
        have hL : 0 ≤ L := by dsimp [L]; positivity
        exact (mul_le_mul_of_nonneg_left (inputMajorant_le A ε.val δ hδ hδε hεA k) hL).trans
          (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCL ε.property.1.le)

    · intro k hk
      rw [← hAκ, ← hAb]
      apply (sampledActionRoot_initialMass D g H V A j ε.val δ hδ hflow hinit hShell k hk).trans
      apply ENNReal.ofReal_le_ofReal
      have hrate : (2 : ℝ) ^ (-(3 / 4 : ℝ) * (k : ℝ)) =
          (2 : ℝ) ^ (3 / 4 : ℝ) * (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        ring
      rw [hrate]
      calc
        _ = R * δ * (2 : ℝ) ^ (-(3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          dsimp [R, L]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCR hδ)
          (Real.rpow_nonneg (by norm_num) _)

/-- The source-free plane root statement follows by taking the signed sum
itself as the representative of the integrated action. -/
theorem sampledF54_planeRootCard
    (D : AdaptedInfraredCutoffData) (κShell c₁ cΓ : {x : ℝ // 0 < x}) :
    ∃ (κ : {x : ℝ // 0 < x}) (b ε₀ C : ℝ), κ.val ≤ κShell.val ∧
      1 ≤ b ∧ 0 < ε₀ ∧ ε₀ ≤ b⁻¹ ∧ 0 < C ∧
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
        (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
      ∀ (j : ℕ) (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory),
        SourceRGHistoryBounds D κShell.val c₁.val cΓ.val ε.val j g H →
        ∃ K : JetKernel D.shell.p,
          Quotient.mk (sourceRGActionSetoid D j) K =
            coefficientRgSampledIntegratedAction D g H (hp ▸ W.toJetKernel) j ∧
          rootNorm K κ.val b (infraredScale D.shell j) ≤ ENNReal.ofReal (C * ε.val) := by
  obtain ⟨κ, b, ε₀, C, hκ, hb, hε₀, hbε₀, hC, h⟩ := sampledF54_rootMass D κShell c₁ cΓ
  refine ⟨κ, b, ε₀, C, hκ, hb, hε₀, hbε₀, hC, ?_⟩
  intro ε hε W hp δ hδ hδε hW j g H hH
  let T := sampledActionRootTerm D g H (hp ▸ W.toJetKernel) j
  obtain ⟨he, hm⟩ := (h ε hε W hp δ hδ hδε hW j g H hH).2.1 j (Nat.le_succ _)
  exact ⟨JetKernel.tsum T, congrArg (Quotient.mk _) he,
    (JetKernel.tsum_normAt_le T κ.val b (infraredScale D.shell j)).trans hm⟩

end TiltedIsing.Impl.RG.Packet3
