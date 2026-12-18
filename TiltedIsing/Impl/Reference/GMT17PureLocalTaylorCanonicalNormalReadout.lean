-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalOrderReadout
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import TiltedIsing.Impl.RG.JetKernelChosenFlowConstants
import TiltedIsing.Impl.RG.JetKernelTrimBound
import TiltedIsing.Impl.RG.JetKernelTreeSampledStepIdentification
import TiltedIsing.Impl.RG.JetKernelTreePositiveSmallness
import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-! # Normal coupling-order readouts for the causal reference shells

The incoming signed tree mass and the terminal shell reserve use the same
constants. The radius is chosen before either the history or the scale.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem trim_zero_reference [JetSamplingKernel] (p : Fin 2 → ℝ × ℝ)
    (D : InfraredShellData) (j : ℕ) : (JetKernel.zero p).trim D j = JetKernel.zero p :=
  JetKernel.IsIrrelevant.trim_eq ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ D j

private theorem canonicalSelf_zero_reference {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (d : JetKernelOneStepCanonicalSelfIndex) :
    JetKernel.oneStepCanonicalSelf g d (JetKernel.zero p) = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  exact JetKernel.oneStepColorContraction_value_zero_of_input_zero g d.datum
    (fun _ => JetKernel.zero p) 0 (fun _ _ _ => rfl) n a x

private theorem canonicalBranch_zero_reference [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) {I : Type*}
    (X : I → JetKernel p) (ζ : ℂ)
    (d : JetKernelTreeBranchingIndex (jetKernelCanonicalIntegration g) j I)
    (h : X (d.2.2 0) = JetKernel.zero p) :
    jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration g) j X ζ d = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  have hv := JetKernel.oneStepColorContraction_value_zero_of_input_zero (g j) d.2.1
    (fun i => X (d.2.2 i)) 0 (fun m b y => by rw [h]; rfl) n a x
  simp [jetKernelTreeBranchingTerm, jetKernelCanonicalIntegration, JetKernel.normalize,
    JetKernel.smul, JetKernel.zero, hv]

/-- A canonical terminal term of order zero vanishes because its
incoming leaf is the zero irrelevant interaction. -/
theorem canonicalReferenceRootTerm_eq_zero_of_order_zero
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (J : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H := criticalCanonicalReadoutHistory (fun _ => 1) z J
    let K j := canonicalReferenceIrrelevantFamily g D.shell H (JetKernel.zero D.shell.p) j
    let V j := jetKernelTreeInputFamily (infraredScale D.shell j) (H.localCoefficients j) (K j)
    let T := Sum.elim (V J) (jetKernelTreeContractedRootTerm G J (V J) 1)
    ∀ i, canonicalReferenceRootOrder G J i = 0 → T i = JetKernel.zero D.shell.p := by
  intro g G H K V T
  let : JetSamplingKernel := jetF54SamplingKernel D
  let d j : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j → ℕ :=
    Sum.elim (fun _ => 1) (canonicalReferenceTreeOrder G j)
  have hinput (j : ℕ)
      (ih : ∀ i, canonicalReferenceTreeOrder G j i = 0 → K j i = JetKernel.zero D.shell.p)
      (i : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j) (hi : d j i = 0) :
      V j i = JetKernel.zero D.shell.p := by
    cases i with
    | inl i =>
      change (1 : ℕ) = 0 at hi
      omega
    | inr i => exact ih i hi
  have hnormalize (ζ : ℂ) : (JetKernel.zero D.shell.p).normalize ζ = JetKernel.zero D.shell.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize, JetKernel.zero]
  have htree (j : ℕ) : ∀ i, canonicalReferenceTreeOrder G j i = 0 → K j i = JetKernel.zero D.shell.p := by
    induction j with
    | zero =>
      intro _ _
      simpa only [K, canonicalReferenceIrrelevantFamily, jetKernelTreeSampledPositiveFamily] using
        trim_zero_reference D.shell.p D.shell 0
    | succ j ih =>
      rintro (i | (⟨b,i⟩ | i)) hi
      · change (K j i).normalize (H.normalization j) = _
        rw [ih i hi, hnormalize]
      · change JetKernelOneStepCanonicalSelfIndex at b
        change ((JetKernel.oneStepCanonicalSelf (g j) b (K j i)).normalize
          (H.normalization j)).trim D.shell (j+1) = _
        rw [ih i hi, canonicalSelf_zero_reference, hnormalize, trim_zero_reference]
      · change (∑ l, d j (i.2.2 l)) = 0 at hi
        have hv : d j (i.2.2 0) = 0 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ => Nat.zero_le _)).mp hi 0 (Finset.mem_univ _)
        change (jetKernelTreeBranchingTerm G j (V j) (H.normalization j) i).trim D.shell (j+1) = _
        rw [canonicalBranch_zero_reference g j (V j) _ i (hinput j ih _ hv), trim_zero_reference]
  rintro (i | (⟨b,i⟩ | i)) hi
  · exact hinput J (htree J) i hi
  · change JetKernelOneStepCanonicalSelfIndex at b
    change (JetKernel.oneStepCanonicalSelf (g J) b (V J i)).normalize 1 = _
    rw [hinput J (htree J) i hi, canonicalSelf_zero_reference, hnormalize]
  · change (∑ l, d J (i.2.2 l)) = 0 at hi
    have hv : d J (i.2.2 0) = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Nat.zero_le _)).mp hi 0 (Finset.mem_univ _)
    exact canonicalBranch_zero_reference g J (V J) 1 i (hinput J (htree J) _ hv)

private theorem canonical_reference_shell_and_trim (D : AdaptedInfraredCutoffData) :
    ∃ C : JetFlowConstants,
      (∀ (z : ℕ → ℝ) (j : ℕ), z 0 = 0 → (∀ h ≤ j, |z h| ≤ C.ε₀) →
        ∀ h ≤ j, Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing D z h)
          C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) ∧
      (letI : JetSamplingKernel := jetF54SamplingKernel D
       ∀ h (K : JetKernel D.shell.p),
        (K.trim D.shell (h+1)).normAt C.κ C.ρ (infraredScale D.shell h/2) ≤
          ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D.shell h)) := by
  let : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨b, k, c₁, cΓ, hb, hk, h₁, hΓ, hshell⟩ := criticalCausalShells_sourceRGShellBounds D
  obtain ⟨cS, c, hcS, hc, HT⟩ := JetKernel.trim_normAt_le
  have hcSpos : 0 < cS := zero_lt_one.trans_le hcS
  let κ := min k c
  have hκ : 0 < κ := lt_min hk hc
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ := HT κ hκ (min_le_right _ _)
  let cR := 6 * cS * max M₁ M₂
  have hcR : 0 < cR := by
    have hM : 0 < max M₁ M₂ := zero_lt_one.trans_le (hM₁.trans (le_max_left _ _))
    exact mul_pos (mul_pos (by norm_num) hcSpos) hM
  obtain ⟨ρ, hρ, hgram, hself⟩ := jetFlow_choose_degree cR cΓ
  obtain ⟨C,hCκ,_,hCR,hC₁,hCΓ,hCρ,_,hCb⟩ :=
    jetFlow_choose_constants κ cS cR c₁ cΓ ρ 1 b hκ hcSpos hcR
      h₁ hΓ hρ one_pos hb hgram hself
  refine ⟨C, ?_, ?_⟩
  · intro z j hz₀ hz h hh
    have hs := hshell z (criticalCumulativeNormalization z) hz₀ rfl (fun _ => rfl)
      true j (fun i hi => (hz i hi).trans hCb) h hh
    obtain ⟨S⟩ := hs.1.2
    rw [hC₁, hCΓ, hCκ]
    exact referencePlanar_shellControl_mono S hκ.le (min_le_left _ _)
  · intro h K
    simpa only [hCκ, hCR, cR, infraredScale_succ] using
      htrim D.shell h (jetF54SamplingKernel_valid D (h + 1)) C.ρ D.shell.p K

private theorem canonical_reference_zero_input [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (D : InfraredShellData) (C : JetFlowConstants) :
    ((JetKernel.zero p).trim D 0).normAt C.κ C.ρ (infraredScale D 0) ≤
      ENNReal.ofReal (3*C.cS*0) := by
  rw [trim_zero_reference p D 0, JetKernel.zero_normAt]
  exact zero_le

private theorem canonical_reference_tree_mass_of_bounds [JetSamplingKernel] (D : AdaptedInfraredCutoffData)
    (C : JetFlowConstants) (hvalid : ∀ h, JetSamplingKernel.Valid D.shell (h+1))
    (hshell : ∀ (z : ℕ → ℝ) (j : ℕ), z 0 = 0 → (∀ h ≤ j, |z h| ≤ C.ε₀) →
        ∀ h ≤ j, Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing D z h)
          C.κ (infraredScale D.shell h) C.c₁ C.cΓ))
    (htrim : ∀ h (K : JetKernel D.shell.p),
        (K.trim D.shell (h+1)).normAt C.κ C.ρ (infraredScale D.shell h/2) ≤
          ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D.shell h)) :
    ∃ (a : ℝ), 0 < a ∧ a ≤ 1/96 ∧
      ∀ (t : ℝ) (z : ℕ → ℝ) (j : ℕ), |t| ≤ a → z 0 = 0 → (∀ k ≤ j, |z k| ≤ a) →
      let g := criticalCanonicalReferencePairing D z
      let G := jetKernelCanonicalIntegration g
      let H := criticalCanonicalReadoutHistory (fun _ => t) z j
      let s := infraredScale D.shell j
      let K := canonicalReferenceIrrelevantFamily g D.shell H (JetKernel.zero D.shell.p) j
      let y := jetKernelTreePreabsorptionMajorant C a 0 j
      Nonempty (JetKernelTreeShellControl (g j) C.κ s C.c₁ C.cΓ) ∧
      ((2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1) ∧
      JetKernel.tsum K = G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) j ∧
      (∑' i, (K i).normAt C.κ C.ρ s) ≤ ENNReal.ofReal y ∧
      (C.c₁ / C.cΓ) * (C.CLoc*a + y) ≤ 1 := by
  obtain ⟨a,ha,haC,hbranch⟩ := jetKernelTreeScalarMajorant_branching_smallness C
  have hsmall (h : ℕ) :
      (C.c₁/C.cΓ) * (C.CLoc*a + jetKernelTreePreabsorptionMajorant C a 0 h) ≤ 1 := by
    have hm := jetKernelTreeUnabsorbedMajorant_le_majorant C a 0 le_rfl h
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl (C.CLoc*a)) hm)
      (div_nonneg C.c₁_pos.le C.cΓ_pos.le)).trans (hbranch a 0 le_rfl ha.le le_rfl h)
  have ha96 : a ≤ 1/96 := haC.trans (C.epsilon_le.trans (min_le_left _ _))
  refine ⟨a, ha, ha96, ?_⟩
  intro t z j ht hz₀ hz g G H s K y
  have hS := hshell z j hz₀ (fun h hh => (hz h hh).trans haC)
  classical
  let S (h : ℕ) (hh : h ≤ j) := (hS h hh).some
  have hnorm (h : ℕ) (hh : h ≤ j) : ‖H.normalization h - 1‖ ≤ a := by
    by_cases hlt : h < j
    · simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory, hlt,
        Complex.norm_real, Real.norm_eq_abs] using hz (h+1) (Nat.succ_le_of_lt hlt)
    · simpa [H, criticalCanonicalReadoutHistory, hlt] using ha.le
  have hreserve (h : ℕ) (hh : h ≤ j) :
      (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    linarith only [jetSharp_normalization_reserve _ ((hnorm h hh).trans ha96), C.gram_reserve]
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hcR : 0 ≤ C.cR := by
    dsimp [JetFlowConstants.cR]
    positivity [C.cS_pos, C.mom₁_pos]
  let V₀ := JetKernel.zero D.shell.p
  let K₀ := fun _ : Unit => V₀.trim D.shell 0
  have hi : (∑' u, (K₀ u).normAt C.κ C.ρ (infraredScale D.shell 0)) ≤
      ENNReal.ofReal (3*C.cS*0) := by
    rw [tsum_fintype, Fintype.sum_unique]
    exact canonical_reference_zero_input D.shell C
  have hI u : (K₀ u).IsIrrelevant := V₀.trim_isIrrelevant _ _
  have hloc (h : ℕ) (_ : h ≤ j) : ((H.localCoefficients h).magnitude : ℝ) ≤ a := by
    apply JetLocalCoefficients.magnitude_le_of_coefficients_le _ _ ha.le
    · intro w
      simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory] using ha.le
    · intro w d
      simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory] using ha.le
    · simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory,
        Complex.norm_real, Real.norm_eq_abs] using ht
  have hmass := jetKernelTreeSampledPositiveFamily_sum_normAt_le_preabsorption_of_trimBound
    C G D.shell H K₀ hI j a 0 le_rfl ha.le haC hi
    (fun h hh => (S h hh).oneStepEstimate C.ρ a (H.normalization h) hρ ha96)
    hnorm hreserve (fun h _ => htrim h) hloc (fun h _ => hsmall h)
  have heq (h : ℕ) (hh : h ≤ j+1) :
      JetKernel.tsum (jetKernelTreeSampledPositiveFamily G D.shell H K₀ h) =
        G.irrelevantFlow D.shell H V₀ h := by
    induction h with
    | zero =>
      apply JetKernel.ext_value
      funext n b x
      change (∑' _ : Unit, (V₀.trim D.shell 0).value n b x) = _
      rw [tsum_fintype, Fintype.sum_unique]
      rfl
    | succ h ih =>
      have hj : h ≤ j := by omega
      let F := jetKernelTreeSampledPositiveFamily G D.shell H K₀ h
      have hu w : ‖(H.localCoefficients h).nu w‖ ≤ a := by
        simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory] using ha.le
      have hv w d : ‖(H.localCoefficients h).slope w d‖ ≤ a := by
        simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory] using ha.le
      have hq : ‖(H.localCoefficients h).quartic‖ ≤ a := by
        simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory,
          Complex.norm_real, Real.norm_eq_abs] using ht
      have hstep := jetKernelTreeSampledPositiveStepTerm_tsum_eq_of_trimBound
        g D.shell h C.κ C.ρ (infraredScale D.shell h) C.c₁ C.cΓ a C.cR
        (jetKernelTreePreabsorptionMajorant C a 0 h) (H.localCoefficients h)
        (H.normalization h) (S h hj) C.κ_pos hρ ha.le ha96 hcR (hnorm h hj)
        (hreserve h hj) (hvalid h) (htrim h) F
        (jetKernelTreeSampledPositiveFamily_isIrrelevant G D.shell H K₀ hI h)
        (jetKernelTreePreabsorptionMajorant_nonneg C a 0 le_rfl h) (hmass h (by omega))
        hu hv hq (hsmall h)
      change JetKernel.tsum (jetKernelTreeSampledPositiveStepTerm G D.shell h F
        (infraredScale D.shell h) (H.localCoefficients h) (H.normalization h)) = _
      rw [hstep, ih (by omega)]
      rfl
  have hterminal : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    simpa [H, criticalCanonicalReadoutHistory] using hreserve j le_rfl
  exact ⟨⟨S j le_rfl⟩,hterminal,heq j j.le_succ,hmass j j.le_succ,hsmall j⟩

/-- The canonical constant-quartic readout has its signed expansion in total
coupling order, uniformly for small prescribed scalar prefixes starting at zero.
The coefficients use the given absorbed ratios at unit endpoint activity. -/
theorem criticalCanonicalReferenceUnrescaled_readout_hasSum_orderSeries
    (D : AdaptedInfraredCutoffData) :
    ∃ a : ℝ, 0 < a ∧ ∀ (t : ℝ) (z : ℕ → ℝ) (j : ℕ),
    |t| ≤ a → z 0 = 0 → (∀ k ≤ j, |z k| ≤ a) →
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H u := criticalCanonicalReadoutHistory (fun _ => u) z j
    let s := infraredScale D.shell j
    let K u := canonicalReferenceIrrelevantFamily g D.shell (H u) (JetKernel.zero D.shell.p) j
    let V u := jetKernelTreeInputFamily s ((H u).localCoefficients j) (K u)
    let T u := Sum.elim (V u) (jetKernelTreeContractedRootTerm G j (V u) 1)
    HasSum (fun n : ℕ => (t : ℂ)^n •
      ∑' i : {i // canonicalReferenceRootOrder G j i = n},
        jetFlowLocalEncode ((T 1 i.val).localReadout (s/2)))
      (jetFlowLocalEncode
        ((criticalCanonicalReferenceUnrescaled D (fun _ => t) z j).localReadout (s/2))) := by
  obtain ⟨C,hshell,htrim⟩ := canonical_reference_shell_and_trim D
  obtain ⟨a,ha,ha96,hm⟩ :=
    @canonical_reference_tree_mass_of_bounds (jetF54SamplingKernel D) D C (fun h => jetF54SamplingKernel_valid D (h+1)) hshell htrim
  refine ⟨a,ha,?_⟩
  intro t z j ht hz₀ hz
  obtain ⟨⟨S⟩,hreserve,heq,hmass,hsmall⟩ := hm t z j ht hz₀ hz
  exact criticalCanonicalReferenceUnrescaled_readout_eq_orderSeries_of_childMass D t z j
    C.κ_pos C.rho_ge_one ht ha96 (jetKernelTreePreabsorptionMajorant_nonneg C a 0 le_rfl j)
    S hreserve heq hmass hsmall

end TiltedIsing.Impl.Reference
