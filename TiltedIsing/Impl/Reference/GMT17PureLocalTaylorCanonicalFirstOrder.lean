-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalNormalReadout
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalLeafTransport
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderReadoutLimit
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalNormalReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalOnsiteCovariance
import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import TiltedIsing.Impl.RG.RenormalizedTreeFields
import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierSlices
import Mathlib.Tactic

/-! # The one-endpoint term of the canonical reference readout

The constant-quartic histories in manuscript Lemma 5.23 [`lem:reference-localization-comparison`] have just one
nonzero type of prescribed endpoint at first coupling order. Its
contracted one-vertex contribution vanishes by oddness of the shell.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters MeasureTheory

namespace GMT20Parameters

/-- The indicated GMT jet component in the project local chart. -/
@[expose] noncomputable def adaptedOrderComponent (D : AdaptedInfraredCutoffData)
    (s : ℝ) (i : LocalValuesComponent) : JetFlowLocalVector →L[ℂ] ℂ where
  toFun x := i.get (localValuesInAdaptedChart D s (jetFlowLocalDecode x))
  map_add' x y := by
    cases i <;> simp [LocalValuesComponent.get, localValuesInAdaptedChart, jetFlowLocalDecode,
      Pi.add_apply] <;> ring
  map_smul' c x := by
    cases i <;> simp [LocalValuesComponent.get, localValuesInAdaptedChart, jetFlowLocalDecode,
      Pi.smul_apply, smul_eq_mul] <;> ring
  cont := by
    cases i <;> simp only [LocalValuesComponent.get, localValuesInAdaptedChart, jetFlowLocalDecode] <;> fun_prop

end GMT20Parameters

private theorem reference_valuePair_at_same_site (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) (a b : Fin 4) (x : ℤ × ℤ) :
    (criticalCanonicalReferencePairing D z j).value
      ((a, JetMultiIndex.zero), x) ((b, JetMultiIndex.zero), x) = 0 := by
  unfold criticalCanonicalReferencePairing sourceRGShellPairing
  change jetKernelOneStepShellPairing _ _ _ = _
  unfold jetKernelOneStepShellPairing
  split_ifs <;> try rfl
  rw [sub_self]
  let g := criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) true)
    z (criticalCumulativeNormalization z) true j (infraredLabelFlavor a)
  have hodd (q : ℝ × ℝ) : g (-q) = -g q := by
    dsimp only [g]
    rw [criticalCanonicalShell_eq_gmt20AbsorbedShell D z _ hz rfl,
      criticalCanonicalShell_eq_gmt20AbsorbedShell D z _ hz rfl, map_neg]
    change _ * ((gmt20MatchingParameters D).shellMultiplier (gmt20MatchingRadius D)
      j (z j : ℂ) _ (-(D.A q))) =
      -(_ * ((gmt20MatchingParameters D).shellMultiplier (gmt20MatchingRadius D)
        j (z j : ℂ) _ (D.A q)))
    rw [shellMultiplier_neg, mul_neg]
  have h0 : (∫ q : ℂ, jetShellInverseDensity 1 g q) = 0 := by
    let f := jetShellInverseDensity 1 g
    have hf (q : ℂ) : f (-q) = -f q := by
      change _ * g (-((q.re, q.im) : ℝ × ℝ)) = -(_ * g (q.re, q.im))
      rw [hodd, mul_neg]
    have he := integral_neg_eq_self f volume
    simp only [hf, integral_neg] at he
    change (∫ q : ℂ, f q) = 0
    linear_combination -he / 2
  simpa [g, jetShellMultiplierJets, jetShellPhase, jetShellSite, jetLegMultiplier_zero] using h0

private theorem reference_localQuartic_value_support (p : Fin 2 → ℝ × ℝ)
    (c : ℂ) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : (jetLocalQuartic p c).value n a x ≠ 0) :
    (∀ i l, x i = x l) ∧ ∀ i, (a i).2 = JetMultiIndex.zero := by
  refine ⟨?_,?_⟩
  · by_contra H
    exact h (jetLocalQuartic_isOnsite p c n a x (by simpa only [not_forall] using H))
  · obtain ⟨hn, π, hπ⟩ := JetKernel.onsite_nonzero_word p 4 (by decide) (by decide)
      jetQuarticWord jetQuarticWord_balanced (jetQuarticWord_momentum p) c n a x h
    subst n
    intro i
    have hi := congrArg (fun f : Fin 4 → JetLeg => (f (π.symm i)).2) hπ
    simpa [jetQuarticWord, Function.comp_def] using hi

private theorem reference_cumulant_zero_of_covariance_zero
    {q n : ℕ} (hq : 0 < q) (a : GaussianOccurrenceFamily (Fin 1) (q+q+n))
    (heven : ∀ i, Even (a.words i).length) :
    renormalizedVertexCumulant a (0 : Matrix (Fin q) (Fin q) ℂ) = 0 := by
  have : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  unfold renormalizedVertexCumulant
  rw [a.physical_cumulant _ _ _ _ heven]
  have hmatrix (P : Setoid (Fin 1)) (b w : Fin q → Fin 1) :
      gaussianReplicaMatrix P b w (0 : Matrix (Fin q) (Fin q) ℂ) = 0 := by
    ext l m
    simp [gaussianReplicaMatrix]
  have hz : (0 : Matrix (Fin q) (Fin q) ℂ).submatrix id id = 0 := by
    ext l m
    rfl
  simp only [hz, gaussianReplicaConnectedMoment, hmatrix, Matrix.det_zero,
    smul_zero, Finset.sum_const_zero, mul_zero, zero_smul, map_zero]

private theorem reference_self_quartic_eq_zero (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) (i : JetKernelOneStepCanonicalSelfIndex) (c : ℂ) :
    JetKernel.oneStepCanonicalSelf (criticalCanonicalReferencePairing D z j) i
      (jetLocalQuartic D.shell.p c) = JetKernel.zero D.shell.p := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : n = i.datum.external
  · subst n
    let d := i.datum
    let g := criticalCanonicalReferencePairing D z j
    let K := jetKernelOneStepMaskedInput d.family d.mask (fun _ => jetLocalQuartic D.shell.p c)
    have hcontract (α : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) :
        jetKernelOneStepContraction d.family g.value K α y = 0 := by
      unfold jetKernelOneStepContraction
      rw [← tsum_zero (β := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) (α := ℂ)]
      apply tsum_congr
      intro u
      let Y := jetKernelOneStepOccurrences u α y
      let β l := (Y ((d.family.words 0).get l)).1
      let X l := (Y ((d.family.words 0).get l)).2
      change (∏ l, K l (fun m => (Y ((d.family.words l).get m)).1)
        (fun m => (Y ((d.family.words l).get m)).2)) * _ = 0
      rw [Fin.prod_univ_one]
      change K 0 β X * _ = 0
      by_cases hK : K 0 β X = 0
      · simp [hK]
      have hQ : (jetLocalQuartic D.shell.p c).value (d.family.words 0).length β X ≠ 0 := by
        intro he
        exact hK (by simp [K, jetKernelOneStepMaskedInput, he])
      obtain ⟨hsite,hjet⟩ := reference_localQuartic_value_support _ _ _ _ _ hQ
      have hget l : ∃ k, (d.family.words 0).get k = l := by
        obtain ⟨⟨v,k⟩,hk⟩ := d.family.word_slots_bijective.surjective l
        have hv : v = 0 := Subsingleton.elim _ _
        subst v
        exact ⟨k,hk⟩
      have hY₁ l m : (Y l).2 = (Y m).2 := by
        obtain ⟨k,rfl⟩ := hget l
        obtain ⟨l,rfl⟩ := hget m
        exact hsite k l
      have hY₂ l : (Y l).1.2 = JetMultiIndex.zero := by
        obtain ⟨k,rfl⟩ := hget l
        exact hjet k
      have hzero : jetKernelOneStepCovariance g.value u = 0 := by
        ext l m
        let r := Fin.castAdd d.external (Fin.castAdd d.pairs l)
        let s := Fin.castAdd d.external (Fin.natAdd d.pairs m)
        have hr : Y r = u (Fin.castAdd d.pairs l) := Fin.append_left _ _ _
        have hs : Y s = u (Fin.natAdd d.pairs m) := Fin.append_left _ _ _
        change g.value (u (Fin.castAdd d.pairs l)) (u (Fin.natAdd d.pairs m)) = 0
        rw [← hr, ← hs]
        cases hYL : Y r with
        | mk pa xa =>
          cases pa with
          | mk la ja =>
            cases hYR : Y s with
            | mk pb xb =>
              cases pb with
              | mk lb jb =>
                  have he := hY₁ r s
                  have ha := hY₂ r
                  have hb := hY₂ s
                  simp only [hYL,hYR] at he ha hb
                  subst xb
                  subst ja
                  subst jb
                  exact reference_valuePair_at_same_site D z hz j la lb xa
      rw [hzero, reference_cumulant_zero_of_covariance_zero (by exact i.pairs_pos) _
        (fun l => (d.length l).symm ▸ d.even l), mul_zero]
    change (JetKernel.oneStepColorContraction g 1 d _).value _ a x = 0
    rw [JetKernel.oneStepColorContraction_value]
    change jetKernelOneStepAlternatingContraction d.family g.value K a x = 0
    have hnormalized : jetKernelOneStepNormalizedContraction d.family g.value K =
        fun _ _ => 0 := by
      funext α y
      unfold jetKernelOneStepNormalizedContraction
      exact mul_eq_zero_of_right _ (hcontract α y)
    rw [jetKernelOneStepAlternatingContraction, hnormalized]
    simp [jetKernelOneStepAlternating]
  · exact jetCanonicalSelf_value_eq_zero_of_ne _ _ _ _ _ _ hn

private theorem reference_branch_eq_zero_of_order_le_one [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ)
    {I : Type*} (X : I → JetKernel p) (ζ : ℂ) (order : I → ℕ)
    (hX : ∀ i, order i = 0 → X i = JetKernel.zero p)
    (d : JetKernelTreeBranchingIndex (jetKernelCanonicalIntegration g) j I)
    (hd : (∑ l, order (d.2.2 l)) ≤ 1) :
    jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration g) j X ζ d = JetKernel.zero p := by
  obtain ⟨r,a,b⟩ := d
  have h : ∃ l : Fin (r+2), order (b l) = 0 := by
    by_contra! h
    have hsum : (r+2 : ℕ) ≤ ∑ l : Fin (r+2), order (b l) := by
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (g := fun l : Fin (r+2) => order (b l))
        (f := fun _ => (1 : ℕ)) (fun l _ => Nat.one_le_iff_ne_zero.mpr (h l))
    change (∑ l, order (b l)) ≤ 1 at hd
    omega
  obtain ⟨l,hl⟩ := h
  apply JetKernel.ext_value
  funext n a' x
  have hv := JetKernel.oneStepColorContraction_value_zero_of_input_zero (g j) a
    (fun i => X (b i)) l (fun m y u => by rw [hX _ hl]; rfl) n a' x
  simp [jetKernelTreeBranchingTerm, jetKernelCanonicalIntegration, JetKernel.normalize,
    JetKernel.smul, JetKernel.zero, hv]

private theorem referenceIrrelevantFamily_eq_zero_of_order_le_one
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (j : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H := criticalCanonicalReadoutHistory (fun _ => 1) z j
    let K' h := canonicalReferenceIrrelevantFamily g D.shell H (JetKernel.zero D.shell.p) h
    ∀ h k, canonicalReferenceTreeOrder G h k ≤ 1 → K' h k = JetKernel.zero D.shell.p := by
  intro g G H K'
  let : JetSamplingKernel := jetF54SamplingKernel D
  let V' h := jetKernelTreeInputFamily (infraredScale D.shell h) (H.localCoefficients h) (K' h)
  let d h : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit h → ℕ :=
    Sum.elim (fun _ => 1) (canonicalReferenceTreeOrder G h)
  have hnormalize (ζ : ℂ) : (JetKernel.zero D.shell.p).normalize ζ = JetKernel.zero D.shell.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize, JetKernel.zero]
  intro h
  induction h with
  | zero =>
    intro _ _
    change (JetKernel.zero D.shell.p).trim D.shell 0 = _
    exact trim_zero_reference D.shell.p D.shell 0
  | succ h ih =>
    rintro (k | (⟨b,k⟩ | k)) hk
    · change (K' h k).normalize (H.normalization h) = _
      rw [ih k hk, hnormalize]
    · change JetKernelOneStepCanonicalSelfIndex at b
      change ((JetKernel.oneStepCanonicalSelf (g h) b (K' h k)).normalize
        (H.normalization h)).trim D.shell (h+1) = _
      rw [ih k hk, canonicalSelf_zero_reference, hnormalize, trim_zero_reference]
    · change (∑ l, d h (k.2.2 l)) ≤ 1 at hk
      have hX : ∀ l, d h l = 0 → V' h l = JetKernel.zero D.shell.p := by
        rintro (l | l) hl
        · change (1 : ℕ) = 0 at hl
          omega
        · exact ih l (by change canonicalReferenceTreeOrder G h l = 0 at hl; omega)
      change (jetKernelTreeBranchingTerm G h (V' h) (H.normalization h) k).trim
        D.shell (h+1) = _
      rw [reference_branch_eq_zero_of_order_le_one g h (V' h) _ (d h) hX k hk,
        trim_zero_reference]

/-- At first coupling order the actual signed root sum consists
only of the uncontracted quartic endpoint. The adapted readout has the
same one-endpoint coefficient as the thermodynamic GMT mode limit. -/
theorem canonicalReferenceRootOrder_one_adapted
    (D : AdaptedInfraredCutoffData) (t : ℝ) (z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H := criticalCanonicalReadoutHistory (fun _ => 1) z j
    let s := infraredScale D.shell (j+1)
    let K := canonicalReferenceIrrelevantFamily g D.shell H (JetKernel.zero D.shell.p) j
    let V := jetKernelTreeInputFamily (infraredScale D.shell j) (H.localCoefficients j) K
    let T := Sum.elim V (jetKernelTreeContractedRootTerm G j V 1)
    let τ := |(LinearMap.det D.A.toLinearEquiv.toLinearMap)⁻¹| * t
    ∀ i : LocalValuesComponent,
      adaptedOrderComponent D s i ((t : ℂ) •
        ∑' k : {k // canonicalReferenceRootOrder G j k = 1},
          jetFlowLocalEncode ((T k.val).localReadout s)) = i.get ⟨0,0,(τ : ℂ)⟩ := by
  intro g G H s K V T τ i
  let : JetSamplingKernel := jetF54SamplingKernel D
  let d h : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit h → ℕ :=
    Sum.elim (fun _ => 1) (canonicalReferenceTreeOrder G h)
  have hnormalize (ζ : ℂ) : (JetKernel.zero D.shell.p).normalize ζ = JetKernel.zero D.shell.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize, JetKernel.zero]
  have htree (k : JetKernelTreePositiveIndex G Unit j)
      (hk : canonicalReferenceTreeOrder G j k ≤ 1) : K k = JetKernel.zero D.shell.p :=
    referenceIrrelevantFamily_eq_zero_of_order_le_one D z j j k hk
  let carry : (JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j) ⊕
      JetKernelTreeContractedRootIndex G j
        (JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j) :=
    .inl (.inl (.inr (.inr ())))
  have hcarry : canonicalReferenceRootOrder G j carry = 1 := rfl
  have hinput (k) (hk : d j k = 0) : V k = JetKernel.zero D.shell.p := by
    rcases k with k | k
    · change (1 : ℕ) = 0 at hk
      omega
    · exact htree k (by change canonicalReferenceTreeOrder G j k = 0 at hk; omega)
  have hzero (k) (hk : canonicalReferenceRootOrder G j k = 1) (hne : k ≠ carry) :
      T k = JetKernel.zero D.shell.p := by
    rcases k with (k | k) | (⟨b,k⟩ | k)
    · rcases k with w | (wa | ⟨⟩)
      · apply JetKernel.ext_value
        funext n a x
        change (jetLocalQuadratic D.shell.p w JetMultiIndex.zero
          ((infraredScale D.shell j : ℂ)*0)).value n a x = 0
        simp [jetLocalQuadratic, JetKernel.onsite]
      · apply JetKernel.ext_value
        funext n a x
        change (jetLocalQuadratic D.shell.p wa.1 (JetMultiIndex.unit wa.2)
          (Complex.I*0)).value n a x = 0
        simp [jetLocalQuadratic, JetKernel.onsite]
      · exact (hne rfl).elim
    · exact htree k hk.le
    · change JetKernelOneStepCanonicalSelfIndex at b
      change (JetKernel.oneStepCanonicalSelf (g j) b (V k)).normalize 1 = _
      rcases k with (w | (wa | ⟨⟩)) | k
      · have hv : V (.inl (.inl w)) = JetKernel.zero D.shell.p := by
          apply JetKernel.ext_value
          funext n a x
          change (jetLocalQuadratic D.shell.p w JetMultiIndex.zero
            ((infraredScale D.shell j : ℂ)*0)).value n a x = 0
          simp [jetLocalQuadratic, JetKernel.onsite]
        rw [hv, canonicalSelf_zero_reference, hnormalize]
      · have hv : V (.inl (.inr (.inl wa))) = JetKernel.zero D.shell.p := by
          apply JetKernel.ext_value
          funext n a x
          change (jetLocalQuadratic D.shell.p wa.1 (JetMultiIndex.unit wa.2)
            (Complex.I*0)).value n a x = 0
          simp [jetLocalQuadratic, JetKernel.onsite]
        rw [hv, canonicalSelf_zero_reference, hnormalize]
      · change (JetKernel.oneStepCanonicalSelf (g j) b
          (jetLocalQuartic D.shell.p 1)).normalize 1 = _
        rw [reference_self_quartic_eq_zero D z hz j b, hnormalize]
      · have hv : V (.inr k) = JetKernel.zero D.shell.p := htree k hk.le
        rw [hv, canonicalSelf_zero_reference, hnormalize]
    · change (∑ l, d j (k.2.2 l)) = 1 at hk
      exact reference_branch_eq_zero_of_order_le_one g j V 1 (d j) hinput k hk.le
  let e : {k // canonicalReferenceRootOrder G j k = 1} := ⟨carry,hcarry⟩
  classical
  rw [tsum_eq_single e]
  · have hlocal : jetLocalQuartic D.shell.p 1 = JetKernel.localize D.shell.p s ⟨0,0,1⟩ := by
      apply JetKernel.ext_value
      funext n a x
      simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
    change adaptedOrderComponent D s i ((t : ℂ) •
      jetFlowLocalEncode ((jetLocalQuartic D.shell.p 1).localReadout s)) = _
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    rw [hlocal, JetKernel.localReadout_localize _ _ hs.ne', map_smul]
    cases i <;> simp [adaptedOrderComponent, LocalValuesComponent.get, jetFlowLocalEncode,
      jetFlowLocalDecode, localValuesInAdaptedChart, τ, Complex.ofReal_mul, mul_comm]
  · intro k hk
    rw [hzero k.val k.property (fun he => hk (Subtype.ext he))]
    simp [jetFlowLocalEncode, JetKernel.localReadout, JetKernel.symbol, JetKernel.zero, Pi.zero_def]

/-- Every nonzero canonical branch at second coupling order has
exactly two children, and both are prescribed quartics. The other
terminal pieces at this order are the carry and self-contractions of
the two-endpoint irrelevant input. -/
theorem canonicalReferenceRootBranch_twoEndpoints_of_nonzero
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (j : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H := criticalCanonicalReadoutHistory (fun _ => 1) z j
    let K := canonicalReferenceIrrelevantFamily g D.shell H (JetKernel.zero D.shell.p) j
    let V := jetKernelTreeInputFamily (infraredScale D.shell j) (H.localCoefficients j) K
    ∀ b : JetKernelTreeBranchingIndex G j (JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j),
      canonicalReferenceRootOrder G j (.inr (.inr b)) = 2 →
      jetKernelTreeBranchingTerm G j V 1 b ≠ JetKernel.zero D.shell.p →
      b.1 = 0 ∧ ∀ l, b.2.2 l = .inl (.inr (.inr ())) := by
  intro g G H K V b hb hnonzero
  let d : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j → ℕ :=
    Sum.elim (fun _ => 1) (canonicalReferenceTreeOrder G j)
  obtain ⟨r,datum,children⟩ := b
  change (∑ l : Fin (r+2), d (children l)) = 2 at hb
  have hchild (l : Fin (r+2)) : V (children l) ≠ JetKernel.zero D.shell.p := by
    intro he
    apply hnonzero
    apply JetKernel.ext_value
    funext n a x
    have hv := JetKernel.oneStepColorContraction_value_zero_of_input_zero (g j) datum
      (V ∘ children) l (fun m y u => by change (V (children l)).value m y u = 0; rw [he]; rfl)
      n a x
    change (((JetKernel.oneStepColorContraction (g j) (r+2) datum (V ∘ children)).smul
      (((r+2).factorial : ℂ)⁻¹)).normalize 1).value n a x = 0
    simp [JetKernel.normalize, JetKernel.smul, hv]
  have hlocal (i : JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G Unit j)
      (hi : d i ≤ 1) (hne : V i ≠ JetKernel.zero D.shell.p) :
      i = .inl (.inr (.inr ())) := by
    rcases i with (w | (wa | ⟨⟩)) | i
    · exfalso
      apply hne
      apply JetKernel.ext_value
      funext n a x
      change (jetLocalQuadratic D.shell.p w JetMultiIndex.zero
        ((infraredScale D.shell j : ℂ)*0)).value n a x = 0
      simp [jetLocalQuadratic, JetKernel.onsite]
    · exfalso
      apply hne
      apply JetKernel.ext_value
      funext n a x
      change (jetLocalQuadratic D.shell.p wa.1 (JetMultiIndex.unit wa.2)
        (Complex.I*0)).value n a x = 0
      simp [jetLocalQuadratic, JetKernel.onsite]
    · rfl
    · exact (hne (referenceIrrelevantFamily_eq_zero_of_order_le_one D z j j i hi)).elim
  have hpos (l : Fin (r+2)) : 1 ≤ d (children l) := by
    by_contra! hlt
    have he := hlocal (children l) (by omega) (hchild l)
    rw [he] at hlt
    change 1 < 1 at hlt
    omega
  have hr : r = 0 := by
    have hsum : r+2 ≤ ∑ l : Fin (r+2), d (children l) := by
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin (r+2) => (1 : ℕ)) (g := fun l => d (children l))
        (fun l _ => hpos l)
    omega
  subst r
  refine ⟨rfl,fun l => hlocal _ ?_ (hchild l)⟩
  have hsum : d (children 0) + d (children 1) = 2 := by
    rw [Fin.sum_univ_two] at hb
    exact hb
  have h₀ := hpos 0
  have h₁ := hpos 1
  fin_cases l
  · change d (children 0) ≤ 1
    omega
  · change d (children 1) ≤ 1
    omega

end TiltedIsing.Impl.Reference
