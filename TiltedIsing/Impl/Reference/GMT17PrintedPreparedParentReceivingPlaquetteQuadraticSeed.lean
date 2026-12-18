-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryTrim
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticTest
public import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumClasses
import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import Mathlib.Tactic

/-! # The finite two-leg sector of the shell-one plaquette fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem quadraticStencil_zero (D : InfraredShellData) (l : ℕ) :
    preparedParentPrintedQuadraticStencil D l 0 0 = JetKernel.zero chartCellFermi := by
  unfold preparedParentPrintedQuadraticStencil preparedParentQuadraticRow
  apply JetKernel.ofRelative_eq_zero
  intro n a x
  rcases n with _ | _ | n <;> simp [preparedParentPrintedSineRow]

/-- Receiving preparation cannot create a two-leg coefficient from a
kernel with zero two-leg coefficient. The all-slow plaquette has this
property even when its quartic readout is nonzero. -/
theorem printedPreparedReceivingRepresentative_value_two_eq_zero
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) (hK : K.value 2 = 0) :
    (printedPreparedReceivingRepresentative D l K).value 2 = 0 := by
  let A := chartTwoStartUnitCandidate D
  let v := K.localReadout (infraredScale D l)
  have hnu : v.nu = 0 := by
    funext w
    simp [v, JetKernel.localReadout, JetKernel.symbol, hK]
  have hv : v.slope = 0 := by
    funext w a
    simp [v, JetKernel.localReadout, JetKernel.symbol, hK]
  have hE : (A.embed l ⟨v.nu, v.slope, 0⟩).value 2 = 0 := by
    funext a x
    rw [hnu, hv]
    simp [KernelChart.embed, show A.loc = .sine from rfl, JetKernel.add,
      JetKernel.smul, JetKernel.finSum, JetKernel.localize, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite]
  have hR : (A.rem l K).value 2 = 0 := by
    change (@JetKernel.trim chartCellSampler _
      (K.add ((A.embed l v).smul (-1))) D l).value 2 = 0
    apply trim_quadratic_zero_of_value_zero
    funext a x
    simp only [JetKernel.add, JetKernel.smul, hK, Pi.zero_apply, zero_add]
    rw [quadraticSineEmbed_value_two A rfl, congrFun (congrFun hE a) x]
    simp
  have hQ : (printedPreparedQuadraticCorrection D l K).value 2 = 0 := by
    unfold printedPreparedQuadraticCorrection
    split
    · rfl
    · apply trim_quadratic_zero_of_value_zero
      have hJ : preparedParentPrintedQuadraticStencil D l
          (fun w => (infraredScale D l : ℂ) * v.nu w) v.slope = JetKernel.zero chartCellFermi := by
        rw [hnu, hv]
        simp only [Pi.zero_apply, mul_zero]
        exact quadraticStencil_zero D l
      funext a x
      change (A.embed l ⟨v.nu, v.slope, 0⟩).value 2 a x +
        -1 * (preparedParentPrintedQuadraticStencil D l
          (fun w => (infraredScale D l : ℂ) * v.nu w) v.slope).value 2 a x = 0
      simp [hE, hJ, JetKernel.zero]
  have hM : (preparedParentInheritedQuarticMark D l K).value 2 = 0 :=
    trim_quadratic_zero_of_value_zero _ (carryKernel_quadratic_zero _ _) D l
  funext a x
  change (A.rem l K).value 2 a x + (preparedParentInheritedQuarticMark D l K).value 2 a x +
    (printedPreparedQuadraticCorrection D l K).value 2 a x = 0
  simp only [hR, hM, hQ, Pi.zero_apply, add_zero]

private theorem barePlaquette_self_value_two_eq_zero_of_not_one_pair
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ)
    (i : JetKernelOneStepCanonicalSelfIndex) (hi : ¬ (i.1 = 2 ∧ i.2.1.val = 0)) :
    (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a .plaquette)).value 2 = 0 := by
  let d := i.datum
  let K := printedPreparedBareTerm a .plaquette
  by_cases he : 2 = d.external
  swap
  · funext α x
    exact jetCanonicalSelf_value_eq_zero_of_ne g i K 2 α x he
  have hLength : (d.family.words 0).length = i.1 + 2 := d.length 0
  have hExt := d.external_eq
  simp only [Fin.sum_univ_one] at hExt
  change d.external = i.1 - i.2.1.val at hExt
  have hN : (d.family.words 0).length ≠ 4 := by
    intro h
    exact hi ⟨by omega, by omega⟩
  have hprod (v) : jetKernelOneStepInputProduct d.family
      (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) v = 0 := by
    rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
    unfold jetKernelOneStepMaskedInput
    split
    · exact barePlaquette_value_eq_zero_of_ne_four a _ hN _ _
    · rfl
  have hval (b : Fin d.external → JetLeg) (y : Fin d.external → Position) :
      (JetKernel.oneStepCanonicalSelf g i K).value d.external b y = 0 := by
    change (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value d.external b y = 0
    rw [JetKernel.oneStepColorContraction_value]
    simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
      jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hprod]
  funext α x
  change (JetKernel.oneStepCanonicalSelf g i K).value 2 α x = 0
  revert α x
  generalize hn : (2 : ℕ) = n
  rw [hn.symm.trans he]
  exact hval

/-- The canonical self addresses with four original occurrences and
two contracted occurrences. The count includes the actual colour mask
and original retained selection. -/
abbrev PrintedPreparedPlaquetteOnePair :=
  {i : JetKernelOneStepCanonicalSelfIndex // i.1 = 2 ∧ i.2.1.val = 0}

noncomputable instance printedPreparedPlaquetteOnePairFintype :
    Fintype PrintedPreparedPlaquetteOnePair := by
  classical
  let c : {c // c ∈ Finset.range (2 + 1)} := ⟨0, by decide⟩
  let f (x : Σ S : JetKernelOneStepSelections (fun _ : Fin 1 => 2 + 2) (fun _ => 2 - c.val),
      JetKernelOneStepColorFiber (fun _ => 2) (fun _ => 2 - c.val) S) :
      PrintedPreparedPlaquetteOnePair := ⟨⟨2, c, x⟩, rfl, rfl⟩
  apply Fintype.ofSurjective f
  rintro ⟨⟨n, k, x⟩, hn, hk⟩
  change n = 2 at hn
  subst n
  have hkc : k = c := Subtype.ext hk
  subst k
  exact ⟨x, rfl⟩

/-- The actual two-leg shell-one plaquette fibre is a finite sum on
precisely the one-pair self addresses. The next step compares this
sum, with the signed receiving subtraction still present, to the
printed prepared placement. -/
theorem printedPreparedShellOnePlaquetteFibre_quadratic_hasSum_onePair
    (D : InfraredShellData) (a z : ℝ) (q : Probe 1 2) :
    let S := printedPreparedShellOneSeed D a z
    let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
    HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
      (S.term i.val).lowForm 0 (preparedParentCellProbe D q))
      (∑ i : PrintedPreparedPlaquetteOnePair,
        (S.term (.inr (.inl (i.val, .plaquette)))).lowForm 0 (preparedParentCellProbe D q)) := by
  classical
  intro S τ
  let g : JetKernelOneStepPairingData chartCellFermi :=
    (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
  let V := printedPreparedBareTerm a .plaquette
  let ζ : ℂ := 1 + (z : ℂ)
  let F (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ}) :=
    (S.term i.val).lowForm 0 (preparedParentCellProbe D q)
  let f (i : PrintedPreparedPlaquetteOnePair) :
      {i : S.Ix // printedPreparedShellOneTree D a z i = τ} :=
    ⟨.inr (.inl (i.val, .plaquette)), rfl⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val h)))).1
  have hz (i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ})
      (hi : i ∉ Set.range f) : F i = 0 := by
    rcases i with ⟨u, htag⟩
    rcases u with e | ⟨j, e⟩ | ⟨n, d, es⟩
    · have he : e = .plaquette := congrArg (fun t : ShellTree 0 => t.2 0) htag
      subst e
      have h : (V.normalize ζ).value 2 = 0 := by
        funext α x
        simp [V, JetKernel.normalize, barePlaquette_value_eq_zero_of_ne_four a 2 (by decide)]
      change (printedPreparedReceivingRepresentative D 1 (V.normalize ζ)).lowForm 0 _ = 0
      simp [JetKernel.lowForm, printedPreparedReceivingRepresentative_value_two_eq_zero D 1 _ h]
    · have he : e = .plaquette := congrArg (fun t : ShellTree 0 => t.2 0) htag
      subst e
      have hj : ¬ (j.1 = 2 ∧ j.2.1.val = 0) := fun h =>
        hi ⟨⟨j, h⟩, Subtype.ext rfl⟩
      let K := JetKernel.oneStepCanonicalSelf g j V
      have hK : K.value 2 = 0 := barePlaquette_self_value_two_eq_zero_of_not_one_pair g a j hj
      have h : (K.normalize ζ).value 2 = 0 := by
        funext α x
        simp [JetKernel.normalize, hK]
      change (printedPreparedReceivingRepresentative D 1 (K.normalize ζ)).lowForm 0 _ = 0
      simp [JetKernel.lowForm, printedPreparedReceivingRepresentative_value_two_eq_zero D 1 _ h]
    · have he : n + 1 = 0 := congrArg Sigma.fst htag
      omega
  apply (hf.hasSum_iff hz).mp
  exact hasSum_fintype (F ∘ f)

open Classical

/-- For a single four-leg vertex and one fast pair, the sign from
putting the complete vertex in pair order cancels the same permutation
sign in the antisymmetric input. The original colour mask is pulled
back along that very occurrence permutation. -/
theorem printedPrepared_onePair_wickSign_mul_matching
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (v : Fin 4 → JetLeg × Position) :
    a.wickSign * jetWickMatchingTerm a g.value
      (jetKernelOneStepMaskedInput a mask (fun _ => K)) (1 : Equiv.Perm (Fin 1)) v =
      if mask 0 (fun j => (v ((a.words 0).get j)).1) then
        K.value 4 (fun i => (v i).1) (fun i => (v i).2) * g.value (v 0) (v 1)
      else 0 := by
  classical
  have hword : ((Finset.univ.sort (· ≤ ·)).map a.words).flatten = a.words 0 := by
    simp
  have hperm : (a.words 0).Perm (List.finRange 4) := hword ▸ a.partition
  let σ := gaussianOccurrencePermutation (a.words 0) hperm
  have hLen : (a.words 0).length = 4 := jetKernelOneStep_single_word_length a
  have hslot (i : Fin (a.words 0).length) : (a.words 0).get i = σ (Fin.cast hLen i) := by
    change _ = (a.words 0).get (Fin.cast hLen.symm (Fin.cast hLen i))
    simp
  have hpermEq (L : List (Fin 4)) (hL : L.Perm (List.finRange 4)) (h : L = a.words 0) :
      gaussianOccurrencePermutation L hL = σ := by
    subst L
    rfl
  have hwick : a.wickSign = (Equiv.Perm.sign σ : ℂ) := by
    rw [GaussianOccurrenceFamily.wickSign, hpermEq _ _ hword]
    simp [TiltedIsing.Impl.Grassmann.pairNormalization]
  have hconn : (diracWickContractionGraph a.blackVertex a.whiteVertex
      (1 : Equiv.Perm (Fin 1))).reachableSetoid = ⊤ := by
    ext u w
    cases Subsingleton.elim u w
    simp
  have hline : gaussianMomentCoefficient (jetKernelOneStepCovariance g.value
      (fun i => v (Fin.castAdd 2 i))) (1 : Equiv.Perm (Fin 1)) = g.value (v 0) (v 1) := by
    simp only [gaussianMomentCoefficient, Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
      Fin.prod_univ_one, one_mul]
    rfl
  have hcast {n : ℕ} (hn : n = 4) (b : Fin 4 → JetLeg) (x : Fin 4 → Position) :
      K.value n (b ∘ Fin.cast hn) (x ∘ Fin.cast hn) = K.value 4 b x := by
    subst n
    rfl
  let α (i : Fin 4) := (v i).1
  let x (i : Fin 4) := (v i).2
  have hvalue : K.value (a.words 0).length (fun j => (v ((a.words 0).get j)).1)
      (fun j => (v ((a.words 0).get j)).2) = (Equiv.Perm.sign σ : ℂ) * K.value 4 α x := by
    simp only [hslot]
    change K.value (a.words 0).length ((α ∘ σ) ∘ Fin.cast hLen)
      ((x ∘ σ) ∘ Fin.cast hLen) = _
    rw [hcast, K.antisymmetric]
  rw [hwick, jetWickMatchingTerm, ite_eq_left hconn, hline,
    jetKernelOneStepInputProduct, Fin.prod_univ_one]
  unfold jetKernelOneStepMaskedInput
  split_ifs
  · rw [hvalue]
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign σ).isUnit with h | h <;> simp [h, α, x]
  · simp

/-- On the seed's small bare interval the actual finite one-pair
fibre is the normalized raw packet sum minus the printed stencil
sum. Both sums use the identical one-pair addresses. -/
theorem printedPreparedShellOnePlaquetteFibre_quadratic_hasSum_raw_sub_stencil
    (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 → ∀ (q : Probe 1 2),
      let S := printedPreparedShellOneSeed D a z
      let O := printedPreparedTopOutput D a
      let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
      let t := infraredScale D 1
      let φ := preparedParentCellProbe D q
      let K (i : PrintedPreparedPlaquetteOnePair) :=
        (O.term (.inr (.inl (i.val, .plaquette)))).normalize (1 + (z : ℂ))
      let J (i : PrintedPreparedPlaquetteOnePair) :=
        preparedParentPrintedQuadraticStencil D 1
          (fun w => (t : ℂ) * ((K i).localReadout t).nu w) ((K i).localReadout t).slope
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm 0 φ)
        ((∑ i : PrintedPreparedPlaquetteOnePair, (K i).lowForm 0 φ) -
          ∑ i : PrintedPreparedPlaquetteOnePair, (J i).lowForm 0 φ) := by
  obtain ⟨κSeed, b, hκSeed, hb, hSeed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨κRec, hκRec, hRec⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  let κ := min κSeed κRec
  have hκ : 0 < κ := lt_min hκSeed hκRec
  obtain ⟨_, r, _, hr, hSeed⟩ := hSeed κ b hκ (min_le_left _ _) le_rfl
  obtain ⟨_, _, hRec⟩ := hRec κ hκ (min_le_right _ _)
  refine ⟨r, hr, ?_⟩
  intro a z ha hz q S O τ t φ K J
  have hFinite (i : PrintedPreparedPlaquetteOnePair) :
      (wickJoinedReweight (K i) κ (infraredScale D 0)).pretrimNorm κ b (infraredScale D 0) < ⊤ :=
    (hSeed a z ha hz).1 (.inr (.inl (i.val, .plaquette)))
  have hReceiver (i : PrintedPreparedPlaquetteOnePair) :
      (S.term (.inr (.inl (i.val, .plaquette)))).lowForm 0 φ =
        (K i).lowForm 0 φ - (J i).lowForm 0 φ :=
    (hRec b hb 0 (K i) (hFinite i)).2.2 φ (preparedParentCellProbe_summableFirst D le_rfl q)
  have h := printedPreparedShellOnePlaquetteFibre_quadratic_hasSum_onePair D a z q
  change HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
    (S.term i.val).lowForm 0 φ)
      (∑ i : PrintedPreparedPlaquetteOnePair, (S.term (.inr (.inl (i.val, .plaquette)))).lowForm 0 φ) at h
  rw [show (∑ i : PrintedPreparedPlaquetteOnePair, (S.term (.inr (.inl (i.val, .plaquette)))).lowForm 0 φ) =
      ∑ i : PrintedPreparedPlaquetteOnePair, ((K i).lowForm 0 φ - (J i).lowForm 0 φ) from
    Finset.sum_congr rfl fun i _ => hReceiver i, Finset.sum_sub_distrib] at h
  exact h

/-- One fixed colour mask on a two-leg, one-pair datum has the exact
coefficient 1/48 before the two external assignments are summed.
The pinned bound is the standard absolute majorant of the masked datum. -/
theorem printedPrepared_onePair_masked_lowForm_of_pinned
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (T : ℝ) (hT : 0 < T) (hCov : ∀ x y, ‖g.value x y‖ ≤ T ^ 2)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst)
    (hpin : Summable (fun v : {v : Fin 4 → JetLeg × Position // (v 2).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask (fun _ => K))
        T (fun _ _ => 1) v.val)) :
    let row (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :=
      (if mask 0 (fun j => (v ((a.words 0).get j)).1) then
        K.value 4 (fun i => (v i).1) (fun i => (v i).2) * g.value (v 0) (v 1) else 0) *
        (φ.jetValue (π 0) (v 2).1 (v 2).2 * φ.jetValue (π 1) (v 3).1 (v 3).2)
    (JetKernel.oneStepMaskedContraction g a (by decide)
      (fun i => by rw [Fin.eq_zero i, jetKernelOneStep_single_word_length a]; decide)
      mask (fun _ => K)).lowForm 0 φ =
      (1 / 48 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) * ∑' v, row π v := by
  intro row
  have heven (i : Fin 1) : Even (a.words i).length := by
    rw [Fin.eq_zero i, jetKernelOneStep_single_word_length a]
    decide
  have h := jetWick_output_wick_sum (show 2 = 0 + 2 by rfl)
    a (by decide) heven g mask (fun _ => K) T hT hCov φ hφ hpin
  have hnorm : jetKernelOneStepDatumNormalization a = (1 / 12 : ℂ) := by
    simp only [jetKernelOneStepDatumNormalization, Fin.prod_univ_one,
      jetKernelOneStep_single_word_length a]
    norm_num [Nat.factorial_succ]
  let F (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :=
    jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask (fun _ => K))
      (1 : Equiv.Perm (Fin 1)) v *
      ∏ j : Fin 2, φ.jetValue (π j) (v (Fin.natAdd 2 j)).1 (v (Fin.natAdd 2 j)).2
  have hRow (π : Equiv.Perm (Fin 2)) (v : Fin 4 → JetLeg × Position) :
      a.wickSign * F π v = row π v := by
    rw [show a.wickSign * F π v = (a.wickSign * jetWickMatchingTerm a g.value
        (jetKernelOneStepMaskedInput a mask (fun _ => K)) (1 : Equiv.Perm (Fin 1)) v) *
        ∏ j : Fin 2, φ.jetValue (π j) (v (Fin.natAdd 2 j)).1 (v (Fin.natAdd 2 j)).2
      from (mul_assoc _ _ _).symm, printedPrepared_onePair_wickSign_mul_matching,
      Fin.prod_univ_two]
    rfl
  have hSum (π : Equiv.Perm (Fin 2)) : a.wickSign * (∑' v, F π v) = ∑' v, row π v := by
    rw [← tsum_mul_left]
    exact tsum_congr (hRow π)
  simp only [Fin.cast_eq_self, hnorm, Nat.factorial_succ, Nat.factorial_zero] at h
  rw [h]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  letI oneMatching : Unique (Equiv.Perm (Fin 1)) :=
    ⟨⟨1⟩, fun _ => Subsingleton.elim _ _⟩
  rw [Fintype.sum_unique]
  change ((((2 : ℕ) : ℂ))⁻¹ *
    ((Equiv.Perm.sign π : ℂ) * (((((2 : ℕ) : ℂ))⁻¹ * (1 / 12) * a.wickSign) *
      ∑' v, F π v))) = _
  rw [← hSum]
  ring

/-- The masked Wick formula uses an absolutely summable one-pair
spatial row on every retained colour mask of the actual top plaquette.
The positive envelope comes from the product-top Gram and line bounds
and finite rooted support of this bare endpoint. -/
theorem printedPreparedTopPlaquette_pinnedMajorant (D : InfraredShellData) (a : ℝ) :
    let g : JetKernelOneStepPairingData chartCellFermi :=
      (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let K := printedPreparedBareTerm a .plaquette
    ∃ T : ℝ, 0 < T ∧ (∀ x y, ‖g.value x y‖ ≤ T ^ 2) ∧
      ∀ i : PrintedPreparedPlaquetteOnePair,
        let d := i.val.datum
        Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position //
          (v (Fin.natAdd (d.pairs + d.pairs) ⟨0, by
            have hd := d.nonconstant
            change 2 ≤ d.external at hd
            omega⟩)).2 = 0} =>
          jetKernelOneStepCompleteMajorant d.family g.value
            (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) T (fun _ _ => 1) v.val) := by
  intro g K
  obtain ⟨κ, c₁, cΓ, _, _, _, hG⟩ := chartTwoStartUnit_productTopShellControl D
  obtain ⟨G⟩ := hG 0
  letI gramNormedGroup := G.normedGroup
  letI gramInnerSpace := G.innerSpace
  let s := infraredScale D 0
  let A (l : JetLeg) := Real.sqrt (cΓ * s) * s ^ l.2.order
  have hA (l : JetLeg) : 0 ≤ A l :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg G.scale_pos.le _)
  let T := 1 + ∑ l, A l
  have hT : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun l _ => hA l)
  have hAT (l : JetLeg) : A l ≤ T :=
    (Finset.single_le_sum (f := A) (fun l _ => hA l) (Finset.mem_univ l)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hC (x y : JetLeg × Position) : ‖g.value x y‖ ≤ T ^ 2 := by
    change ‖((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value x y‖ ≤ T ^ 2
    rw [G.gram, sq]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul ((G.left_bound x).trans (hAT x.1))
        ((G.right_bound y).trans (hAT y.1)) (norm_nonneg _) hT.le)
  refine ⟨T, hT, hC, fun i => ?_⟩
  have hK : K.FiniteAt κ 1 s := by
    have H := barePlaquette_normalized_finiteAt a 0 κ 1 s
    have hn : K.normalize (1 + ((0 : ℝ) : ℂ)) = K := by
      apply JetKernel.ext_value
      funext n l x
      simp [JetKernel.normalize]
    change (K.normalize (1 + ((0 : ℝ) : ℂ))).FiniteAt κ 1 s at H
    rw [hn] at H
    exact H
  exact jetWickPhysical_pinned_majorant_summable i.val.datum g G.left G.right κ 1 s
    c₁ cΓ T zero_lt_one G.kappa_nonneg G.scale_pos G.line_pos.le G.gram_pos
    hT.le G.gram G.left_bound G.right_bound G.line_summable G.line_bound
    (fun _ => K) (fun _ => hK)

private theorem plaquetteOnePair_degrees (i : PrintedPreparedPlaquetteOnePair) :
    i.val.datum.pairs = 1 ∧ i.val.datum.external = 2 := by
  let d := i.val.datum
  have he := d.external_eq
  simp only [Fin.sum_univ_one] at he
  change d.external = i.val.1 - i.val.2.1.val at he
  have ht := jetKernelOneStep_single_word_length d.family
  rw [d.length 0] at ht
  change i.val.1 + 2 = d.pairs + d.pairs + d.external at ht
  have hdeg : i.val.1 = 2 := i.property.1
  have hcount : i.val.2.1.val = 0 := i.property.2
  have hExternal : d.external = 2 := by
    calc
      _ = i.val.1 - i.val.2.1.val := he
      _ = i.val.1 := by rw [hcount, Nat.sub_zero]
      _ = 2 := hdeg
  change d.pairs = 1 ∧ d.external = 2
  exact ⟨by omega, hExternal⟩

private theorem onePair_masked_lowForm_of_pinned_cast
    (g : JetKernelOneStepPairingData chartCellFermi) (K : JetKernel chartCellFermi)
    {p n : ℕ} (hp : p = 1) (hn : n = 2) (h4 : p + p + n = 4)
    (a : GaussianOccurrenceFamily (Fin 1) (p + p + n))
    (hNonconstant : 2 ≤ n) (hEven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (T : ℝ) (hT : 0 < T) (hCov : ∀ x y, ‖g.value x y‖ ≤ T ^ 2)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst)
    (hPin : Summable (fun v : {v : Fin (p + p + n) → JetLeg × Position //
        (v (Fin.cast h4.symm 2)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g.value (jetKernelOneStepMaskedInput a mask (fun _ => K))
        T (fun _ _ => 1) v.val)) :
    let row (π : Equiv.Perm (Fin 2)) (v : Fin (p + p + n) → JetLeg × Position) :=
      let u (j : Fin 4) := v (Fin.cast h4.symm j)
      (if mask 0 (fun j => (v ((a.words 0).get j)).1) then
        K.value 4 (fun i => (u i).1) (fun i => (u i).2) * g.value (u 0) (u 1) else 0) *
        (φ.jetValue (π 0) (u 2).1 (u 2).2 * φ.jetValue (π 1) (u 3).1 (u 3).2)
    (JetKernel.oneStepMaskedContraction g a hNonconstant hEven mask (fun _ => K)).lowForm 0 φ =
      (1 / 48 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) * ∑' v, row π v := by
  subst p n
  exact printedPrepared_onePair_masked_lowForm_of_pinned g K a mask T hT hCov φ hφ hPin

/-- The exact signed spatial expression on each actual top plaquette
one-pair address. The retained packets remain inside the sum, including
both exterior assignments and their signs. The product-top bound
supplies the absolute majorant at these addresses. -/
theorem printedPreparedTopPlaquette_onePair_lowForm
    (D : InfraredShellData) (a : ℝ) (i : PrintedPreparedPlaquetteOnePair)
    {R : ℝ} (φ : JetLowFamily R 2) (hφ : φ.SummableFirst) :
    let g : JetKernelOneStepPairingData chartCellFermi :=
      (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let K := printedPreparedBareTerm a .plaquette
    let d := i.val.datum
    let h4 : d.pairs + d.pairs + d.external = 4 := by
      rw [(plaquetteOnePair_degrees i).1, (plaquetteOnePair_degrees i).2]
    let row (π : Equiv.Perm (Fin 2)) (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position) :=
      let u (j : Fin 4) := v (Fin.cast h4.symm j)
      (if d.mask 0 (fun j => (v ((d.family.words 0).get j)).1) then
        K.value 4 (fun i => (u i).1) (fun i => (u i).2) * g.value (u 0) (u 1) else 0) *
        (φ.jetValue (π 0) (u 2).1 (u 2).2 * φ.jetValue (π 1) (u 3).1 (u 3).2)
    (JetKernel.oneStepCanonicalSelf g i.val K).lowForm 0 φ =
      (1 / 48 : ℂ) * ∑ π : Equiv.Perm (Fin 2), (Equiv.Perm.sign π : ℂ) * ∑' v, row π v := by
  intro g K d h4 row
  obtain ⟨T, hT, hCov, hPin⟩ := printedPreparedTopPlaquette_pinnedMajorant D a
  have hp : d.pairs = 1 := (plaquetteOnePair_degrees i).1
  have hn : d.external = 2 := (plaquetteOnePair_degrees i).2
  have hSlot : Fin.natAdd (d.pairs + d.pairs) (⟨0, by omega⟩ : Fin d.external) =
      Fin.cast h4.symm 2 := by
    apply Fin.ext
    change d.pairs + d.pairs + 0 = 2
    omega
  have hpinned : Summable (fun v : {v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Position //
        (v (Fin.cast h4.symm 2)).2 = 0} =>
      jetKernelOneStepCompleteMajorant d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) T (fun _ _ => 1) v.val) := by
    rw [← hSlot]
    exact hPin i
  exact onePair_masked_lowForm_of_pinned_cast g K hp hn h4 d.family d.nonconstant
    (fun j => (d.length j).symm ▸ d.even j) d.mask T hT hCov φ hφ hpinned

end TiltedIsing.Impl.Reference.GMT17Printed
