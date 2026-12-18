-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsInitialRoot

import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.JetKernelSamplingTrimSeries
import TiltedIsing.Impl.RG.JetKernelTrimBound
import Mathlib.Tactic

/-! # Signed kernel roots across a spatial trim

The contraction takes the terms of the incoming family as its ordered children.
The same root index is used for coefficient reconstruction and absolute mass.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem normalize_one {p} (K : JetKernel p) : K.normalize 1 = K := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.normalize]

/-- The checked root notation uses precisely the canonical self and branching terms
with unit outgoing field normalization. -/
theorem KernelRoots.contract_term_eq {p} (r : KernelRoots p)
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (i : (r.contract (g j)).Ix) :
    (r.contract (g j)).term i = untrimmedRootTerms (jetKernelCanonicalIntegration g) j r.term 1
      (show ContractIx r.Ix from i) := by
  rcases i with i | (i | i)
  · exact (normalize_one _).symm
  · exact (normalize_one _).symm
  · exact (normalize_one _).symm

/-- A prepared family is integrated in its current field units. The same signed
summands retain their addresses when the output becomes the next input. -/
theorem KernelChart.preparedFamilyRootMajorant_of_shellControl (D : KernelChart)
    {j : ℕ} (h : Hist j) (V : JetKernel D.p) (r : KernelRoots D.p)
    {κ b s c₁ cΓ x : ℝ} (P : JetKernelTreeShellControl (D.pair h) κ s c₁ cΓ)
    (hb : 0 < b) (reserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (heq : JetKernel.tsum r.term = D.input h V)
    (hin : (∑' i, (r.term i).normAt κ b s) ≤ ENNReal.ofReal x)
    (small : (c₁ / cΓ) * x ≤ 1) :
    let out := r.contract (D.pair h)
    JetKernel.tsum out.term = D.step h V ∧
      (∑' i, (out.term i).normAt κ b (s / 2)) ≤
        ENNReal.ofReal ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b)^2) * x) := by
  obtain ⟨hmass, hsum⟩ := untrimmedRootTerms_of_shellControl (fun _ => D.pair h) j P
    hb 1 (by norm_num) (by simpa using reserve) r.term x hx hin small
  have hterm : (r.contract (D.pair h)).term =
      untrimmedRootTerms (jetKernelCanonicalIntegration (fun _ => D.pair h)) j r.term 1 :=
    funext (r.contract_term_eq (fun _ => D.pair h) j)
  dsimp only
  rw [hterm]
  refine ⟨hsum.trans ?_, hmass⟩
  rw [normalize_one, heq]
  rfl

/-- A summable prepared family and its marked subfamily have the same initial
remainder tags in the checked root index and the canonical contraction. -/
theorem KernelRoots.contract_initial_eq {p} (r : KernelRoots p)
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) (i : (r.contract (g j)).Ix) :
    (r.contract (g j)).initialR i = true ↔
      RootHasChild (jetKernelCanonicalIntegration g) j (fun v => r.initialR v = true)
        (show ContractIx r.Ix from i) := by
  rcases i with i | (i | i)
  · rfl
  · rfl
  · simp [KernelRoots.contract, RootHasChild]

/-- The same shell estimate controls the absolute mass over roots containing
an initial remainder child. -/
theorem KernelRoots.contract_initialMass_of_shellControl {p} (r : KernelRoots p)
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ)
    {κ b s c₁ cΓ x m : ℝ} (P : JetKernelTreeShellControl (g j) κ s c₁ cΓ)
    (hb : 0 < b) (reserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hin : (∑' i, (r.term i).normAt κ b s) ≤ ENNReal.ofReal x)
    (hinit : (∑' i : {i // r.initialR i = true}, (r.term i.val).normAt κ b s) ≤
      ENNReal.ofReal m)
    (small : (c₁ / cΓ) * x ≤ 1) :
    let out := r.contract (g j)
    (∑' i : {i // out.initialR i = true}, (out.term i.val).normAt κ b (s / 2)) ≤
      ENNReal.ofReal ((8 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b)^2) * m) := by
  let out := r.contract (g j)
  let G := jetKernelCanonicalIntegration g
  let E : {i // out.initialR i = true} ≃
      {i // RootHasChild G j (fun v => r.initialR v = true) i} :=
    { toFun := fun i => ⟨i.val, (r.contract_initial_eq g j i.val).mp i.property⟩
      invFun := fun i => ⟨i.val, (r.contract_initial_eq g j i.val).mpr i.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑' i : {i // out.initialR i = true}, (out.term i.val).normAt κ b (s / 2)) ≤ _
  let f := fun i : {i // RootHasChild G j (fun v => r.initialR v = true) i} =>
    rootNorm (untrimmedRootTerms G j r.term 1 i.val) κ b (s / 2)
  have hf : (fun i : {i // out.initialR i = true} =>
      (out.term i.val).normAt κ b (s / 2)) = fun i => f (E i) :=
    funext fun i => congrArg (fun K : JetKernel p => K.normAt κ b (s / 2))
      (r.contract_term_eq g j i.val)
  rw [hf, E.tsum_eq f]
  exact untrimmedRootTerms_restrictedMass_of_shellControl g j P hb 1 (by norm_num)
    (by simpa using reserve) _ r.term x m hx hm hin hinit small

private theorem taylorRem_eq_trim (D : KernelChart) (hT : D.loc = .taylor)
    (A : AdaptedInfraredCutoffData) (hS : D.sampler = jetF54SamplingKernel A)
    (hD : D.shell = A.shell) (j : ℕ) (K : JetKernel D.p) :
    D.rem j K = @JetKernel.trim (jetF54SamplingKernel A) _ K A.shell j := by
  unfold KernelChart.rem
  rw [hT]
  dsimp only
  rw [hS, hD]

/-- A fixed Taylor trim commutes with the signed sum. The stronger spatial
weight bounds the sum of individual trimmed masses at the very same scale. -/
theorem KernelChart.taylorRem_sum_of_mass (D : KernelChart)
    (hT : D.loc = .taylor) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell) :
    ∃ κ₀ > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C ≥ (1 : ℝ),
      ∀ (j : ℕ) (b : ℝ), 0 < b → ∀ (r : KernelRoots D.p),
        let s := infraredScale D.shell (j + 1)
        let θ := Real.sqrt 2 * κ
        (∑' i, (r.term i).normAt θ b s) < ⊤ →
        JetKernel.tsum (r.map (D.rem (j + 1))).term = D.rem (j + 1) (JetKernel.tsum r.term) ∧
          (∀ K : JetKernel D.p, (D.rem (j + 1) K).normAt κ b s ≤
            ENNReal.ofReal C * K.normAt θ b s) ∧
          (∑' i, ((r.map (D.rem (j + 1))).term i).normAt κ b s) ≤
            ENNReal.ofReal C * (∑' i, (r.term i).normAt θ b s) := by
  letI sampler : JetSamplingKernel := jetF54SamplingKernel A
  obtain ⟨cS, κ₀, hcS, hκ₀, trim⟩ := JetKernel.trim_normAt_le
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκle
  obtain ⟨M₁, M₂, hM₁, hM₂, htrim⟩ := trim κ hκ hκle
  let C := 6 * cS * max M₁ M₂
  have hM : 1 ≤ max M₁ M₂ := hM₁.trans (le_max_left _ _)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [mul_nonneg (sub_nonneg.mpr hcS) (sub_nonneg.mpr hM)]
  refine ⟨C, hC, ?_⟩
  intro j b hb r s θ hr
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hθ : 0 < θ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hκ
  have rem := taylorRem_eq_trim D hT A hS hD (j + 1)
  have hsA : s = infraredScale A.shell (j + 1) := congrArg (fun S => infraredScale S (j + 1)) hD
  have hm (K : JetKernel D.p) :
      (D.rem (j + 1) K).normAt κ b s ≤ ENNReal.ofReal C * K.normAt θ b s := by
    rw [rem, hsA]
    have ht := htrim A.shell j (jetF54SamplingKernel_valid A (j + 1)) b D.p K
    rw [K.pretrimNorm_eq_normAt_sqrt_two, ← infraredScale_succ A.shell j] at ht
    exact ht
  refine ⟨?_, hm, ?_⟩
  · change JetKernel.tsum (fun i => D.rem (j + 1) (r.term i)) = _
    rw [show (fun i => D.rem (j + 1) (r.term i)) =
      (fun i => (r.term i).trim A.shell (j + 1)) from funext fun i => rem (r.term i)]
    rw [rem]
    exact (JetKernel.trim_tsum_of_sum_normAt_lt_top r.term θ b s hθ hb hs hr
      A.shell (j + 1) (jetF54SamplingKernel_valid A (j + 1))).symm
  · change (∑' i, (D.rem (j + 1) (r.term i)).normAt κ b s) ≤ _
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun i => hm (r.term i)

/-- Increasing the input degree weight pays for field rescaling at the same shell. -/
theorem normalize_normAt_le_of_degree_reserve {p} (K : JetKernel p) (ζ : ℂ)
    {κ b s R : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hR : 1 ≤ R) (hζ : ‖ζ⁻¹‖ ≤ R) :
    (K.normalize ζ).normAt κ b s ≤ K.normAt κ (b * R) s := by
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro n
  have hdeg : (K.normalize ζ).degreeNorm κ s n =
      ENNReal.ofReal (‖ζ⁻¹‖ ^ ((n + 2) / 2)) * K.degreeNorm κ s n := by
    unfold JetKernel.degreeNorm
    simp only [JetKernel.normalize_sectorNorm, norm_pow, ENNReal.tsum_mul_left]
    ac_rfl
  rw [hdeg, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, mul_right_comm (b ^ (n + 2))]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
  exact (pow_le_pow_left₀ (norm_nonneg _) hζ _).trans
    (pow_le_pow_right₀ hR (Nat.div_le_self _ _))

/-- Inserting one leaf adds that leaf to a coefficientwise summable family. -/
theorem KernelRoots.insert_tsum_of_summable {p} (r : KernelRoots p) (K : JetKernel p)
    (hr : ∀ n a x, Summable fun i => (r.term i).value n a x) :
    JetKernel.tsum (r.insert K).term = K.add (JetKernel.tsum r.term) := by
  change JetKernel.tsum (Sum.elim (fun _ : Unit => K) r.term) = _
  rw [jetKernelTree_tsum_sum _ _ (fun _ _ _ => (hasSum_fintype _).summable) hr]
  congr 1
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.tsum]

/-- Inserting one leaf adds its weighted mass to the absolute root sum. -/
theorem KernelRoots.insert_mass {p} (r : KernelRoots p) (K : JetKernel p) (κ b s : ℝ) :
    (∑' i, ((r.insert K).term i).normAt κ b s) =
      K.normAt κ b s + ∑' i, (r.term i).normAt κ b s := by
  change (∑' i : Unit ⊕ r.Ix, (Sum.elim (fun _ => K) r.term i).normAt κ b s) = _
  rw [show (fun i : Unit ⊕ r.Ix => (Sum.elim (fun _ => K) r.term i).normAt κ b s) =
    Sum.elim (fun _ : Unit => K.normAt κ b s) (fun i => (r.term i).normAt κ b s) by
      funext i; cases i <;> rfl]
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  simp

/-- Preparation commutes with summation of the ordered incoming roots.
The negative kinetic leaf and the quartic insertion are each accounted for once. -/
theorem KernelChart.rootInput_tsum_of_summable (D : KernelChart) {j : ℕ}
    (h : Hist j) (r : KernelRoots D.p)
    (hr : ∀ n a x, Summable fun i => (r.term i).value n a x) :
    JetKernel.tsum (D.rootInput h r).term = D.input h (JetKernel.tsum r.term) := by
  let ζ := 1 + KernelChart.z h
  let A := (D.kin j (KernelChart.z h)).smul (-1)
  let K := jetLocalQuartic D.p (h (Fin.last j)).1.2.2
  let t := (r.insert A).map (JetKernel.normalize ζ)
  have ht : ∀ n a x, Summable fun i => (t.term i).value n a x := by
    intro n a x
    change Summable fun i : Unit ⊕ r.Ix =>
      ζ⁻¹ ^ (n / 2) * (Sum.elim (fun _ : Unit => A) r.term i).value n a x
    apply Summable.mul_left
    rw [show (fun i : Unit ⊕ r.Ix => (Sum.elim (fun _ => A) r.term i).value n a x) =
      Sum.elim (fun _ : Unit => A.value n a x) (fun i => (r.term i).value n a x) by
        funext i; cases i <;> rfl]
    exact Summable.sum (Sum.elim (fun _ : Unit => A.value n a x)
      (fun i => (r.term i).value n a x)) (hasSum_fintype _).summable (hr n a x)
  have he : JetKernel.tsum t.term = ((JetKernel.tsum r.term).add A).normalize ζ := by
    change JetKernel.tsum (fun i => ((r.insert A).term i).normalize ζ) = _
    rw [← JetKernel.normalize_tsum, r.insert_tsum_of_summable A hr]
    congr 1
    apply JetKernel.ext_value
    funext n a x
    exact add_comm _ _
  change JetKernel.tsum (if j = 0 then t else t.insert K).term =
    (((JetKernel.tsum r.term).add A).normalize ζ).add (if j = 0 then JetKernel.zero D.p else K)
  by_cases hj : j = 0
  · rw [if_pos hj, if_pos hj, he]
    apply JetKernel.ext_value
    funext n a x
    exact (add_zero _).symm
  · rw [if_neg hj, if_neg hj, t.insert_tsum_of_summable K ht, he]
    apply JetKernel.ext_value
    funext n a x
    exact add_comm _ _

/-- The local term and the initial remainder add back to the actual endpoint. -/
theorem KernelChart.initialRoots_tsum (D : KernelChart) (V : JetKernel D.p) :
    JetKernel.tsum (D.initialRoots V).term = V := by
  apply JetKernel.ext_value
  funext n a x
  let L := D.embed 0 (V.localReadout (infraredScale D.shell 0))
  change (∑' i : Bool, (if i then V.add (L.smul (-1)) else L).value n a x) = _
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_true, ite_false, JetKernel.add, JetKernel.smul]
  ring

/-- The first prepared family is the literal preparation of the initial
endpoint. Its signed identification requires no assumption on the output. -/
theorem KernelChart.initialRootInput_tsum (D : KernelChart) (V : JetKernel D.p) (h : Hist 0) :
    JetKernel.tsum (D.rootInput h (D.initialRoots V)).term = D.input h V := by
  rw [D.rootInput_tsum_of_summable, D.initialRoots_tsum]
  intro n a x
  change Summable fun i : Bool => ((D.initialRoots V).term i).value n a x
  exact (hasSum_fintype _).summable

end TiltedIsing.Impl.RG.Packet3
