-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DegreeEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchCount
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSelfEnvelope

/-! # Counted ordinary address envelopes from common child degrees

Use the balanced colour partition before the occurrence selection sum.
The unary estimate retains the two compulsory contracted fields.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The scalar bound with the same child colours and occurrence
factorial as the signed datum. -/
@[expose] noncomputable def item4CountedEnvelope {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (A : Fin r → ℕ → ℝ) (a τ lam : ℝ) : ℝ :=
  jetPropagatorMarkDatumEnvelope (fun i => d.degree i + 2) d.retained
    (fun i => item4ColorProfile (d.degree i) (d.color i) * A i (d.degree i)) a τ lam

theorem item4CountedEnvelope_nonneg {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (A : Fin r → ℕ → ℝ) (hA : ∀ i f, 0 ≤ A i f)
    {a τ lam : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    0 ≤ item4CountedEnvelope d A a τ lam := by
  unfold item4CountedEnvelope jetPropagatorMarkDatumEnvelope
  exact mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ => mul_nonneg (item4ColorProfile_nonneg _ _) (hA i _))

/-- A fixed tuple of ordinary children uses the full factorial bound on
its complete-colour profiles, with no exponential colour factor. -/
theorem item4_countedBranchEnvelope_of_degreeEnvelope {r : ℕ} (hr : 2 ≤ r)
    (A : Fin r → ℕ → ℝ) (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i))
    {a τ lam : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hreserve : a + 4 * τ ≤ 1) :
    (∑' d, ENNReal.ofReal (item4CountedEnvelope d A a τ lam)) ≤
      ENNReal.ofReal ((4 / ((r : ℝ) * (r - 1 : ℕ)) * lam ^ (r - 1) * (1 / 2 : ℝ) ^ r) *
        ∏ i, ∑' f, A i f) := by
  let F (d : JetKernelOneStepColorDatum r) :=
    ∏ i, item4ColorProfile (d.degree i) (d.color i) * A i (d.degree i)
  have hF d : 0 ≤ F d :=
    Finset.prod_nonneg fun i _ => mul_nonneg (item4ColorProfile_nonneg _ _) (hA _ _)
  have hpartition d e S :
      (∑ b : JetKernelOneStepColorFiber d e S, F (jetKernelOneStepDatumOfFiber (by omega) d e S b)) ≤
        ∏ i, A i (d i) :=
    item4_colorPartition_product d e S (fun i => A i (d i)) (fun i => hA i _)
  have heq (d : JetKernelOneStepColorDatum r) :
      item4CountedEnvelope d A a τ lam = sineBranchWeight d a τ lam * F d := by
    unfold item4CountedEnvelope jetPropagatorMarkDatumEnvelope sineBranchWeight F
    rw [mul_assoc]
  simp_rw [heq]
  exact sineBranchWeight_tsum_le_of_partition hr a τ lam ha hτ hlam hreserve A hA hAs F hF hpartition

/-- The summed unary envelope is linear in the common child budget.
Both fields spent on the first contracted pair remain charged. -/
theorem item4_countedUnaryEnvelope_of_degreeEnvelope
    (A : ℕ → ℝ) (hA : ∀ f, 0 ≤ A f) (hAs : Summable A)
    {a τ lam : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + τ ≤ (4 / 5 : ℝ)) :
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
      ENNReal.ofReal (item4CountedEnvelope z.datum (fun _ => A) a τ lam)) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * τ ^ 2 * ∑' f, A f) := by
  let E (f : ℕ) := Finset.range (f + 1)
  let B (f : ℕ) (c : {c // c ∈ E f}) (S : JetKernelOneStepSelections
      (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) :=
    JetKernelOneStepColorFiber (fun _ : Fin 1 => f) (fun _ => f - c.val) S
  let m (f : ℕ) (c : {c // c ∈ E f}) (S) (b : B f c S) :=
    item4ColorProfile f (b.val 0) * A f
  have hm f c S b : 0 ≤ m f c S b := mul_nonneg (item4ColorProfile_nonneg _ _) (hA _)
  have hp f c S : (∑ b : B f c S, m f c S b) ≤ A f := by
    simpa only [Fin.prod_univ_one] using
      item4_colorPartition_product (fun _ : Fin 1 => f) (fun _ => f - c.val) S
        (fun _ => A f) (fun _ => hA f)
  obtain ⟨hSum, hBound⟩ := jetPropagatorMarkDatumEnvelope_self_family_le a τ lam ha hτ hlam
    hreserve A hA hAs E (fun _ => Finset.Subset.refl _) B m hm hp
  let V (f : ℕ) (c : {c // c ∈ E f}) (S) (b : B f c S) :=
    item4CountedEnvelope (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f)
      (fun _ => f - c.val) S b) (fun _ => A) a τ lam
  let W (f : ℕ) := ∑ c, ∑ S, ∑ b, V f c S b
  have hW f c S b : 0 ≤ V f c S b :=
    item4CountedEnvelope_nonneg _ _ (fun _ => hA) ha hτ hlam
  have hW₀ (f : ℕ) : 0 ≤ W f := Finset.sum_nonneg (fun c _ =>
    Finset.sum_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hW f c S b)))
  change Summable W at hSum
  change (∑' f, W f) ≤ _ at hBound
  have hreindex :
      (∑' z : JetKernelOneStepCanonicalSelfIndex,
        ENNReal.ofReal (item4CountedEnvelope z.datum (fun _ => A) a τ lam)) =
      ∑' f : ℕ, ∑ c, ∑ S, ∑ b, ENNReal.ofReal (V f c S b) := by
    simp only [JetKernelOneStepCanonicalSelfIndex, ENNReal.tsum_sigma']
    simp only [tsum_fintype]
    rfl
  rw [hreindex]
  have heq (f : ℕ) : (∑ c, ∑ S, ∑ b, ENNReal.ofReal (V f c S b)) =
      ENNReal.ofReal (W f) := by
    unfold W
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => hW f c S b)))]
    apply Finset.sum_congr rfl
    intro c _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hW f c S b))]
    apply Finset.sum_congr rfl
    intro S _
    exact (ENNReal.ofReal_sum_of_nonneg (fun b _ => hW f c S b)).symm
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg hW₀ hSum]
  exact ENNReal.ofReal_le_ofReal hBound

/-- The actual ordinary colour contraction is bounded by the common
counted envelope of the same children, on either chart when the inputs
are measured in the full joined norm. -/
theorem item4_pretrim_le_countedEnvelope_of_finiteJoined
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (A : Fin (r + 1) → ℕ → ℝ)
    (hA : ∀ i f, 0 ≤ A i f) (hfin : ∀ i, wickJoinedNormAt (K i) κ b s < ⊤)
    (hK : ∀ i f, item4JoinedDegreeMass (K i) κ b s f ≤ ENNReal.ofReal (A i f))
    (a : ℝ) (ha : 1 / Real.sqrt (2 * ‖ζ‖) ≤ a) :
    (wickJoinedReweight (((JetKernel.oneStepColorContraction g (r + 1) d K).smul
      ((r + 1).factorial : ℂ)⁻¹).normalize ζ) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal (item4CountedEnvelope d A a (Real.sqrt cΓ / b) (c₁ / cΓ)) := by
  refine (item4_datum_pretrim_bound_of_colorMass d S hb hκ K hfin ζ hζ
    (fun i => item4ColorProfile (d.degree i) (d.color i) * A i (d.degree i))
    (fun i => item4_colorInputMass_le_of_degreeEnvelope d K hb S.scale_pos i
      (A i (d.degree i)) (hA i _) (hK i _))).trans ?_
  unfold item4CountedEnvelope jetPropagatorMarkDatumEnvelope
  apply ENNReal.ofReal_le_ofReal
  have ha₀ : 0 ≤ 1 / Real.sqrt (2 * ‖ζ‖) := by positivity
  gcongr
  · exact Finset.prod_nonneg (fun i _ => mul_nonneg (item4ColorProfile_nonneg _ _) (hA i _))
  · positivity [S.line_pos, S.gram_pos]

/-- The actual ordinary colour contraction is bounded by the common
counted envelope of the same children, on either chart when the inputs
are measured in the full joined norm. -/
theorem item4_pretrim_le_countedEnvelope_of_degreeEnvelope
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {g : JetKernelOneStepPairingData p} {κ b s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hb : 0 < b) (hκ : 0 ≤ κ) (ζ : ℂ) (hζ : ζ ≠ 0)
    (K : Fin (r + 1) → JetKernel p) (A : Fin (r + 1) → ℕ → ℝ)
    (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i))
    (hK : ∀ i f, item4JoinedDegreeMass (K i) κ b s f ≤ ENNReal.ofReal (A i f))
    (a : ℝ) (ha : 1 / Real.sqrt (2 * ‖ζ‖) ≤ a) :
    (wickJoinedReweight (((JetKernel.oneStepColorContraction g (r + 1) d K).smul
      ((r + 1).factorial : ℂ)⁻¹).normalize ζ) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal (item4CountedEnvelope d A a (Real.sqrt cΓ / b) (c₁ / cΓ)) := by
  have hfin i := (item4_finiteJoined_of_degreeEnvelope (K i) κ b s S.scale_pos.le
    (A i) (hA i) (hAs i) (hK i)).trans_lt ENNReal.ofReal_lt_top
  exact item4_pretrim_le_countedEnvelope_of_finiteJoined d S hb hκ ζ hζ K A hA hfin hK a ha

end TiltedIsing.Impl.RG.Packet3
