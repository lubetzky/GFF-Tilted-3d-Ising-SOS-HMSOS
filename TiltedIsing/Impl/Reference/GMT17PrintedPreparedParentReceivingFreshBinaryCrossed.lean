-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinary
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryStarts
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
public import TiltedIsing.Impl.RG.TruncatedExpectationReplica
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFast
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinary
import all TiltedIsing.Impl.Reference.GMT17NativeChartPacketFourier
import TiltedIsing.Impl.RG.JetKernelNormSummability
import Mathlib.Tactic

/-! # A crossed two-line quartic row on the two original site sums -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 MeasureTheory

private theorem cellPacket_at_evenStart (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (p : Packet j) (α : Fin 4) (t : Position) :
    (preparedParentCellPacket D p α).value
      (jetShellSite t + if α.val % 2 = 0 then 0 else preparedParentCarryWhiteOffset) =
      packetAt p (chartCellDisplacement t - chartCellSite α 0) := by
  let γ := chartFirstMajorana (infraredLabelFlavor α)
  have hc : chartMajoranaInverseEntry γ α = 1 / 2 := by
    fin_cases α <;> norm_num [γ, chartFirstMajorana, infraredLabelFlavor,
      chartMajoranaInverseEntry, chartMajoranaEntry]
  let x := chartCellDisplacement t - chartCellSite α 0
  have hx : (⟨((x.1 : ℝ) + x.2) / 2, ((x.1 : ℝ) - x.2) / 2⟩ : ℂ) =
      jetShellSite t + if α.val % 2 = 0 then 0 else preparedParentCarryWhiteOffset := by
    fin_cases α <;> apply Complex.ext <;>
      norm_num [x, chartCellDisplacement, chartCellSite, jetShellSite,
        preparedParentCarryWhiteOffset] <;> ring
  have he := preparedParentChargePacket_at_real_cell D hj p γ α (chartCellDisplacement t)
  dsimp only at he
  rw [preparedParentChargePacket_at, hc] at he
  change (1 / 2 : ℂ) * packetAt p x =
    (1 / 2 : ℂ) * (preparedParentCellPacket D p α).value
      ⟨((x.1 : ℝ) + x.2) / 2, ((x.1 : ℝ) - x.2) / 2⟩ at he
  rw [hx] at he
  exact (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) he).symm

private theorem freshQuartic_anchorPair_summable (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (w : ℂ) :
    Summable (fun xy : Position × Position =>
      ‖(preparedParentPrintedQuarticKernel D j w).value 4 jetQuarticWord
        (preparedParentCarryTuple xy).val‖) := by
  obtain ⟨C, κ, _, hκ, hmass⟩ := preparedParentPrintedQuarticKernel_normAt_le
  have hs : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
  have hK : (preparedParentPrintedQuarticKernel D j w).FiniteAt 0 1 (infraredScale D j) :=
    (hmass D j hj 0 1 hκ.le w).trans_lt ENNReal.ofReal_lt_top
  have h := hK.pinned_summable le_rfl zero_lt_one hs 2 jetQuarticWord
  refine h.comp_injective (i := preparedParentCarryTuple) ?_
  intro a b he
  have h₁ := congrArg (fun x : RGAnchoredPositionTuple 3 => x.val 1) he
  have h₃ := congrArg (fun x : RGAnchoredPositionTuple 3 => x.val 3) he
  exact Prod.ext (neg_injective h₁) (neg_injective h₃)

private theorem freshBinaryFast_norm_le (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1) (ω : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Position,
      ‖((chartTwoStartUnitCandidate D).pair h).value (chartZeroJetSite (jetBlackLabel ω) x)
        (chartZeroJetSite (jetWhiteLabel ω) y)‖ ≤ C := by
  obtain ⟨C, hC, hLine⟩ := fastLine_bound D j hj (KernelChart.z h) hz ω
  refine ⟨C, hC, fun x y => ?_⟩
  rw [← freshWhiteFast_at_integer D j hj h hz ω x y, freshWhiteFast_value]
  exact hLine _

private theorem freshBinaryCellPacket_even_summable (D : InfraredShellData) {j : ℕ}
    (hj : 1 ≤ j) (p : Packet j) (α : Fin 4) (ha : α.val % 2 = 0) :
    Summable (fun t : Position => ‖(preparedParentCellPacket D p α).value (jetShellSite t)‖) := by
  simp_rw [show ∀ t : Position, (preparedParentCellPacket D p α).value (jetShellSite t) =
      packetAt p (chartCellDisplacement t - chartCellSite α 0) from fun t => by
    simpa only [ha, ite_true, add_zero] using cellPacket_at_evenStart D hj p α t]
  apply (packetAt_summable_norm p).comp_injective
  intro t u he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change t.1 + t.2 - (chartCellSite α 0).1 = u.1 + u.2 - (chartCellSite α 0).1 at hx
  change t.1 - t.2 - (chartCellSite α 0).2 = u.1 - u.2 - (chartCellSite α 0).2 at hy
  exact Prod.ext (by omega) (by omega)

private theorem freshBinary_summable (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (w₀ w₁ : ℂ) (A : Position × Position → ℂ)
    (hA : Summable (fun t => ‖A t‖)) (C : ℝ)
    (G : (Position × Position) × ((Position × Position) × (Position × Position)) → ℂ)
    (hG : ∀ u, ‖G u‖ ≤ (‖A u.1‖ *
      (‖(preparedParentPrintedQuarticKernel D j w₀).value 4 jetQuarticWord
          (preparedParentCarryTuple u.2.1).val‖ *
        ‖(preparedParentPrintedQuarticKernel D j w₁).value 4 jetQuarticWord
          (preparedParentCarryTuple u.2.2).val‖)) * C) :
    Summable G := by
  have hk := (freshQuartic_anchorPair_summable D hj w₀).mul_of_nonneg
    (freshQuartic_anchorPair_summable D hj w₁) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs := (hA.mul_of_nonneg hk (fun _ => norm_nonneg _)
    (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mul_right C
  exact (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hG).of_norm

private theorem chartChargeFourierLine_blackWhite_packet {j : ℕ} (hj : 1 ≤ j) (z : ℂ)
    (hz : ‖z‖ < 1) (ω : Fin 2) (x y : Position) :
    chartChargeFourierLine j z (jetBlackLabel ω) (jetWhiteLabel ω) x y =
      2 * packetAt (printedPreparedFastPacket j hj z hz (chartFirstMajorana ω)) (x - y) := by
  have ha : (jetBlackLabel ω).val % 2 = 0 := by fin_cases ω <;> rfl
  have hb : (jetWhiteLabel ω).val % 2 = 1 := by fin_cases ω <;> rfl
  have hc : infraredLabelFlavor (jetBlackLabel ω) = ω := by fin_cases ω <;> rfl
  have hd : infraredLabelFlavor (jetWhiteLabel ω) = ω := by fin_cases ω <;> rfl
  simp only [chartChargeFourierLine, ha, hb, hc, hd, and_self, ite_true]
  rw [chartOrientedFourierLine_eq_plane, ← printedPreparedFastPacket_at j hj z hz]

/-- The absolute crossed-row sum preserves the two sampled fast lines
and four retained fields before restoring either physical start. The
displayed factor includes the Majorana-to-charge determinant of each
quartic and the doubled oriented covariance of each fast line. -/
theorem printedPreparedFreshBinary_crossedRow_hasSum
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (h : Hist j)
    (hz : ‖KernelChart.z h‖ < 1) (w₀ w₁ : ℂ)
    (p₀ p₁ p₂ p₃ : Packet j) :
    let K₀ := preparedParentPrintedQuarticKernel D j w₀
    let K₁ := preparedParentPrintedQuarticKernel D j w₁
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let B₀ := preparedParentCellPacket D p₀ 0
    let B₁ := preparedParentCellPacket D p₁ 1
    let B₂ := preparedParentCellPacket D p₂ 2
    let B₃ := preparedParentCellPacket D p₃ 3
    let L₀ := printedPreparedFastPacket j hj (KernelChart.z h) hz (chartFirstMajorana 0)
    let L₁ := printedPreparedFastPacket j hj (KernelChart.z h) hz (chartFirstMajorana 1)
    let F (xy : Position × Position) :=
      packetAt L₁ (xy.1 - xy.2) * packetAt L₀ (xy.2 - xy.1) *
      packetAt p₀ (xy.1 - chartCellSite 0 0) * packetAt p₃ (xy.1 - chartCellSite 3 0) *
      packetAt p₂ (xy.2 - chartCellSite 2 0) * packetAt p₁ (xy.2 - chartCellSite 1 0)
    HasSum (fun u : (Position × Position) × ((Position × Position) × (Position × Position)) =>
      let (t₀, t₁) := u.1
      let (a, b) := u.2
      (K₀.value 4 jetQuarticWord (preparedParentCarryTuple a).val *
        (g (chartZeroJetSite 0 t₁) (chartZeroJetSite 1 (t₀ - a.1)) *
          B₃.value (jetShellSite (t₀ - a.2)))) *
      (K₁.value 4 jetQuarticWord (preparedParentCarryTuple b).val *
        (B₁.value (jetShellSite (t₁ - b.1)) *
          g (chartZeroJetSite 2 t₀) (chartZeroJetSite 3 (t₁ - b.2)))) *
      (B₀.value (jetShellSite t₀) * B₂.value (jetShellSite t₁)))
      ((w₀ * w₁ / 4) * ∑' xy, F xy) := by
  intro K₀ K₁ g B₀ B₁ B₂ B₃ L₀ L₁ F
  let I := Position × Position
  let G (u : I × (I × I)) :=
    (K₀.value 4 jetQuarticWord (preparedParentCarryTuple u.2.1).val *
      (g (chartZeroJetSite 0 u.1.2) (chartZeroJetSite 1 (u.1.1 - u.2.1.1)) *
        B₃.value (jetShellSite (u.1.1 - u.2.1.2)))) *
    (K₁.value 4 jetQuarticWord (preparedParentCarryTuple u.2.2).val *
      (B₁.value (jetShellSite (u.1.2 - u.2.2.1)) *
        g (chartZeroJetSite 2 u.1.1) (chartZeroJetSite 3 (u.1.2 - u.2.2.2)))) *
    (B₀.value (jetShellSite u.1.1) * B₂.value (jetShellSite u.1.2))
  change HasSum G _
  have hB₀ (t : Position) :
      B₀.value (jetShellSite t) = packetAt p₀ (chartCellDisplacement t - chartCellSite 0 0) := by
    simpa only [show (0 : Fin 4).val % 2 = 0 from rfl, ite_true, add_zero] using
      cellPacket_at_evenStart D hj p₀ 0 t
  have hB₂ (t : Position) :
      B₂.value (jetShellSite t) = packetAt p₂ (chartCellDisplacement t - chartCellSite 2 0) := by
    simpa only [show (2 : Fin 4).val % 2 = 0 from rfl, ite_true, add_zero] using
      cellPacket_at_evenStart D hj p₂ 2 t
  have hB₁ (t : Position) :
      B₁.value (jetShellSite t + preparedParentCarryWhiteOffset) =
        packetAt p₁ (chartCellDisplacement t - chartCellSite 1 0) :=
    cellPacket_at_evenStart D hj p₁ 1 t
  have hB₃ (t : Position) :
      B₃.value (jetShellSite t + preparedParentCarryWhiteOffset) =
        packetAt p₃ (chartCellDisplacement t - chartCellSite 3 0) :=
    cellPacket_at_evenStart D hj p₃ 3 t
  have hG : Summable G := by
    obtain ⟨C₀, _, hC₀⟩ := freshBinaryFast_norm_le D hj h hz 0
    obtain ⟨C₁, _, hC₁⟩ := freshBinaryFast_norm_le D hj h hz 1
    let E₁ := ∫ q, ‖B₁.density q‖ ∂B₁.spectralMeasure
    let E₃ := ∫ q, ‖B₃.density q‖ ∂B₃.spectralMeasure
    let b₀ (t : Position) := ‖B₀.value (jetShellSite t)‖
    let b₂ (t : Position) := ‖B₂.value (jetShellSite t)‖
    let k (K : JetKernel chartCellFermi) (a : I) :=
      ‖K.value 4 jetQuarticWord (preparedParentCarryTuple a).val‖
    have hb (p : Packet j) (α : Fin 4) :
        Summable (fun t : Position => ‖packetAt p (chartCellDisplacement t - chartCellSite α 0)‖) := by
      apply (packetAt_summable_norm p).comp_injective
      intro t u he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      change t.1 + t.2 - (chartCellSite α 0).1 = u.1 + u.2 - (chartCellSite α 0).1 at hx
      change t.1 - t.2 - (chartCellSite α 0).2 = u.1 - u.2 - (chartCellSite α 0).2 at hy
      exact Prod.ext (by omega) (by omega)
    have hb₀ : Summable b₀ := by simpa only [b₀, hB₀] using hb p₀ 0
    have hb₂ : Summable b₂ := by simpa only [b₂, hB₂] using hb p₂ 2
    have hb := hb₀.mul_of_nonneg hb₂ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hk := (freshQuartic_anchorPair_summable D hj w₀).mul_of_nonneg
      (freshQuartic_anchorPair_summable D hj w₁) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hs := (hb.mul_of_nonneg hk (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mul_right (C₀ * C₁ * E₁ * E₃)
    apply Summable.of_norm
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun u => ?_
    change ‖G u‖ ≤ (b₀ u.1.1 * b₂ u.1.2 * (k K₀ u.2.1 * k K₁ u.2.2)) * _
    simp only [G, norm_mul]
    calc
      _ = (b₀ u.1.1 * b₂ u.1.2 * (k K₀ u.2.1 * k K₁ u.2.2)) *
          (‖g (chartZeroJetSite 0 u.1.2) (chartZeroJetSite 1 (u.1.1 - u.2.1.1))‖ *
            ‖g (chartZeroJetSite 2 u.1.1) (chartZeroJetSite 3 (u.1.2 - u.2.2.2))‖ *
            ‖B₁.value (jetShellSite (u.1.2 - u.2.2.1))‖ *
            ‖B₃.value (jetShellSite (u.1.1 - u.2.1.2))‖) := by
        dsimp only [b₀, b₂, k]
        ring
      _ ≤ _ := by
        gcongr
        · exact hC₀ _ _
        · exact hC₁ _ _
        · exact B₁.norm_value_le _
        · exact B₃.norm_value_le _
  have hrow (t : I) : HasSum (fun u : I × I => G (t, u))
      (w₀ * w₁ * F (chartCellDisplacement t.1, chartCellDisplacement t.2)) := by
    have H := (printedPreparedFreshBinary_crossedWhite_hasSum D j hj h hz w₀ w₁
      t.1 t.2 B₁ B₃).mul_right (B₀.value (jetShellSite t.1) * B₂.value (jetShellSite t.2))
    have h₀ := chartChargeFourierLine_blackWhite_packet hj (KernelChart.z h) hz 0
      (chartCellDisplacement t.2) (chartCellDisplacement t.1)
    have h₁ := chartChargeFourierLine_blackWhite_packet hj (KernelChart.z h) hz 1
      (chartCellDisplacement t.1) (chartCellDisplacement t.2)
    change chartChargeFourierLine j _ 0 1 _ _ = 2 * packetAt L₀ _ at h₀
    change chartChargeFourierLine j _ 2 3 _ _ = 2 * packetAt L₁ _ at h₁
    dsimp only at H
    rw [hB₀, hB₁, hB₂, hB₃, h₀, h₁] at H
    convert H using 1
    · funext u
      simp only [G, K₀, K₁, g, hB₀, hB₂]
    · unfold F
      ring
  have hEven :
      (∑' t : I, w₀ * w₁ * F (chartCellDisplacement t.1, chartCellDisplacement t.2)) = ∑' u, G u :=
    (hG.hasSum.prod_fiberwise hrow).tsum_eq
  have hTwo := printedPreparedFreshBinary_crossedAnchors_tsum_eq_four_even hj L₁ L₀
    p₀ p₃ p₂ p₁ (-chartCellSite 0 0) (-chartCellSite 3 0) (-chartCellSite 2 0) (-chartCellSite 1 0)
  simp only [neg_add_eq_sub] at hTwo
  change (∑' t : I, F t) = 4 * ∑' t : I, F (chartCellDisplacement t.1, chartCellDisplacement t.2) at hTwo
  have heq : w₀ * w₁ / 4 * (∑' t : I, F t) = ∑' u, G u := by
    rw [← hEven, tsum_mul_left, hTwo]
    ring
  rw [heq]
  exact hG.hasSum

private theorem twoVertexConnectedMoment_eq_det_of_sameVertex_zero {m : ℕ} (hm : 0 < m)
    (b w : Fin m → Fin 2) (C : Matrix (Fin m) (Fin m) ℂ)
    (hzero : ∀ i k, b i = w k → C i k = 0) :
    gaussianReplicaConnectedMoment b w C = C.det := by
  classical
  unfold gaussianReplicaConnectedMoment
  rw [Finset.sum_eq_single (⊤ : Setoid (Fin 2))]
  · have hM : gaussianReplicaMatrix (⊤ : Setoid (Fin 2)) b w C = C := by
      ext i j
      simp [gaussianReplicaMatrix]
    rw [hM]
    simp [wickPartitionCoefficient]
  · intro P _ hP
    have hc : ¬ P (0 : Fin 2) 1 := by
      intro hp
      apply hP
      ext i j
      fin_cases i <;> fin_cases j
      · exact iff_true_intro (P.refl _)
      · exact iff_true_intro hp
      · exact iff_true_intro (P.symm hp)
      · exact iff_true_intro (P.refl _)
    have hc' : ¬ P (1 : Fin 2) 0 := fun h => hc (P.symm h)
    have hm' : gaussianReplicaMatrix P b w C = 0 := by
      ext i k
      simp only [gaussianReplicaMatrix, Matrix.zero_apply]
      split_ifs with hP
      · apply hzero
        have hcases : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
        rcases hcases (b i) with hb | hb <;>
          rcases hcases (w k) with hw | hw <;>
          first | exact hb.trans hw.symm | rw [hb, hw] at hP; contradiction
      · rfl
    haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [hm', Matrix.det_zero, smul_zero]
  · simp

private theorem twoVertexConnectedMoment_eq_det_of_diagonal_zero
    (C : Matrix (Fin 2) (Fin 2) ℂ) (h₀ : C 0 0 = 0) (h₁ : C 1 1 = 0) :
    gaussianReplicaConnectedMoment (id : Fin 2 → Fin 2) id C = - (C 0 1 * C 1 0) := by
  rw [twoVertexConnectedMoment_eq_det_of_sameVertex_zero (by decide) id id C
    (fun i k he => by
      change i = k at he
      subst k
      fin_cases i <;> assumption), Matrix.det_fin_two, h₀, h₁]
  ring

/-- The permutation to black, white and retained slots for this
ordered crossed matching of two canonical quartic words. -/
@[expose] def printedPreparedFreshBinary_crossedQuarticShuffle : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 4 * Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 3 7

theorem printedPreparedFreshBinary_crossedQuarticShuffle_order :
    (printedPreparedFreshBinary_crossedQuarticShuffle : Fin 8 → Fin 8) = ![2, 4, 1, 7, 0, 5, 6, 3] := by
  funext i
  fin_cases i <;> decide

/-- In the crossed quartic row, the ordered black owners and white
owners both run from the first child to the second. The exterior
shuffle interlaces their positions with the retained charge order.
The connected determinant's minus sign cancels the two-pair
normalization, with no sign from this exterior shuffle. -/
theorem printedPreparedFreshBinary_crossedMatching_eq
    (D : InfraredShellData) (j : ℕ) (h : Hist j) (x₀ x₁ y₀ y₁ : Position) :
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let b : Fin 2 → JetLeg × Position :=
      ![chartZeroJetSite 2 x₀, chartZeroJetSite 0 x₁]
    let w : Fin 2 → JetLeg × Position :=
      ![chartZeroJetSite 1 y₀, chartZeroJetSite 3 y₁]
    let C := Matrix.of fun i k => g (b i) (w k)
    ((Equiv.Perm.sign printedPreparedFreshBinary_crossedQuarticShuffle : ℤ) : ℂ) *
      TiltedIsing.Impl.Grassmann.pairNormalization 2 *
      gaussianReplicaConnectedMoment (id : Fin 2 → Fin 2) id C =
      g (chartZeroJetSite 0 x₁) (chartZeroJetSite 1 y₀) *
        g (chartZeroJetSite 2 x₀) (chartZeroJetSite 3 y₁) := by
  intro g b w C
  have h₀ : C 0 0 = 0 := by
    change jetKernelOneStepShellPairing _ (chartZeroJetSite 2 x₀) (chartZeroJetSite 1 y₀) = _
    simp [jetKernelOneStepShellPairing, chartZeroJetSite, infraredLabelFlavor]
  have h₁ : C 1 1 = 0 := by
    change jetKernelOneStepShellPairing _ (chartZeroJetSite 0 x₁) (chartZeroJetSite 3 y₁) = _
    simp [jetKernelOneStepShellPairing, chartZeroJetSite, infraredLabelFlavor]
  rw [twoVertexConnectedMoment_eq_det_of_diagonal_zero C h₀ h₁]
  have hs : Equiv.Perm.sign printedPreparedFreshBinary_crossedQuarticShuffle = 1 := by
    simp [printedPreparedFreshBinary_crossedQuarticShuffle]
  rw [hs]
  simp only [Units.val_one, Int.cast_one, one_mul]
  norm_num [TiltedIsing.Impl.Grassmann.pairNormalization]
  change g (chartZeroJetSite 2 x₀) (chartZeroJetSite 3 y₁) *
      g (chartZeroJetSite 0 x₁) (chartZeroJetSite 1 y₀) = _
  exact mul_comm _ _

end TiltedIsing.Impl.Reference.GMT17Printed
