-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticKernel
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryKernel
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSlopeCorrection
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerTransport
import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # The receiving scale of a quadratic local stencil -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

/-- For a zero-jet two-leg stencil the quadratic sampler pays
two powers of the gap. The outgoing engineering factor spends one
power, leaving the ratio of the receiving scale to the fixed input scale. -/
theorem preparedParentQuadraticStencil_trim_normAt_le :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ) (s : ℝ),
        0 < s → infraredScale D k ≤ s / 2 → ∀ (b : ℝ) (K : JetKernel chartCellFermi),
        (∀ n a x, K.value n a x ≠ 0 → n = 2 ∧ jetWordOrder a = 0) →
        let t := infraredScale D k
        (@JetKernel.trim chartCellSampler _ K D k).normAt κ b t ≤
          ENNReal.ofReal (C * (t / s)) * K.normAt κ b s := by
  classical
  letI sampler : JetSamplingKernel := chartCellSampler
  obtain ⟨cap, hcap, hgap⟩ := wickQuadraticTrimCoefficient_mass_gap_le
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hgap⟩ := hgap κ hκ hκcap
  refine ⟨6 * C, by positivity, ?_⟩
  intro D k s hs hd b K hK t
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hzero (n : ℕ) (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Position) :
      K.value n a x = 0 := by
    by_contra he
    exact hn (hK n a x he).1
  have hretain : K.retainIrrelevant = JetKernel.zero chartCellFermi := by
    apply JetKernel.ext_value
    funext n a x
    change (if jetIrrelevantWord a then K.value n a x else 0) = 0
    split_ifs with ha
    · by_contra he
      obtain ⟨hn, ho⟩ := hK n a x he
      have h := ha.2.1 hn
      omega
    · rfl
  let f := K.trimRelativeCoefficients D k
  have htrim : K.trim D k = JetKernel.ofRelative chartCellFermi f := by
    unfold JetKernel.trim
    rw [hretain]
    apply JetKernel.ext_value
    funext n a x
    exact zero_add _
  have hrel (n : ℕ) (hn : n ≠ 1) (a : Fin (n + 1) → JetLeg)
      (z : RGAnchoredPositionTuple n) : f n a z = 0 := by
    have h4 : K.value 4 = 0 := funext fun a => funext fun x => hzero 4 (by decide) a x
    rcases n with _ | _ | _ | _ | n
    · rfl
    · contradiction
    · rfl
    · simp [f, JetKernel.trimRelativeCoefficients, JetKernel.quarticTrimCoefficient, h4]
    · rfl
  have hq := hgap D k (chartCellSampler_valid D k) s hs hd K
  have hmass : jetRelativeMass f κ t 1 ≤ ENNReal.ofReal (6 * C * (t / s) ^ 2) *
      ((Nat.factorial 2 : ENNReal) * K.degreeNorm κ s 0) := by
    refine le_trans ?_
      (hq.trans (mul_le_mul_right (quadraticTrim_inputMass_at_scale_le K κ s) _))
    rw [jetRelativeMass, tsum_fintype]
    apply Finset.sum_le_sum
    intro a _
    rw [← jetQuadraticRelativeEquiv.symm.tsum_eq]
    apply ENNReal.tsum_le_tsum
    intro y
    change ‖(if jetIrrelevantWord a ∧ jetWordOrder a = 2 then
      K.quadraticTrimCoefficient D k a y else 0)‖ₑ * _ ≤ _
    split_ifs
    · exact le_rfl
    · simp
  let weight (n : ℕ) (r : ℝ) := ENNReal.ofReal (b ^ (n + 2) * r ^ ((n + 2 : ℝ) / 2 - 2))
  rw [htrim]
  calc
    _ ≤ ∑' n : ℕ, weight n t * (((n + 2).factorial : ENNReal)⁻¹ * jetRelativeMass f κ t (n + 1)) :=
      JetKernel.ofRelative_normAt_le chartCellFermi f κ b t
    _ = weight 0 t * ((Nat.factorial 2 : ENNReal)⁻¹ * jetRelativeMass f κ t 1) := by
      apply tsum_eq_single 0
      intro n hn
      simp only [jetRelativeMass, hrel (n + 1) (by omega), enorm_zero, zero_mul, tsum_zero, mul_zero]
    _ ≤ weight 0 t * ((Nat.factorial 2 : ENNReal)⁻¹ *
        (ENNReal.ofReal (6 * C * (t / s) ^ 2) * ((Nat.factorial 2 : ENNReal) * K.degreeNorm κ s 0))) :=
      mul_le_mul_right (mul_le_mul_right hmass _) _
    _ = ENNReal.ofReal (6 * C * (t / s)) * (weight 0 s * K.degreeNorm κ s 0) := by
      have hva : ((Nat.factorial 2 : ENNReal)⁻¹ * (Nat.factorial 2 : ENNReal)) = 1 :=
        ENNReal.inv_mul_cancel (by norm_num) (by simp)
      rw [show (Nat.factorial 2 : ENNReal)⁻¹ *
          (ENNReal.ofReal (6 * C * (t / s) ^ 2) * ((Nat.factorial 2 : ENNReal) * K.degreeNorm κ s 0)) =
          ENNReal.ofReal (6 * C * (t / s) ^ 2) *
            (((Nat.factorial 2 : ENNReal)⁻¹ * (Nat.factorial 2 : ENNReal)) * K.degreeNorm κ s 0)
          by ac_rfl, hva, one_mul]
      unfold weight
      norm_num only [Nat.zero_add, Nat.cast_zero, zero_add, show (2 : ℝ) / 2 - 2 = -1 by norm_num,
        Real.rpow_neg_one]
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp [ht.ne', hs.ne']
    _ ≤ _ := by
      have hh : weight 0 s * K.degreeNorm κ s 0 ≤ K.normAt κ b s :=
        ENNReal.le_tsum (f := fun n => weight n s * K.degreeNorm κ s n) 0
      exact mul_le_mul_right hh _

private theorem diameter_pair (x : Position) :
    (jetPositionDiameter (![0, x] : Fin 2 → Position) : ℝ) ≤ ‖rgIntegerDisplacement x‖ := by
  have h : jetPositionDiameter (![0,x] : Fin 2 → Position) ≤ ‖rgIntegerDisplacement x‖₊ := by
    unfold jetPositionDiameter
    apply Finset.sup_le
    rintro ⟨i,j⟩ _
    have hn : rgIntegerDisplacement (-x) = -(rgIntegerDisplacement x) := by
      ext <;> simp [rgIntegerDisplacement]
    have hz : rgIntegerDisplacement (0 : Position) = 0 := by simp [rgIntegerDisplacement]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, hn, hz]
  exact NNReal.coe_le_coe.mpr h

private theorem printedSineRow_normAt_le
    (κ b s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u v : Fin 2 → ℂ),
      (preparedParentQuadraticRow (fun w => preparedParentPrintedSineRow (u w) (v w))).normAt κ b s ≤
        ENNReal.ofReal (C * b ^ 2 * ∑ w : Fin 2, (‖u w‖ + ‖v w‖)) := by
  let S : Finset Position := {(-1, -1), 0, (-1, 0), (0, -1)}
  let E := ∑ x ∈ S, jetPositionWeight κ s (![0, x] : Fin 2 → Position)
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)
  refine ⟨(1 + E) / s, by positivity, ?_⟩
  intro u v
  apply (preparedParentQuadraticRow_normAt_le _ κ b s hs).trans
  have hrow (w : Fin 2) : (∑' x : Position, ENNReal.ofReal (jetPositionWeight κ s ![0,x]) *
      ‖preparedParentPrintedSineRow (u w) (v w) x‖ₑ) ≤
      ENNReal.ofReal ((1 + E) * (‖u w‖ + ‖v w‖)) := by
    rw [tsum_eq_sum (s := S) (fun x hx => by
      have h₁ : x ≠ (-1, -1) := fun he => hx (he ▸ by simp [S])
      have h₀ : x ≠ 0 := fun he => hx (he ▸ by simp [S])
      have h₂ : x ≠ (-1, 0) := fun he => hx (he ▸ by simp [S])
      have h₃ : x ≠ (0, -1) := fun he => hx (he ▸ by simp [S])
      simp [preparedParentPrintedSineRow, h₁, h₀, h₂, h₃])]
    calc
      _ ≤ ∑ x ∈ S, ENNReal.ofReal (jetPositionWeight κ s ![0, x] * (‖u w‖ + ‖v w‖)) := by
        apply Finset.sum_le_sum
        intro x _
        rw [ENNReal.ofReal_mul (show 0 ≤ jetPositionWeight κ s ![0,x] from Real.exp_nonneg _)]
        apply mul_le_mul_right
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        unfold preparedParentPrintedSineRow
        have h₁ := norm_add_le (u w) (v w)
        have h₂ : ‖u w + -v w‖ ≤ ‖u w‖ + ‖v w‖ := by simpa only [norm_neg] using norm_add_le (u w) (-v w)
        have h₃ : ‖-u w + v w‖ ≤ ‖u w‖ + ‖v w‖ := by simpa only [norm_neg] using norm_add_le (-u w) (v w)
        have h₄ : ‖-u w + -v w‖ ≤ ‖u w‖ + ‖v w‖ := by simpa only [norm_neg] using norm_add_le (-u w) (-v w)
        split_ifs <;> simp [norm_mul, norm_div] <;>
          linarith only [norm_nonneg (u w), norm_nonneg (v w), h₁, h₂, h₃, h₄]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ =>
          mul_nonneg (show 0 ≤ jetPositionWeight κ s ![0,x] from Real.exp_nonneg _) (by positivity)),
          ← Finset.sum_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one : E ≤ 1 + E) (by positivity))
  refine (mul_le_mul_right (Finset.sum_le_sum (fun w _ => hrow w)) _).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← Finset.mul_sum]
  ring

private theorem printedMassRow_weighted_bound :
    ∃ cap C : ℝ, 0 < cap ∧ 0 < C ∧
      ∀ (D : InfraredShellData) (l : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ cap →
        (∑' x : Position, ENNReal.ofReal (jetPositionWeight κ (infraredScale D l) ![0,x]) *
          ‖preparedParentCarryRow (chartCellSamplingRadius D l)
            preparedParentCarryWhiteOffset (-x)‖ₑ) ≤ ENNReal.ofReal C := by
  obtain ⟨C, c, hC, hc, hrow⟩ := carryRow_weighted_bound
  refine ⟨c / 2, C, by positivity, hC, ?_⟩
  intro D l κ hκ hκc
  let t := infraredScale D l
  let d := chartCellSamplingRadius D l
  have ht : 0 ≤ t := (div_pos D.dStar.property (by positivity)).le
  have htd : t ≤ d := (show t ≤ 2 * t by linarith).trans (le_max_left _ _)
  let W (x : Position) := Real.exp (c / 2 * Real.sqrt (d * momentumNorm (x.1, x.2)))
  let F := preparedParentCarryRow d preparedParentCarryWhiteOffset
  have ⟨hF, _, _, hFmass, _, _⟩ := hrow d (chartCellSamplingRadius_pos D l)
    (chartCellSamplingRadius_lt D l).le
  rw [← (Equiv.neg Position).tsum_eq]
  calc
    _ ≤ ∑' x : Position, ENNReal.ofReal (W x * ‖F x‖) := by
      apply ENNReal.tsum_le_tsum
      intro x
      change ENNReal.ofReal (jetPositionWeight κ t ![0,-x]) * ‖F (-(-x))‖ₑ ≤ _
      rw [neg_neg, ← ofReal_norm, ← ENNReal.ofReal_mul
        (show 0 ≤ jetPositionWeight κ t ![0,-x] from Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      have hx := (diameter_pair (-x)).trans (momentumProductNorm_le (rgIntegerDisplacement (-x)))
      have hn : momentumNorm (rgIntegerDisplacement (-x)) = momentumNorm (x.1, x.2) := by
        simp [momentumNorm, rgIntegerDisplacement]
      rw [hn] at hx
      have hweight := (mul_le_mul_of_nonneg_left hx ht).trans
        (mul_le_mul_of_nonneg_right htd (by unfold momentumNorm; positivity))
      exact mul_le_mul hκc (Real.sqrt_le_sqrt hweight) (by positivity) (by positivity)
    _ = ENNReal.ofReal (∑' x, W x * ‖F x‖) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by dsimp only [W]; positivity) hF).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hFmass

private theorem printedMassRow_normAt_le :
    ∃ cap C : ℝ, 0 < cap ∧ 0 < C ∧
      ∀ (D : InfraredShellData) (l : ℕ) (κ : ℝ), 0 ≤ κ → κ ≤ cap → ∀ (b : ℝ) (c : Fin 2 → ℂ),
        let t := infraredScale D l
        (preparedParentQuadraticRow (fun w x => c w * preparedParentCarryRow
          (chartCellSamplingRadius D l) preparedParentCarryWhiteOffset (-x))).normAt κ b t ≤
          ENNReal.ofReal (C * b ^ 2 / t * ∑ w : Fin 2, ‖c w‖) := by
  obtain ⟨cap, C, hcap, hC, hrow⟩ := printedMassRow_weighted_bound
  refine ⟨cap, C, hcap, hC, ?_⟩
  intro D l κ hκ hκc b c t
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  apply (preparedParentQuadraticRow_normAt_le _ κ b t ht).trans
  have h (w : Fin 2) : (∑' x, ENNReal.ofReal (jetPositionWeight κ t ![0,x]) *
      ‖c w * preparedParentCarryRow (chartCellSamplingRadius D l)
        preparedParentCarryWhiteOffset (-x)‖ₑ) ≤ ENNReal.ofReal C * ENNReal.ofReal ‖c w‖ := by
    simp_rw [enorm_mul, mul_left_comm _ ‖c w‖ₑ, ENNReal.tsum_mul_left]
    rw [ofReal_norm, mul_comm]
    exact mul_le_mul_left (hrow D l κ hκ hκc) _
  refine (mul_le_mul_right (Finset.sum_le_sum (fun w _ => h w)) _).trans_eq ?_
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Both parts of the folded local polynomial have a finite spatial
norm at the receiver. Its fractional mass offset uses the native
sampler, and its sine part has finite support. -/
theorem preparedParentPrintedQuadraticStencil_finiteAt :
    ∃ cap : ℝ, 0 < cap ∧
      ∀ (D : InfraredShellData) (l : ℕ) (κ b : ℝ), 0 ≤ κ → κ ≤ cap →
        ∀ (c : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ),
          (preparedParentPrintedQuadraticStencil D l c v).FiniteAt κ b (infraredScale D l) := by
  obtain ⟨cap, C, hcap, hC, hmass⟩ := printedMassRow_normAt_le
  refine ⟨cap, hcap, ?_⟩
  intro D l κ b hκ hκc c v
  let t := infraredScale D l
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  obtain ⟨P, hP, hsine⟩ := printedSineRow_normAt_le κ b t ht
  unfold preparedParentPrintedQuadraticStencil
  rw [preparedParentQuadraticRow_add]
  exact JetKernel.FiniteAt.add ((hmass D l κ hκ hκc b c).trans_lt ENNReal.ofReal_lt_top)
    ((hsine (fun w => v w 0 + v w 1 - Complex.I * c w)
      (fun w => v w 0 - v w 1)).trans_lt ENNReal.ofReal_lt_top) ht.le

/-- Subtract the printed local polynomial in place of the centered
one. The whole signed change enters the native trim before any norm
is taken. An already irrelevant finite child has zero readout. -/
@[expose] noncomputable def printedPreparedQuadraticCorrection
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) : JetKernel chartCellFermi :=
  open Classical in
  if K.IsIrrelevant then JetKernel.zero chartCellFermi else
    let t := infraredScale D l
    let v := K.localReadout t
    let A := chartTwoStartUnitCandidate D
    let J := preparedParentPrintedQuadraticStencil D l (fun w => (t : ℂ) * v.nu w) v.slope
    @JetKernel.trim chartCellSampler _ ((A.embed l ⟨v.nu, v.slope, 0⟩).add (J.smul (-1))) D l

theorem printedPreparedQuadraticCorrection_irrelevant (D : InfraredShellData)
    (l : ℕ) (K : JetKernel chartCellFermi) :
    (printedPreparedQuadraticCorrection D l K).IsIrrelevant := by
  unfold printedPreparedQuadraticCorrection
  split_ifs
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  · exact @JetKernel.trim_isIrrelevant chartCellSampler _ _ D l

theorem printedPreparedQuadraticCorrection_eq_zero_of_irrelevant (D : InfraredShellData)
    (l : ℕ) {K : JetKernel chartCellFermi} (hK : K.IsIrrelevant) :
    printedPreparedQuadraticCorrection D l K = JetKernel.zero chartCellFermi := by
  simp [printedPreparedQuadraticCorrection, hK]

private theorem quadraticTrim_support (D : InfraredShellData) (k : ℕ) (A : JetKernel chartCellFermi)
      (hA : ∀ n, n ≠ 2 → ∀ a x, A.value n a x = 0) :
      ∀ n, n ≠ 2 → ∀ a x, (@JetKernel.trim chartCellSampler _ A D k).value n a x = 0 := by
    classical
    letI sampler : JetSamplingKernel := chartCellSampler
    intro n hn a x
    have hf : (JetKernel.ofRelative chartCellFermi (A.trimRelativeCoefficients D k)).value n a x = 0 := by
      apply JetKernel.ofRelative_support_pred _ _ (fun {n} _ => n = 2) (by intros; rfl) ?_ n a x hn
      intro d b y hd
      have hfour : A.value 4 = 0 := funext fun a => funext fun x => hA 4 (by decide) a x
      rcases d with _ | _ | _ | _ | d
      · rfl
      · contradiction
      · rfl
      · simp [JetKernel.trimRelativeCoefficients, JetKernel.quarticTrimCoefficient, hfour]
      · rfl
    change (if jetIrrelevantWord a then A.value n a x else 0) + _ = 0
    rw [hf, hA n hn]
    simp

/-- With the degree reserve chosen after the receiving constant, the
native quadratic correction on the common occurrence address costs
at most a fixed multiple of the joined pretrim norm. -/
theorem printedPreparedQuadraticCorrection_joinedNormAt_le (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ B : ℝ, 0 < B ∧ ∀ (b : ℝ), 1 ≤ b → ∀ (j : ℕ) (K : JetKernel chartCellFermi),
        let s := infraredScale D j
        let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
        N < ⊤ →
          wickJoinedNormAt (printedPreparedQuadraticCorrection D (j + 1) K) κ b
            (infraredScale D (j + 1)) ≤ ENNReal.ofReal B * N := by
  classical
  letI sampler : JetSamplingKernel := chartCellSampler
  obtain ⟨c₁, hc₁, htrim⟩ := chartCellSampler_trim_normAt_le
  obtain ⟨c₂, hc₂, hsine⟩ := preparedParentQuadraticStencil_trim_normAt_le
  obtain ⟨c₃, C₃, hc₃, hC₃, hmass⟩ := printedMassRow_normAt_le
  obtain ⟨c₄, hc₄, hcenter⟩ := @sineSlope_trim_finSum_joinedNormAt_gap_le chartCellSampler
  let cap := min c₁ (min c₂ (min (c₃ / Real.sqrt 2) c₄))
  refine ⟨cap, by dsimp only [cap]; positivity, ?_⟩
  intro κ hκ hcap
  have hκ₁ : κ ≤ c₁ := hcap.trans (min_le_left _ _)
  have hκ₂ : κ ≤ c₂ := hcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ₃ : Real.sqrt 2 * κ ≤ c₃ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < Real.sqrt 2)]
    exact hcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ₄ : κ ≤ c₄ :=
    hcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let s₀ := D.dStar.val
  have hs₀ : 0 < s₀ := D.dStar.property
  obtain ⟨T, hT, htrim⟩ := htrim κ hκ hκ₁
  obtain ⟨S, hS, hsine⟩ := hsine κ hκ hκ₂
  obtain ⟨P, hP, hpoint⟩ := printedSineRow_normAt_le κ 1 s₀ hs₀
  obtain ⟨U, hU, hcenter⟩ := hcenter κ hκ hκ₄ chartCellFermi s₀ 1 hs₀ zero_lt_one
  obtain ⟨L, hL, hread⟩ := jetLocalReadout_pretrim_bound κ hκ
  let B₀ := 2 * T * C₃ + S * P * (8 + 2 * s₀) + 4 * U
  refine ⟨B₀ * L, by dsimp only [B₀]; positivity, ?_⟩
  intro b hb j K s N hN
  by_cases hI : K.IsIrrelevant
  · simp [printedPreparedQuadraticCorrection, hI, wickJoinedNormAt, JetKernel.zero]
  let k := j + 1
  let t := infraredScale D k
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hst : t = s / 2 := infraredScale_succ D j
  have ht_s₀ : t ≤ s₀ := infraredScale_le_dStar D k
  have ht_gap : t ≤ s₀ / 2 := by
    rw [hst]
    exact div_le_div_of_nonneg_right (infraredScale_le_dStar D j) zero_le_two
  have hratio : t / s₀ ≤ 1 := (div_le_one hs₀).mpr ht_s₀
  let v := K.localReadout t
  let M := (v.magnitude : ℝ)
  let c w := (t : ℂ) * v.nu w
  let u w := v.slope w 0 + v.slope w 1 - Complex.I * c w
  let r w := v.slope w 0 - v.slope w 1
  let Km := preparedParentQuadraticRow (fun w x => c w * preparedParentCarryRow
    (chartCellSamplingRadius D k) preparedParentCarryWhiteOffset (-x))
  let Ks := preparedParentQuadraticRow (fun w => preparedParentPrintedSineRow (u w) (r w))
  let J := preparedParentPrintedQuadraticStencil D k c v.slope
  let Q := JetKernel.finSum (fun wa : Fin 2 × Fin 2 =>
    (sineSlope chartCellFermi wa.1 wa.2).smul (v.slope wa.1 wa.2))
  let E := JetKernel.localize chartCellFermi t ⟨v.nu, 0, 0⟩
  have hb' := zero_lt_one.trans_le hb
  have hJ : J = Km.add Ks := preparedParentQuadraticRow_add _ _
  have hKmS := hmass D k (Real.sqrt 2 * κ) (by positivity) hκ₃ 1 c
  have hKm : Km.FiniteAt κ 1 t := by
    refine (JetKernel.normAt_le_of_spatialWeight_le Km (ρ := 1) ht.le ?_).trans_lt
      (hKmS.trans_lt ENNReal.ofReal_lt_top)
    have hh : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    simpa using mul_le_mul_of_nonneg_right hh hκ.le
  have hKs : Ks.FiniteAt κ 1 t := by
    obtain ⟨P', _, hP'⟩ := printedSineRow_normAt_le κ 1 t ht
    exact (hP' u r).trans_lt ENNReal.ofReal_lt_top
  have hJE : J.FiniteAt κ 1 t := hJ ▸ hKm.add hKs ht.le
  have hE : E.FiniteAt κ 1 t := JetKernel.localize_finiteAt _ _ _ _ _
  have hQ : Q.FiniteAt κ 1 t := by
    apply (JetKernel.finSum_normAt_le _ κ 1 t ht.le).trans_lt
    apply ENNReal.sum_lt_top.mpr
    intro wa _
    rw [JetKernel.smul_normAt]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (sineSlope_finiteAt _ _ _ _ _ _)
  have he : printedPreparedQuadraticCorrection D k K =
      (Q.trim D k).add (((Km.trim D k).add (Ks.trim D k)).smul (-1)) := by
    unfold printedPreparedQuadraticCorrection
    rw [ite_eq_right hI]
    change ((E.add Q).add (J.smul (-1))).trim D k = _
    rw [JetKernel.trim_add_of_finiteAt (hE.add hQ ht.le) (hJE.smul (-1)) hκ zero_lt_one ht
      D k (chartCellSampler_valid D k), JetKernel.trim_smul,
      JetKernel.trim_add_of_finiteAt hE hQ hκ zero_lt_one ht D k (chartCellSampler_valid D k),
      JetKernel.trim_localize, hJ,
      JetKernel.trim_add_of_finiteAt hKm hKs hκ zero_lt_one ht D k (chartCellSampler_valid D k)]
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.add, JetKernel.zero]
  have hKmt := quadraticTrim_support D k Km (preparedParentQuadraticRow_value_of_ne_two _)
  have hKst := quadraticTrim_support D k Ks (preparedParentQuadraticRow_value_of_ne_two _)
  have hQt := quadraticTrim_support D k Q (by
    intro n hn a x
    simp only [Q, JetKernel.finSum, JetKernel.smul, sineSlope_value_eq_zero_of_ne_two _ _ _ hn,
      mul_zero, Finset.sum_const_zero])
  have hdeg n (hn : n ≠ 2) a x : (printedPreparedQuadraticCorrection D k K).value n a x = 0 := by
    rw [he]
    simp only [JetKernel.add, JetKernel.smul, hKmt n hn, hKst n hn, hQt n hn,
      add_zero, mul_zero]
  have hν (w : Fin 2) : ‖v.nu w‖ ≤ M := by
    exact_mod_cast (Finset.le_sup (f := fun w => ‖v.nu w‖₊) (Finset.mem_univ w)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hv (wa : Fin 2 × Fin 2) : ‖v.slope wa.1 wa.2‖ ≤ M := by
    exact_mod_cast (Finset.le_sup (f := fun wa : Fin 2 × Fin 2 => ‖v.slope wa.1 wa.2‖₊)
      (Finset.mem_univ wa)).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hc (w : Fin 2) : ‖c w‖ ≤ t * M := by
    simpa [c, norm_mul, Real.norm_eq_abs, abs_of_pos ht] using mul_le_mul_of_nonneg_left (hν w) ht.le
  have hc' : (∑ w : Fin 2, ‖c w‖) ≤ 2 * t * M := by
    rw [Fin.sum_univ_two]
    linarith [hc 0, hc 1]
  have hu (w : Fin 2) : ‖u w‖ + ‖r w‖ ≤ (4 + s₀) * M := by
    have h₁ := (norm_sub_le (v.slope w 0 + v.slope w 1) (Complex.I * c w)).trans
      (add_le_add (norm_add_le _ _) (le_of_eq (by rw [norm_mul, Complex.norm_I, one_mul])))
    have h₂ := norm_sub_le (v.slope w 0) (v.slope w 1)
    dsimp only [u, r]
    linarith [hv (w, 0), hv (w, 1), hc w,
      mul_le_mul_of_nonneg_right ht_s₀ (show 0 ≤ M from NNReal.coe_nonneg _)]
  have hu' : (∑ w : Fin 2, (‖u w‖ + ‖r w‖)) ≤ (8 + 2 * s₀) * M := by
    rw [Fin.sum_univ_two]
    linarith [hu 0, hu 1]
  have hV : (∑ wa : Fin 2 × Fin 2, ‖v.slope wa.1 wa.2‖) ≤ 4 * M := by
    simpa using Finset.sum_le_sum (fun wa (_ : wa ∈ Finset.univ) => hv wa)
  have hm' : wickJoinedNormAt (Km.trim D k) κ 1 t ≤ ENNReal.ofReal ((2 * T * C₃) * M) := by
    refine (wickJoinedNormAt_le_normAt_of_degree_le_four _ κ 1 t ht.le
      (fun n hn => hKmt n (by omega))).trans ?_
    refine (htrim D j 1 chartCellFermi Km).trans ((mul_le_mul_right hKmS _).trans ?_)
    rw [← ENNReal.ofReal_mul hT.le]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ C₃ * 1 ^ 2 / t)) hT.le).trans_eq ?_
    field_simp [ht.ne']
  have hs' : wickJoinedNormAt (Ks.trim D k) κ 1 t ≤
      ENNReal.ofReal ((S * P * (8 + 2 * s₀)) * M) := by
    refine (wickJoinedNormAt_le_normAt_of_degree_le_four _ κ 1 t ht.le
      (fun n hn => hKst n (by omega))).trans ?_
    refine (hsine D k s₀ hs₀ ht_gap 1 Ks (preparedParentQuadraticRow_support _)).trans
      ((mul_le_mul_right (hpoint u r) _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hratio hS.le)
      (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ P * 1 ^ 2))
      (by positivity) (by positivity : 0 ≤ S * 1)
    exact h.trans_eq (by ring)
  have hq' : wickJoinedNormAt (Q.trim D k) κ 1 t ≤ ENNReal.ofReal (4 * U * M) := by
    refine (hcenter D k (chartCellSampler_valid D k) ht_gap v.slope).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hratio hU.le) hV (by positivity) (by positivity : 0 ≤ U * 1)).trans_eq
      (by ring)
  have hprep : wickJoinedNormAt (printedPreparedQuadraticCorrection D k K) κ 1 t ≤
      ENNReal.ofReal (B₀ * M) := by
    rw [he]
    refine (wickJoinedNormAt_add_le _ _ _ _ _).trans ?_
    rw [wickJoinedNormAt_neg]
    refine (add_le_add hq' ((wickJoinedNormAt_add_le _ _ _ _ _).trans (add_le_add hm' hs'))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [B₀]
    ring
  have hM : ENNReal.ofReal M ≤ ENNReal.ofReal (L * b⁻¹ ^ 2) * N := by
    dsimp only [M, v]
    rw [hst]
    exact (hread _ K b s hb hs).trans (mul_le_mul_right (pretrimNorm_le_joinedReweight K κ b s hκ.le hs.le) _)
  rw [joinedNormAt_degree_two_reweight _ κ b t hdeg]
  refine (mul_le_mul_right hprep _).trans ?_
  rw [ENNReal.ofReal_mul (by dsimp only [B₀]; positivity), ← mul_assoc]
  refine (mul_le_mul_right hM _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg b),
    ← ENNReal.ofReal_mul (by dsimp only [B₀]; positivity)]
  congr 2
  field_simp [hb'.ne']

end TiltedIsing.Impl.Reference.GMT17Printed
