-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceEnergyMoment
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBandError
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceBandReweighting
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.AtTopBot.Field

/-! # Removing the vertical height cutoff

The band cutoff estimate in the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open Filter Topology
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Total variation between the rooted infinite-height law and the actual
rooted band law, in the half-ℓ¹ convention. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceRootBandTV {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (M : ℕ+) : ℝ :=
  (1 / 2 : ℝ) * ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
    |(physicalInterfaceBandRootProbability U β hn φ hφ M I).toReal -
      physicalInterfaceRootProbabilityReal U β hn φ hφ I|

/-- A discrete probability reweighted by a nonnegative factor has total
variation at most `min 1 (2 E |r-1|)`. -/
private theorem discreteProbability_reweightingTV_bound {α : Type*}
    (p r : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hpSum : Summable p) (hpOne : ∑' a, p a = 1)
    (hr : ∀ a, 0 ≤ r a)
    (hpr : Summable (fun a => p a * r a))
    (herr : Summable (fun a => p a * |r a - 1|))
    (m : ℝ) (hmEq : m = ∑' a, p a * r a) (hm : 0 < m) :
    (1 / 2 : ℝ) * ∑' a, |p a * r a / m - p a| ≤
      min 1 (2 * ∑' a, p a * |r a - 1|) := by
  classical
  let q : α → ℝ := fun a => p a * r a / m
  have hq : Summable q := by
    dsimp [q]
    exact hpr.div_const m
  have hqOne : ∑' a, q a = 1 := by
    dsimp [q]
    rw [tsum_div_const]
    have hmsum : 0 < ∑' a, p a * r a := by rw [← hmEq]; exact hm
    rw [← hmEq]
    exact div_self hm.ne'
  have hqNonneg (a : α) : 0 ≤ q a := by
    dsimp [q]
    exact div_nonneg (mul_nonneg (hp a) (hr a)) hm.le
  have hTVFinite : Summable (fun a => |q a - p a|) := by
    have hmajor : Summable (fun a => q a + p a) := hq.add hpSum
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ hmajor
    intro a
    calc
      |q a - p a| ≤ |q a| + |p a| := by
        simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le (q a) 0 (p a)
      _ = q a + p a := by rw [abs_of_nonneg (hqNonneg a), abs_of_nonneg (hp a)]
  have hTVtrivial : (1 / 2 : ℝ) * ∑' a, |q a - p a| ≤ 1 := by
    calc
      _ ≤ (1 / 2 : ℝ) * ∑' a, (q a + p a) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hTVFinite.tsum_le_tsum (fun a => by
          calc
            |q a - p a| ≤ |q a| + |p a| := by
              simpa [sub_zero, zero_sub, abs_neg] using abs_sub_le (q a) 0 (p a)
            _ = q a + p a := by rw [abs_of_nonneg (hqNonneg a), abs_of_nonneg (hp a)])
          (hq.add hpSum)
      _ = 1 := by rw [hq.tsum_add hpSum, hqOne, hpOne]; norm_num
  let f : α → ℝ := fun a => p a * (r a - 1)
  have hf : Summable f := by
    have hdiff : Summable (fun a => p a * r a - p a) := hpr.sub hpSum
    apply hdiff.congr
    intro a
    dsimp [f]
    ring
  have hsumf : ∑' a, f a = m - 1 := by
    have heq : f = fun a => p a * r a - p a := by
      funext a
      dsimp [f]
      ring
    rw [heq]
    calc
      ∑' a, (p a * r a - p a) = (∑' a, p a * r a) - ∑' a, p a :=
        hpr.tsum_sub hpSum
      _ = m - 1 := by rw [← hmEq, hpOne]
  have hdev : |m - 1| ≤ ∑' a, p a * |r a - 1| := by
    let plus : α → ℝ := fun a => p a + p a * |r a - 1|
    let minus : α → ℝ := fun a => p a - p a * |r a - 1|
    have hplus : Summable plus := hpSum.add herr
    have hminus : Summable minus := hpSum.sub herr
    have hupper : ∑' a, p a * r a ≤ ∑' a, plus a := by
      apply hpr.tsum_le_tsum
      · intro a
        dsimp [plus]
        have hrle : r a ≤ 1 + |r a - 1| := by linarith [le_abs_self (r a - 1)]
        nlinarith [mul_le_mul_of_nonneg_left hrle (hp a)]
      · exact hplus
    have hlower : ∑' a, minus a ≤ ∑' a, p a * r a := by
      apply hminus.tsum_le_tsum
      · intro a
        dsimp [minus]
        have hrge : 1 - |r a - 1| ≤ r a := by linarith [neg_abs_le (r a - 1)]
        nlinarith [mul_le_mul_of_nonneg_left hrge (hp a)]
      · exact hpr
    have hplusSum : ∑' a, plus a = 1 + ∑' a, p a * |r a - 1| := by
      dsimp [plus]
      rw [hpSum.tsum_add herr, hpOne]
    have hminusSum : ∑' a, minus a = 1 - ∑' a, p a * |r a - 1| := by
      dsimp [minus]
      rw [hpSum.tsum_sub herr, hpOne]
    have hboundUpper : m ≤ 1 + ∑' a, p a * |r a - 1| := by
      rw [hmEq]
      exact hupper.trans_eq hplusSum
    have hboundLower : 1 - ∑' a, p a * |r a - 1| ≤ m := by
      rw [hmEq]
      exact hminusSum ▸ hlower
    rw [← hsumf]
    apply abs_le.mpr
    constructor
    · linarith [hboundLower, hsumf]
    · linarith [hboundUpper, hsumf]
  have hdeviationBound : 0 ≤ ∑' a, p a * |r a - 1| := by
    exact tsum_nonneg (fun a => mul_nonneg (hp a) (abs_nonneg _))
  have hTVsmall (hsmall : ∑' a, p a * |r a - 1| ≤ (1 / 2 : ℝ)) :
      (1 / 2 : ℝ) * ∑' a, |q a - p a| ≤
        2 * ∑' a, p a * |r a - 1| := by
    have hmLower : (1 / 2 : ℝ) ≤ m := by
      have h := abs_le.mp hdev
      linarith
    have hpoint (a : α) :
        |q a - p a| ≤ (p a / m) * (|r a - 1| + |m - 1|) := by
      have hpdiv : 0 ≤ p a / m := div_nonneg (hp a) hm.le
      have hqform : q a - p a = (p a / m) * (r a - m) := by
        dsimp [q]
        field_simp [hm.ne']
      have htriangle : |r a - m| ≤ |r a - 1| + |m - 1| := by
        calc
          |r a - m| ≤ |r a - 1| + |1 - m| := abs_sub_le _ _ _
          _ = |r a - 1| + |m - 1| := by congr 1; exact abs_sub_comm 1 m
      rw [hqform, abs_mul, abs_of_nonneg hpdiv]
      exact mul_le_mul_of_nonneg_left htriangle hpdiv
    have hsplit : Summable (fun a => p a * |r a - 1| / m) :=
      herr.div_const m
    have hconst : Summable (fun a => p a * |m - 1| / m) := by
      have hs := hpSum.mul_right (|m - 1| / m)
      apply hs.congr
      intro a
      ring
    have hpointSummable : Summable (fun a =>
        (p a / m) * (|r a - 1| + |m - 1|)) := by
      have heq : (fun a => (p a / m) * (|r a - 1| + |m - 1|)) =
          (fun a => p a * |r a - 1| / m + p a * |m - 1| / m) := by
        funext a
        ring
      exact (hsplit.add hconst).congr (fun a => (congrFun heq a).symm)
    calc
        _ ≤ (1 / 2 : ℝ) * ∑' a,
            (p a / m) * (|r a - 1| + |m - 1|) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact hTVFinite.tsum_le_tsum hpoint hpointSummable
        _ = (1 / 2 : ℝ) *
            ((∑' a, p a * |r a - 1|) / m +
              (∑' a, p a * |m - 1|) / m) := by
          congr 1
          rw [show (fun a => (p a / m) * (|r a - 1| + |m - 1|)) =
              (fun a => p a * |r a - 1| / m + p a * |m - 1| / m) by
                funext a; ring]
          rw [Summable.tsum_add hsplit hconst]
          rw [tsum_div_const, tsum_div_const]
        _ = (1 / 2 : ℝ) *
            ((∑' a, p a * |r a - 1| + |m - 1|) / m) := by
          rw [tsum_mul_right, hpOne]
          congr 2
          ring
        _ ≤ 2 * ∑' a, p a * |r a - 1| := by
          have hmpos : 0 < m := hm
          have hnum : (∑' a, p a * |r a - 1| + |m - 1|) ≤
              2 * ∑' a, p a * |r a - 1| := by
            have := hdev
            linarith
          have hrecip : (1 / 2 : ℝ) / m ≤ 1 := by
            rw [div_le_one hmpos]
            linarith [hmLower]
          calc
            (1 / 2 : ℝ) *
                ((∑' a, p a * |r a - 1| + |m - 1|) / m)
              = ((1 / 2 : ℝ) / m) *
                  (∑' a, p a * |r a - 1| + |m - 1|) := by ring
            _ ≤ 1 * (2 * ∑' a, p a * |r a - 1|) :=
              mul_le_mul hrecip hnum (by positivity) (by norm_num)
            _ = 2 * ∑' a, p a * |r a - 1| := by ring
  have hTVtwo : (1 / 2 : ℝ) * ∑' a, |q a - p a| ≤
      2 * ∑' a, p a * |r a - 1| := by
    by_cases hsmall : ∑' a, p a * |r a - 1| ≤ (1 / 2 : ℝ)
    · exact hTVsmall hsmall
    · calc
        _ ≤ 1 := hTVtrivial
        _ ≤ 2 * ∑' a, p a * |r a - 1| := by linarith
  exact le_min hTVtrivial hTVtwo

/-- The normalization of the actual band law is the rooted expectation of
its translate-count factor. This identity is also useful when converting the
ENNReal reweighting formula to real atom masses. -/
private theorem physicalInterfaceBandRatioMeanENN_factorization {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (M : ℕ+)
    (hfinite : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤) :
    physicalInterfaceBandRatioMeanENN U β hn φ hφ M =
      physicalInterfaceBandPartitionENN U β hn φ hφ M /
        (physicalInterfaceRootPartitionENN U β hn φ hφ *
          ((2 * (M : ℕ) : ℕ) : ℝ≥0∞)) := by
  let w : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ :=
    fun I => interfacePerturbedWeight U β hn φ hφ I.1
  let b : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ :=
    fun I => (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞)
  let Z : ℝ≥0∞ := physicalInterfaceRootPartitionENN U β hn φ hφ
  let c : ℝ≥0∞ := ((2 * (M : ℕ) : ℕ) : ℝ≥0∞)
  let B : ℝ≥0∞ := ∑' I, b I * w I
  have hZ : Z = ∑' I, w I := by
    simp [Z, w, physicalInterfaceRootPartitionENN]
  have hZne : Z ≠ 0 := by
    dsimp [Z]
    exact (physicalInterfaceRootPartitionENN_pos U β hn φ hφ).ne'
  have hBP : B = physicalInterfaceBandPartitionENN U β hn φ hφ M := by
    simpa [B, b, w, physicalInterfaceBandPartitionENN] using
      (physicalInterface_band_perturbed_sum U β hn (M : ℕ) φ hφ).symm
  have hcne : c ≠ 0 := by dsimp [c]; positivity
  have hcTop : c ≠ ⊤ := by
    dsimp [c]
    exact ENNReal.coe_ne_top
  have hmean : physicalInterfaceBandRatioMeanENN U β hn φ hφ M =
      B / (Z*c) := by
    unfold physicalInterfaceBandRatioMeanENN physicalInterfaceRootProbability
      physicalInterfaceBandRatioENN
    dsimp [Z, B, w, b, c]
    change (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (w I / Z) * (b I / c)) = B / (Z*c)
    calc
      _ = ∑' I, (b I * w I) / (Z*c) := by
        apply tsum_congr
        intro I
        calc
          (w I / Z) * (b I / c) = (w I * b I) / (Z*c) :=
            (ENNReal.mul_div_mul_comm (c := Z) (d := c)
              (Or.inl hZne) (Or.inl hfinite)).symm
          _ = (b I * w I) / (Z*c) := by rw [mul_comm]
      _ = B / (Z*c) := by
        calc
          (∑' I, (b I * w I) / (Z*c)) =
              ∑' I, (b I * w I) * (Z*c)⁻¹ := by
                apply tsum_congr
                intro I
                exact div_eq_mul_inv _ _
          _ = (∑' I, b I * w I) * (Z*c)⁻¹ := ENNReal.tsum_mul_right
          _ = B / (Z*c) := by rw [← div_eq_mul_inv]
  rw [hmean, ← hBP]

/-- The positive-temperature physical interface law has a uniform band
cutoff estimate on every compact positive slope range. The parameter `s`
records an upper bound for both slope ratios. eq. (6.31) [`eq:interface-height-cutoff-tv`]. -/
def PhysicalInterfaceHeightCutoffTVStatement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) : Prop :=
  ∃ β₀ : ℝ, ∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
      (β : ℝ), β₀ ≤ β →
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ) ≤ s) →
      (((Θ₂ : ℕ) : ℝ) / (n : ℕ) ≤ s) →
      ∀ M : ℕ+,
        physicalInterfaceRootBandTV U β hn φ hφ M ≤
          min 1 (C * (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ))

/-- The band law and the unbounded rooted law are within order `N₀/M` in
total variation. The same constant works for every period, reference surface,
and cutoff in the prescribed compact slope range. -/
theorem physicalInterface_heightCutoffTV {C₀ : ℕ}
    (U : InterfacePerturbation C₀) : PhysicalInterfaceHeightCutoffTVStatement U := by
  obtain ⟨Cm, βm, hCm, hmoment⟩ := physicalInterface_energyMoment U
  obtain ⟨βf, hrootFinite⟩ := physicalInterfaceLaw_rootedFiniteness U
  obtain ⟨βr, hbandLaw⟩ := physicalInterface_band_reweighting U
  refine ⟨max (max βm βf) βr, ?_⟩
  intro s hs
  refine ⟨(4+4*s)*(Cm+1), ?_, ?_⟩
  · positivity
  · intro n Θ₁ Θ₂ hn φ hφ β hβ hΘ₁ hΘ₂ M
    have hβm : βm ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    have hβf : βf ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hfinite : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤ :=
      hrootFinite hn φ hφ β hβf
    have hpositive := physicalInterfaceRootPartitionENN_pos U β hn φ hφ
    have hmomentENN := hmoment hn φ hφ β hβm
    have hareaFinite :
        physicalInterfaceRootAreaExpectationENN U β hn φ hφ ≠ ⊤ := by
      apply ne_top_of_le_ne_top _ hmomentENN
      exact ENNReal.ofReal_ne_top
    have hp := physicalInterfaceRootProbabilityReal_sum_one
      U β hn φ hφ hfinite hpositive
    have hareaSummable := physicalInterfaceRootAreaExpectationENN_finite_realSummable
      U β hn φ hφ hfinite hpositive hareaFinite
    have hareaRealENN := physicalInterfaceRootAreaExpectationENN_eq_of_summable
      U β hn φ hφ hfinite hpositive hareaSummable
    have hareaBoundENN :
        ENNReal.ofReal (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          physicalInterfaceRootProbabilityReal U β hn φ hφ I *
            (TiltedIsing.isingEnergy n I.1.1 : ℝ)) ≤
          ENNReal.ofReal (Cm * torusArea n Θ₁ Θ₂) := by
      rw [← hareaRealENN]
      exact hmomentENN
    have hareaBound :
        (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          physicalInterfaceRootProbabilityReal U β hn φ hφ I *
            (TiltedIsing.isingEnergy n I.1.1 : ℝ)) ≤
          Cm * torusArea n Θ₁ Θ₂ := by
      apply (ENNReal.ofReal_le_ofReal_iff ?_).mp hareaBoundENN
      positivity
    let p : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ :=
      physicalInterfaceRootProbabilityReal U β hn φ hφ
    let r : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ := physicalInterfaceBandRatio M
    have hpNonneg (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : 0 ≤ p I := by
      dsimp [p, physicalInterfaceRootProbabilityReal]
      positivity
    have hrNonneg (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : 0 ≤ r I := by
      dsimp [r, physicalInterfaceBandRatio]
      positivity
    have hareaP : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) := by
      simpa [p] using hareaSummable
    have herr := physicalInterface_band_error_of_areaMoment s hs n Θ₁ Θ₂
      hΘ₁ hΘ₂ M p hpNonneg hp.1 hp.2 hareaP
    have hNpos : 0 < torusArea n Θ₁ Θ₂ := by
      unfold torusArea
      positivity
    have hNone : (1 : ℝ) ≤ torusArea n Θ₁ Θ₂ := by exact_mod_cast hNpos
    have hprPoint (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
        p I * r I ≤ p I + p I * |r I - 1| := by
      have hrle : r I ≤ 1 + |r I - 1| := by
        linarith [le_abs_self (r I - 1)]
      nlinarith [mul_le_mul_of_nonneg_left hrle (hpNonneg I)]
    have hpr : Summable (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ => p I * r I) :=
      Summable.of_nonneg_of_le
        (fun I => mul_nonneg (hpNonneg I) (hrNonneg I)) hprPoint
        (hp.1.add herr.1)
    have hratioReal (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
        (physicalInterfaceBandRatioENN M I).toReal = r I := by
      simp [r, physicalInterfaceBandRatioENN, physicalInterfaceBandRatio,
        ENNReal.toReal_div]
    have hratioTop (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
        physicalInterfaceBandRatioENN M I ≠ ⊤ := by
      unfold physicalInterfaceBandRatioENN
      apply ENNReal.div_ne_top
      · exact ENNReal.coe_ne_top
      · positivity
    have hrootProbReal (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
        physicalInterfaceRootProbability U β hn φ hφ I = ENNReal.ofReal (p I) := by
      let w := interfacePerturbedWeight U β hn φ hφ I.1
      let Z := physicalInterfaceRootPartitionENN U β hn φ hφ
      have hwle : w ≤ Z := ENNReal.le_tsum
        (f := fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
          interfacePerturbedWeight U β hn φ hφ J.1) I
      have hprobLe : physicalInterfaceRootProbability U β hn φ hφ I ≤ 1 := by
        change w / Z ≤ 1
        exact (ENNReal.div_le_iff hpositive.ne' hfinite).2 (by simpa [Z, w] using hwle)
      have hprobFinite : physicalInterfaceRootProbability U β hn φ hφ I ≠ ⊤ :=
        (lt_top_iff_ne_top).mp (lt_of_le_of_lt hprobLe ENNReal.one_lt_top)
      unfold p physicalInterfaceRootProbabilityReal
      rw [← ENNReal.toReal_div]
      exact (ENNReal.ofReal_toReal hprobFinite).symm
    have hmeanENN := physicalInterfaceBandRatioMeanENN_factorization
      U β hn φ hφ M hfinite
    have hBandPos :
        0 < physicalInterfaceBandPartitionENN U β hn φ hφ M := by
      obtain ⟨σ, hσ, hNB⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty
        n Θ₁ Θ₂ (M : ℕ)
      let J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ) := ⟨⟨σ, hσ⟩, hNB⟩
      have hterm : 0 < interfacePerturbedWeight U β hn φ hφ
          (physicalInterfaceBandInclusion J) := by
        unfold interfacePerturbedWeight
        exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      unfold physicalInterfaceBandPartitionENN
      exact lt_of_lt_of_le hterm (ENNReal.le_tsum
        (f := fun K : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ) =>
          interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion K)) J)
    have hBandFinite :
        physicalInterfaceBandPartitionENN U β hn φ hφ M ≠ ⊤ := by
      classical
      letI : Fintype (InterfaceCylinderConfig n Θ₁ Θ₂ (M : ℕ)) :=
        (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ (M : ℕ)).fintype
      letI : Fintype (BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ)) := Fintype.ofFinite _
      unfold physicalInterfaceBandPartitionENN
      rw [tsum_fintype]
      apply ENNReal.sum_ne_top.mpr
      intro J hJ
      unfold interfacePerturbedWeight
      exact ENNReal.ofReal_ne_top
    have hc : ((2 * (M : ℕ) : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hdenNZ :
        (physicalInterfaceRootPartitionENN U β hn φ hφ *
          ((2 * (M : ℕ) : ℕ) : ℝ≥0∞)) ≠ 0 := by
      exact (mul_ne_zero hpositive.ne' hc)
    have hdenTop :
        (physicalInterfaceRootPartitionENN U β hn φ hφ *
          ((2 * (M : ℕ) : ℕ) : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.mul_ne_top hfinite (ENNReal.coe_ne_top)
    have hmeanNonzero :
        physicalInterfaceBandRatioMeanENN U β hn φ hφ M ≠ 0 := by
      rw [hmeanENN]
      exact (ENNReal.div_ne_zero).2 ⟨hBandPos.ne', hdenTop⟩
    have hmeanFinite :
        physicalInterfaceBandRatioMeanENN U β hn φ hφ M ≠ ⊤ := by
      rw [hmeanENN]
      exact ENNReal.div_ne_top hBandFinite hdenNZ
    have hmeanPos : 0 < physicalInterfaceBandRatioMeanENN U β hn φ hφ M :=
      pos_iff_ne_zero.mpr hmeanNonzero
    have hmeanReal :
        (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂, p I * r I) =
          (physicalInterfaceBandRatioMeanENN U β hn φ hφ M).toReal := by
      calc
        _ = ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            (physicalInterfaceRootProbability U β hn φ hφ I *
              physicalInterfaceBandRatioENN M I).toReal := by
                apply tsum_congr
                intro I
                rw [hrootProbReal I]
                rw [ENNReal.toReal_mul]
                rw [ENNReal.toReal_ofReal (hpNonneg I), hratioReal I]
        _ = (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            physicalInterfaceRootProbability U β hn φ hφ I *
              physicalInterfaceBandRatioENN M I).toReal := by
                symm
                apply ENNReal.tsum_toReal_eq
                intro I
                rw [hrootProbReal I]
                exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hratioTop I)
        _ = (physicalInterfaceBandRatioMeanENN U β hn φ hφ M).toReal := rfl
    have hβr : βr ≤ β := le_trans (le_max_right _ _) hβ
    have hbandReweight := hbandLaw hn φ hφ β hβr M
    have hbandAtom (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
        (physicalInterfaceBandRootProbability U β hn φ hφ M I).toReal =
          p I * r I / (physicalInterfaceBandRatioMeanENN U β hn φ hφ M).toReal := by
      rw [hbandReweight I, ENNReal.toReal_div, ENNReal.toReal_mul]
      rw [hrootProbReal I, ENNReal.toReal_ofReal (hpNonneg I), hratioReal I]
    have hmeanVal : 0 < (physicalInterfaceBandRatioMeanENN U β hn φ hφ M).toReal :=
      ENNReal.toReal_pos hmeanNonzero hmeanFinite
    have htv := discreteProbability_reweightingTV_bound p r
      hpNonneg hp.1 hp.2 hrNonneg hpr herr.1
      (physicalInterfaceBandRatioMeanENN U β hn φ hφ M).toReal hmeanReal.symm hmeanVal
    have htv' : physicalInterfaceRootBandTV U β hn φ hφ M ≤
        min 1 (2 * ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          p I * |r I - 1|) := by
      unfold physicalInterfaceRootBandTV
      have heq : (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
          |(physicalInterfaceBandRootProbability U β hn φ hφ M I).toReal -
            physicalInterfaceRootProbabilityReal U β hn φ hφ I|) =
          (fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
            |p I * r I / (physicalInterfaceBandRatioMeanENN U β hn φ hφ M).toReal - p I|) := by
        funext I
        rw [hbandAtom I]
      rw [heq]
      exact htv
    have hδ : (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        p I * |r I - 1|) ≤
        ((4+4*s)/(2*(M : ℕ))) *
          ((∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) + 1) := by
      simpa [p, r] using herr.2
    have hδbound :
        2 * (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
          p I * |r I - 1|) ≤
        ((4+4*s)*(Cm+1)) * (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ) := by
      have hMpos : (0 : ℝ) < (M : ℕ) := by exact_mod_cast M.2
      have hMden : 0 < 2*(M : ℕ) := by positivity
      have hareaNonneg : 0 ≤ torusArea n Θ₁ Θ₂ := by positivity
      have hKnonneg : 0 ≤ 4+4*s := by linarith
      have hsumUpper :
          (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
            p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) + 1 ≤
          (Cm+1) * torusArea n Θ₁ Θ₂ := by
        have hareaBoundP :
            (∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) ≤
            Cm * torusArea n Θ₁ Θ₂ := by simpa [p] using hareaBound
        nlinarith [hareaBoundP, hCm, hNone]
      calc
        _ ≤ 2 * (((4+4*s)/(2*(M : ℕ))) *
            ((∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
              p I * (TiltedIsing.isingEnergy n I.1.1 : ℝ)) + 1)) :=
              mul_le_mul_of_nonneg_left hδ (by norm_num)
        _ ≤ 2 * (((4+4*s)/(2*(M : ℕ))) *
            ((Cm+1) * torusArea n Θ₁ Θ₂)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul_of_nonneg_left hsumUpper (by positivity)
        _ = ((4+4*s)*(Cm+1)) * (torusArea n Θ₁ Θ₂ : ℝ) / (M : ℕ) := by
              field_simp
    exact (htv'.trans (min_le_min_left 1 hδbound))

/-- The deterministic record of the interface and its three successive
Tetris images. Keeping the interface as the first field makes this record
faithful to the rooted carrier. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceRootSortingHistory {n Θ₁ Θ₂ : ℕ+}
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :=
  (I, tetris 2 I.1.1, tetris 1 (tetris 2 I.1.1),
    tetris 0 (tetris 1 (tetris 2 I.1.1)))

/-- The sorting-history record is a bijective reindexing of the rooted
interface carrier, since its first field is the interface itself. -/
def physicalInterfaceRootSortingHistoryEquiv {n Θ₁ Θ₂ : ℕ+} :
    PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      Set.range (physicalInterfaceRootSortingHistory (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) :=
  Equiv.ofInjective _ (by
    intro I J h
    exact congrArg Prod.fst h)

/-- The band-law atom mass transported to deterministic sorting histories. -/
def physicalInterfaceSortingHistoryBandMass {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (M : ℕ+) (H : Set.range
      (physicalInterfaceRootSortingHistory (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))) : ℝ :=
  (physicalInterfaceBandRootProbability U β hn φ hφ M
    (physicalInterfaceRootSortingHistoryEquiv.symm H)).toReal

/-- The unbounded rooted atom mass transported to deterministic sorting
histories. -/
def physicalInterfaceSortingHistoryMass {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (H : Set.range
      (physicalInterfaceRootSortingHistory (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂))) : ℝ :=
  physicalInterfaceRootProbabilityReal U β hn φ hφ
    (physicalInterfaceRootSortingHistoryEquiv.symm H)

/-- Total variation between the band and unbounded sorting-history laws. -/
def physicalInterfaceSortingHistoryBandTV {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (M : ℕ+) : ℝ :=
  (1/2 : ℝ) * ∑' H : Set.range
    (physicalInterfaceRootSortingHistory (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)),
    |physicalInterfaceSortingHistoryBandMass U β hn φ hφ M H -
      physicalInterfaceSortingHistoryMass U β hn φ hφ H|

/-- The total-variation estimate is unchanged for the joint deterministic
sorting history, because its carrier is the rooted interface carrier
reindexed by the interface-containing history record. -/
theorem physicalInterfaceSortingHistoryBandTV_eq_rootTV {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (M : ℕ+) :
    physicalInterfaceSortingHistoryBandTV U β hn φ hφ M =
      physicalInterfaceRootBandTV U β hn φ hφ M := by
  unfold physicalInterfaceSortingHistoryBandTV physicalInterfaceSortingHistoryBandMass
    physicalInterfaceSortingHistoryMass physicalInterfaceRootBandTV
  let e : PhysicalInterfaceRoot n Θ₁ Θ₂ ≃
      Set.range (physicalInterfaceRootSortingHistory (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) :=
    physicalInterfaceRootSortingHistoryEquiv (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
  change (1/2 : ℝ) * ∑' H : Set.range
      (physicalInterfaceRootSortingHistory (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)),
      |(physicalInterfaceBandRootProbability U β hn φ hφ M (e.symm H)).toReal -
        physicalInterfaceRootProbabilityReal U β hn φ hφ (e.symm H)| = _
  rw [← e.symm.tsum_eq (fun I =>
    |(physicalInterfaceBandRootProbability U β hn φ hφ M I).toReal -
      physicalInterfaceRootProbabilityReal U β hn φ hφ I|)]

/-- The cutoff convergence clause for the joint sorting history. Along any
sequence with `M_n/n² → ∞`, equivalently `n²/M_n → 0`, the history laws have
the same limit as the unbounded rooted laws. A compact slope range bounds
`N₀/n²`, so the quantitative estimate above implies this assertion.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def PhysicalInterfaceCutoffLimitStatement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) : Prop :=
  ∃ β₀ : ℝ, ∀ s : ℝ, 0 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (n Θ₁ Θ₂ : ℕ → ℕ+) (hn : ∀ k, 3 ≤ (n k : ℕ))
      (φ : ∀ k, TorusTiling (n k) (Θ₁ k) (Θ₂ k))
      (hφ : ∀ k, φ k ∈ gammaCompatible (n k) (Θ₁ k) (Θ₂ k))
      (M : ℕ → ℕ+),
      (∀ k, ((Θ₁ k : ℕ) : ℝ) / (n k : ℕ) ≤ s) →
      (∀ k, ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ) ≤ s) →
      Tendsto (fun k : ℕ => ((n k : ℕ) : ℝ)^2 / (M k : ℕ)) atTop (𝓝 0) →
      ∀ β : ℝ, β₀ ≤ β →
        Tendsto (fun k => physicalInterfaceSortingHistoryBandTV U β
          (hn k) (φ k) (hφ k) (M k)) atTop (𝓝 0)

/-- The interface cutoff estimate gives convergence of the deterministic
joint sorting history whenever `M_n/n²` tends to infinity. -/
theorem physicalInterface_cutoffLimit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    PhysicalInterfaceCutoffLimitStatement U := by
  obtain ⟨β₀, hcutoff⟩ := physicalInterface_heightCutoffTV U
  refine ⟨β₀, ?_⟩
  intro s hs
  obtain ⟨C, hC, hbound⟩ := hcutoff s hs
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ hn φ hφ M hΘ₁ hΘ₂ hscale β hβ
  have hupper : Tendsto (fun k : ℕ => C*(1+2*s) *
      (((n k : ℕ) : ℝ)^2 / (M k : ℕ))) atTop (𝓝 0) :=
    by simpa using hscale.const_mul (C*(1+2*s))
  apply squeeze_zero (fun k => ?_) (fun k => ?_) hupper
  · rw [physicalInterfaceSortingHistoryBandTV_eq_rootTV]
    unfold physicalInterfaceRootBandTV
    apply mul_nonneg (by norm_num)
    exact tsum_nonneg (fun _ => abs_nonneg _)
  · have hTV := hbound (hn k) (φ k) (hφ k) β hβ
      (hΘ₁ k) (hΘ₂ k) (M k)
    rw [physicalInterfaceSortingHistoryBandTV_eq_rootTV]
    have hmin := le_trans hTV (min_le_right 1 _)
    have hnpos : 0 < ((n k : ℕ) : ℝ) := by exact_mod_cast (n k).2
    have htheta1 : (Θ₁ k : ℝ) ≤ s * (n k : ℝ) :=
      (div_le_iff₀ hnpos).mp (hΘ₁ k)
    have htheta2 : (Θ₂ k : ℝ) ≤ s * (n k : ℝ) :=
      (div_le_iff₀ hnpos).mp (hΘ₂ k)
    have harea : (torusArea (n k) (Θ₁ k) (Θ₂ k) : ℝ) ≤
        (1+2*s) * ((n k : ℕ) : ℝ)^2 := by
      unfold torusArea
      push_cast
      have hmul1 := mul_le_mul_of_nonneg_left htheta1 hnpos.le
      have hmul2 := mul_le_mul_of_nonneg_left htheta2 hnpos.le
      nlinarith
    have hMpos : 0 < ((M k : ℕ) : ℝ) := by exact_mod_cast (M k).2
    have hareaDiv :
        (torusArea (n k) (Θ₁ k) (Θ₂ k) : ℝ) / (M k : ℕ) ≤
          (1+2*s) * ((n k : ℕ) : ℝ)^2 / (M k : ℕ) :=
      div_le_div_of_nonneg_right harea hMpos.le
    calc
      _ ≤ C * (torusArea (n k) (Θ₁ k) (Θ₂ k) : ℝ) / (M k : ℕ) := hmin
      _ = C * ((torusArea (n k) (Θ₁ k) (Θ₂ k) : ℝ) / (M k : ℕ)) := by ring
      _ ≤ C * ((1+2*s) * ((n k : ℕ) : ℝ)^2 / (M k : ℕ)) :=
        mul_le_mul_of_nonneg_left hareaDiv hC.le
      _ = C*(1+2*s) * (((n k : ℕ) : ℝ)^2 / (M k : ℕ)) := by ring

/-! **Statement — `eq:interface-height-cutoff-tv` and
`prop:physical-interface-law#cutoff-limit`**
(eq. (6.31) [`eq:interface-height-cutoff-tv`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]).

Verbatim Lean statements:

```lean
theorem physicalInterface_heightCutoffTV {C₀ : ℕ}
    (U : InterfacePerturbation C₀) : PhysicalInterfaceHeightCutoffTVStatement U

theorem physicalInterface_cutoffLimit {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    PhysicalInterfaceCutoffLimitStatement U
```

* Admissible contact perturbation: `U` is the sole outer argument in both declarations.
* Sufficiently large inverse temperature: the cutoff statement chooses `β₀` before slope, torus,
  sector, and cutoff data; the history-limit statement inherits that same threshold.
* Compact positive slope range: `s ≥ 0` bounds both ratios `Θᵢ/n`; the cutoff constant is chosen
  after `s` and before torus and band data.
* Quantitative conclusion: `physicalInterfaceRootBandTV` is at most
  `min 1 (C N₀/M)`, with `N₀ = torusArea n Θ₁ Θ₂`.
* Deterministic history: `physicalInterfaceRootSortingHistory` records the interface and its three
  successive Tetris images; its first field makes it a bijective reindexing of the rooted carrier.
* Joint-history conclusion: the history total variation equals the interface total variation,
  and tends to zero whenever `n²/M → 0` (equivalently `M/n² → ∞`). On a compact slope range,
  `N₀/n²` stays bounded, so this is the source cutoff criterion.
```
-/

end
end TiltedIsing.Impl.Transfer
