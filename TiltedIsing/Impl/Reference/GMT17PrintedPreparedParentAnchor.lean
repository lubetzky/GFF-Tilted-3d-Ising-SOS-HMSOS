-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedMomentum
public import TiltedIsing.Impl.Reference.GMT17NativeChartCell
import TiltedIsing.Impl.RG.JetKernelPairing
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Restoring the printed anchor and its two cell starts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory
open scoped ContDiff

private theorem preparedParent_wrapMomentum_mem (k : Momentum) :
    wrapMomentum k ∈ centralCell := by
  have hp : 0 < 2 * Real.pi := by positivity
  have he : -Real.pi + 2 * Real.pi = Real.pi := by ring
  refine ⟨?_, ?_⟩
  · simpa only [wrapMomentum, he] using toIocMod_mem_Ioc hp (-Real.pi) k.1
  · simpa only [wrapMomentum, he] using toIocMod_mem_Ioc hp (-Real.pi) k.2

private theorem preparedParent_wrapMomentum_shift (k : Momentum) :
    ∃ m : Position, k = wrapMomentum k + momentumShift m := by
  let hp : 0 < 2 * Real.pi := by positivity
  refine ⟨(toIocDiv hp (-Real.pi) k.1, toIocDiv hp (-Real.pi) k.2), ?_⟩
  apply Prod.ext
  · simpa [wrapMomentum, momentumShift, zsmul_eq_mul, mul_comm] using
      (toIocMod_add_toIocDiv_zsmul hp (-Real.pi) k.1).symm
  · simpa [wrapMomentum, momentumShift, zsmul_eq_mul, mul_comm] using
      (toIocMod_add_toIocDiv_zsmul hp (-Real.pi) k.2).symm

private theorem preparedParent_densityPeriodization_eq_wrap (f : Momentum → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ u : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |u i|) → infraredUnitChart f u = 0)
    (k : Momentum) :
    jetDensityPeriodization f k = f (wrapMomentum k) := by
  obtain ⟨m, hm⟩ := preparedParent_wrapMomentum_shift k
  have hperiod (q : Momentum) (m : Position) :
      jetDensityPeriodization f (q + momentumShift m) = jetDensityPeriodization f q := by
    have h (t : ℝ) (m : ℤ) :
        (((t + (m : ℝ) * (2 * Real.pi)) / (2 * Real.pi) : ℝ) : UnitAddCircle) =
          ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
      rw [add_div, mul_div_cancel_right₀ _ (by positivity : 2 * Real.pi ≠ 0)]
      simp
    simp only [jetDensityPeriodization, momentumShift, Prod.fst_add, Prod.snd_add]
    simp only [mul_comm (2 * Real.pi), h]
  rw [show jetDensityPeriodization f k = jetDensityPeriodization f (wrapMomentum k) by
    conv_lhs => rw [hm]
    exact hperiod _ _]
  apply jetDensityPeriodization_eq f hf hz
  obtain ⟨h₁, h₂⟩ := preparedParent_wrapMomentum_mem k
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_le.mpr ⟨h₁.1.le, h₁.2⟩) (abs_le.mpr ⟨h₂.1.le, h₂.2⟩)

private theorem preparedParent_positionCharacter_add_momentum (p q : Momentum) (x : Position) :
    positionCharacter (p + q) x = positionCharacter p x * positionCharacter q x := by
  unfold positionCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private theorem preparedParent_positionCharacter_add_site (p : Momentum) (x t : Position) :
    positionCharacter p (x + t) = positionCharacter p x * positionCharacter p t := by
  unfold positionCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  push_cast
  ring

/-- Eliminating the periodic delta for an ordered word agrees with summing
its restored anchor over all physical sites. The normalization per packet
is preserved by the product integral and the anchor Fourier series. -/
theorem preparedParent_torusPairing_hasSum_anchors {j n : ℕ}
    (q : Probe j (n + 1)) (x : Fin (n + 1) → Position) :
    HasSum (fun t : Position =>
      positionCharacter (∑ i, fermiPoint (q.color i)) t *
        ∏ i, packetAt (q.packet i) (x i + t))
      (torusPairing q fun k => ∏ i, positionCharacter (-k i) (x i)) := by
  let A : Momentum := ∑ i, fermiPoint (q.color i)
  let c : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹
  let f (i : Fin (n + 1)) (p : Momentum) := positionCharacter (-p) (x i) * (q.packet i).density p
  let G (p : FreeMomenta n) := ∏ i : Fin n, f i.succ (p i)
  let Q (p : FreeMomenta n) := A - ∑ i, p i
  have hf : ContDiff ℝ ∞ (f 0) := by
    apply ContDiff.mul _ (q.packet 0).smooth
    unfold positionCharacter
    apply ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
    exact (Complex.ofRealCLM.contDiff.comp
      ((contDiff_fst.neg.mul contDiff_const).add (contDiff_snd.neg.mul contDiff_const))).mul
        contDiff_const
  have hz (u : Fin 2 → ℝ) (hu : ∃ i, 1 / 2 ≤ |u i|) : infraredUnitChart (f 0) u = 0 := by
    let p : Momentum := (2 * Real.pi * u 0, 2 * Real.pi * u 1)
    have hzero : (q.packet 0).density p = 0 := by
      by_contra hn
      obtain ⟨h₁, h₂⟩ := allowedModes_abs_lt j ((q.packet 0).supported hn)
      obtain ⟨i, hi⟩ := hu
      have ht (y : ℝ) (hy : 1 / 2 ≤ |y|) : 2 * Real.pi / 3 ≤ |2 * Real.pi * y| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le, Real.pi_pos]
      fin_cases i
      · exact (not_lt_of_ge (ht _ hi)) h₁
      · exact (not_lt_of_ge (ht _ hi)) h₂
    change positionCharacter (-p) (x 0) * (q.packet 0).density p = 0
    rw [hzero, mul_zero]
  have hG : Integrable G volume :=
    Integrable.fintype_prod fun i => (q.packet i.succ).integrable_inverseFourier (x i.succ)
  have hQ : Measurable Q := by
    apply Continuous.measurable
    unfold Q
    fun_prop
  have hN : c ^ n = (((2 * Real.pi : ℝ) : ℂ) ^ (2 * n))⁻¹ := by
    dsimp only [c]
    rw [inv_pow, ← pow_mul]
  have htarget : c ^ n * (∫ p, jetDensityPeriodization (f 0) (Q p) * G p) =
      torusPairing q (fun k => ∏ i, positionCharacter (-k i) (x i)) := by
    rw [hN, torusPairing]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with p
    rw [preparedParent_densityPeriodization_eq_wrap (f 0) hf hz]
    dsimp only [torusConservingMomenta, Q, A]
    rw [← Finset.prod_mul_distrib, Fin.prod_univ_succ]
    rfl
  let F (t : Position) :=
    shellInverseFourierInterpolation (f 0) (-(t.1 : ℝ), -(t.2 : ℝ)) *
      ∫ p : FreeMomenta n,
        Complex.exp (Complex.I * (momentumPairing (Q p) (t.1, t.2) : ℂ)) * G p
  have hF : HasSum F (∫ p, jetDensityPeriodization (f 0) (Q p) * G p) := by
    apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
    exact jetDensity_measure_pairing (f 0) hf hz Q hQ volume G hG
  have H := hF.mul_left (c ^ n)
  rw [htarget] at H
  refine H.congr_fun fun t => ?_
  dsimp only [F]
  have hzero :
      shellInverseFourierInterpolation (f 0) (-(t.1 : ℝ), -(t.2 : ℝ)) =
        packetAt (q.packet 0) (x 0 + t) := by
    unfold shellInverseFourierInterpolation packetAt
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with p
    have hphase : Complex.exp (Complex.I * (momentumPairing p (-(t.1 : ℝ), -(t.2 : ℝ)) : ℂ)) =
        positionCharacter (-p) t := by
      unfold positionCharacter momentumPairing
      congr 1
      simp only [Prod.fst_neg, Prod.snd_neg]
      push_cast
      ring
    rw [hphase, preparedParent_positionCharacter_add_site]
    unfold f
    ring
  have hphase (p : FreeMomenta n) :
      Complex.exp (Complex.I * (momentumPairing (Q p) ((t.1 : ℝ), (t.2 : ℝ)) : ℂ)) * G p =
      positionCharacter A t *
        ∏ i : Fin n, (positionCharacter (-p i) (x i.succ + t) * (q.packet i.succ).density (p i)) := by
    have head : Complex.exp
        (Complex.I * (momentumPairing (Q p) ((t.1 : ℝ), (t.2 : ℝ)) : ℂ)) =
        positionCharacter (Q p) t := by
      unfold positionCharacter momentumPairing
      congr 1
      ring
    rw [head, show Q p = A + ∑ i : Fin n, -(p i) by simp [Q, Finset.sum_neg_distrib, sub_eq_add_neg],
      preparedParent_positionCharacter_add_momentum]
    have hp (S : Finset (Fin n)) :
        positionCharacter (∑ i ∈ S, -(p i)) t = ∏ i ∈ S, positionCharacter (-p i) t := by
      classical
      induction S using Finset.induction_on with
      | empty => simp [positionCharacter]
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, preparedParent_positionCharacter_add_momentum, ih]
    rw [hp Finset.univ]
    simp only [G, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [f]
    rw [preparedParent_positionCharacter_add_site]
    ring
  let g (i : Fin n) (p : Momentum) :=
    positionCharacter (-p) (x i.succ + t) * (q.packet i.succ).density p
  have hInt : (∫ p : FreeMomenta n,
      Complex.exp (Complex.I * (momentumPairing (Q p) (t.1, t.2) : ℂ)) * G p) =
      positionCharacter A t * ∏ i, ∫ p, g i p := by
    calc
      _ = ∫ p : FreeMomenta n, positionCharacter A t * ∏ i, g i (p i) :=
        integral_congr_ae (Filter.Eventually.of_forall hphase)
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        exact integral_fintype_prod_volume_eq_prod g
  rw [hzero, hInt]
  dsimp only [g]
  rw [Fin.prod_univ_succ]
  simp only [packetAt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  dsimp only [c, A]
  ring

/-- Every physical root translation belongs to one of the two
checkerboard starts, with an integral cell translation. -/
def preparedParentCellAnchorEquiv : Fin 2 × Position ≃ Position where
  toFun t := chartCellSite (t.1.castLE (by decide : 2 ≤ 4)) t.2
  invFun x := (⟨(chartSiteParity x).toNat, by unfold chartSiteParity; omega⟩, chartSiteCell x)
  left_inv := by
    rintro ⟨i, y⟩
    apply Prod.ext
    · apply Fin.ext
      change (chartSiteParity (chartCellSite (i.castLE _) y)).toNat = i.val
      rw [chartCellSite_parity]
      simp [Nat.mod_eq_of_lt i.isLt]
    · exact chartSiteCell_cellSite _ _
  right_inv := by
    intro x
    apply chartCellSite_siteCell
    have h : 0 ≤ chartSiteParity x := by unfold chartSiteParity; omega
    have h' : (chartSiteParity x).toNat < 2 := by unfold chartSiteParity; omega
    change chartSiteParity x = (↑((chartSiteParity x).toNat % 2) : ℤ)
    rw [Nat.mod_eq_of_lt h', Int.toNat_of_nonneg h]

/-- The printed anchor sum runs through both cell starts, with the same
signed ordered packet test at every translated word. -/
theorem preparedParent_torusPairing_hasSum_cellAnchors {j n : ℕ}
    (q : Probe j (n + 1)) (x : Fin (n + 1) → Position) :
    HasSum (fun u : Fin 2 × Position =>
      let t := preparedParentCellAnchorEquiv u
      positionCharacter (∑ i, fermiPoint (q.color i)) t *
        ∏ i, packetAt (q.packet i) (x i + t))
      (torusPairing q fun k => ∏ i, positionCharacter (-k i) (x i)) := by
  let F (t : Position) :=
    positionCharacter (∑ i, fermiPoint (q.color i)) t * ∏ i, packetAt (q.packet i) (x i + t)
  have hF : HasSum F (torusPairing q fun k => ∏ i, positionCharacter (-k i) (x i)) :=
    preparedParent_torusPairing_hasSum_anchors q x
  exact (preparedParentCellAnchorEquiv.hasSum_iff (f := F)).mpr hF

end TiltedIsing.Impl.Reference.GMT17Printed
