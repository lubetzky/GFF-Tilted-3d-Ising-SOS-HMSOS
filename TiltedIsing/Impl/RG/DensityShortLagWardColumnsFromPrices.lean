-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagWardFromShellLimits
public import TiltedIsing.Impl.RG.DensityShortLagWardMovingColumns
public import TiltedIsing.Impl.RG.DensityWardSelectedAnchoredShellLimit
import TiltedIsing.Impl.RG.DensityWardSampledColumnRate
import TiltedIsing.Impl.RG.DensityWardAnchoredCalibratedLimit
import TiltedIsing.Impl.RG.DensityWardSampledSeeds
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Finset
open scoped Topology ComplexConjugate

/-- Construct moving columns from the shell limit and the finite-volume prices. -/
theorem movingColumns_of_prices {X : Type*} (Ω : Set X) (d : ℕ → ℝ) (hd : ∀ k, 0 < d k)
    (q : ℕ → ℂ) (qL : ℝ → ℕ → ℂ) (S : ℕ → X → ℂ)
    (SL c0 : ℝ → ℕ → X → ℂ) (c : ℝ → ℕ → ℕ → X → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hq : ∀ t, Tendsto (fun L => qL L t) atTop (𝓝 (q t)))
    (hS : ∀ j p, p ∈ Ω → Tendsto (fun L => SL L j p) atTop (𝓝 (S j p)))
    (hEq : ∀ j p, p ∈ Ω → ∀ᶠ L in atTop,
      SL L j p = c0 L j p + ∑ t ∈ range (j+1), qL L t * c L j t p)
    (h0 : ∀ j p, p ∈ Ω → ∀ᶠ L in atTop, ‖c0 L j p‖ ≤ B * d j)
    (hc : ∀ j t, t ≤ j → ∀ p, p ∈ Ω → ∀ᶠ L in atTop, ‖c L j t p‖ ≤ B * d (j-t)) :
    ∃ B' : ℝ, 0 ≤ B' ∧ ∃ (SL' initialL : ℝ → ℕ → X → ℂ) (columnL : ℝ → ℕ → ℕ → X → ℂ)
      (initial : ℕ → X → ℂ) (column : ℕ → ℕ → X → ℂ),
      (∀ j p, p ∈ Ω → Tendsto (fun L => SL' L j p) atTop (𝓝 (S j p))) ∧
      (∀ j p, p ∈ Ω → Tendsto (fun L => initialL L j p) atTop (𝓝 (initial j p))) ∧
      (∀ j t, t ≤ j → ∀ p, p ∈ Ω →
        Tendsto (fun L => columnL L j t p) atTop (𝓝 (column j t p))) ∧
      (∀ j p, p ∈ Ω → ∀ᶠ L in atTop, SL' L j p = initialL L j p +
        ∑ t ∈ range (j+1), qL L t * columnL L j t p) ∧
      (∀ j p, p ∈ Ω → ∀ᶠ L in atTop, ‖initialL L j p‖ ≤ B' * d j) ∧
      (∀ j t, t ≤ j → ∀ p, p ∈ Ω → ∀ᶠ L in atTop, ‖columnL L j t p‖ ≤ B' * d (j-t)) := by
  classical
  let M (j : ℕ) : ℝ := d j + ∑ t ∈ range (j+1), ‖q t‖ * d (j-t)
  have hM (j : ℕ) : 0 < M j :=
    add_pos_of_pos_of_nonneg (hd j) (Finset.sum_nonneg fun t _ =>
      mul_nonneg (norm_nonneg _) (hd _).le)
  -- the majorant of the limit shell
  have hMaj (j : ℕ) (p : X) (hp : p ∈ Ω) : ‖S j p‖ ≤ B * M j := by
    have hR : Tendsto (fun L => B * d j + ∑ t ∈ range (j+1), ‖qL L t‖ * (B * d (j-t)))
        atTop (𝓝 (B * d j + ∑ t ∈ range (j+1), ‖q t‖ * (B * d (j-t)))) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun t _ => (hq t).norm.mul_const _)
    have hAll : ∀ᶠ L in atTop, ∀ t ∈ range (j+1), ‖c L j t p‖ ≤ B * d (j-t) :=
      (eventually_all_finset _).2 fun t ht =>
        hc j t (Nat.le_of_lt_succ (mem_range.mp ht)) p hp
    have hLe : ∀ᶠ L in atTop, ‖SL L j p‖ ≤
        B * d j + ∑ t ∈ range (j+1), ‖qL L t‖ * (B * d (j-t)) := by
      filter_upwards [hEq j p hp, h0 j p hp, hAll] with L hE hI hC
      rw [hE]
      refine (norm_add_le _ _).trans (add_le_add hI ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun t ht => ?_)))
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _)
    have h := le_of_tendsto_of_tendsto (hS j p hp).norm hR hLe
    refine h.trans_eq ?_
    simp only [M, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  let B₁ : ℝ := B + 1
  have hB₁ : 0 < B₁ := by positivity
  let u (t : ℕ) : ℂ := if q t = 0 then 0 else conj (q t) / (‖q t‖ : ℂ)
  have hu (t : ℕ) : q t * u t = (‖q t‖ : ℂ) := by
    by_cases h : q t = 0
    · simp [u, h]
    · have hn : (‖q t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
      simp only [u, ite_eq_right h]
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  have hun (t : ℕ) : ‖u t‖ ≤ 1 := by
    by_cases h : q t = 0
    · simp [u, h]
    · have hn : ‖q t‖ ≠ 0 := norm_ne_zero_iff.mpr h
      simp [u, h, hn]
  let lam (j : ℕ) (p : X) : ℂ := S j p / ((B₁ * M j : ℝ) : ℂ)
  have hlam (j : ℕ) (p : X) (hp : p ∈ Ω) : ‖lam j p‖ * B₁ ≤ B := by
    have hpos : 0 < B₁ * M j := mul_pos hB₁ (hM j)
    simp only [lam, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    calc ‖S j p‖ * B₁ ≤ (B * M j) * B₁ := mul_le_mul_of_nonneg_right (hMaj j p hp) hB₁.le
      _ = B * (B₁ * M j) := by ring
  let initial (j : ℕ) (p : X) : ℂ := lam j p * ((B₁ * d j : ℝ) : ℂ)
  let column (j t : ℕ) (p : X) : ℂ := lam j p * ((B₁ * d (j-t) : ℝ) : ℂ) * u t
  have hSplit (j : ℕ) (p : X) :
      S j p = initial j p + ∑ t ∈ range (j+1), q t * column j t p := by
    have hpos : ((B₁ * M j : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hB₁ (hM j)).ne'
    have hsum : ∑ t ∈ range (j+1), q t * column j t p =
        lam j p * ((B₁ * ∑ t ∈ range (j+1), ‖q t‖ * d (j-t) : ℝ) : ℂ) := by
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [column]
      rw [show q t * (lam j p * ((B₁ * d (j-t) : ℝ) : ℂ) * u t) =
        lam j p * ((B₁ * d (j-t) : ℝ) : ℂ) * (q t * u t) by ring, hu t]
      push_cast
      ring
    rw [hsum]
    simp only [initial]
    rw [← mul_add, ← Complex.ofReal_add, ← mul_add]
    simp only [lam]
    rw [div_mul_cancel₀ _ hpos]
  have hInitialBound (j : ℕ) (p : X) (hp : p ∈ Ω) : ‖initial j p‖ ≤ B * d j := by
    have hn : ‖((B₁ * d j : ℝ) : ℂ)‖ = B₁ * d j := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos hB₁ (hd j)).le]
    change ‖lam j p * ((B₁ * d j : ℝ) : ℂ)‖ ≤ B * d j
    rw [norm_mul, hn]
    calc ‖lam j p‖ * (B₁ * d j) = (‖lam j p‖ * B₁) * d j := by ring
      _ ≤ B * d j := mul_le_mul_of_nonneg_right (hlam j p hp) (hd j).le
  have hColumnBound (j t : ℕ) (p : X) (hp : p ∈ Ω) : ‖column j t p‖ ≤ B * d (j-t) := by
    have hn : ‖((B₁ * d (j-t) : ℝ) : ℂ)‖ = B₁ * d (j-t) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos hB₁ (hd (j-t))).le]
    change ‖lam j p * ((B₁ * d (j-t) : ℝ) : ℂ) * u t‖ ≤ B * d (j-t)
    rw [norm_mul, norm_mul, hn]
    calc ‖lam j p‖ * (B₁ * d (j-t)) * ‖u t‖ ≤ ‖lam j p‖ * (B₁ * d (j-t)) * 1 :=
          mul_le_mul_of_nonneg_left (hun t) (mul_nonneg (norm_nonneg _)
            (mul_pos hB₁ (hd _)).le)
      _ = (‖lam j p‖ * B₁) * d (j-t) := by ring
      _ ≤ B * d (j-t) := mul_le_mul_of_nonneg_right (hlam j p hp) (hd _).le
  refine ⟨B₁, hB₁.le, SL,
    fun L j p => SL L j p - ∑ t ∈ range (j+1), qL L t * column j t p,
    fun _ j t p => column j t p, initial, column, hS, ?_, ?_, ?_, ?_, ?_⟩
  · intro j p hp
    have h : Tendsto (fun L => SL L j p - ∑ t ∈ range (j+1), qL L t * column j t p) atTop
        (𝓝 (S j p - ∑ t ∈ range (j+1), q t * column j t p)) :=
      (hS j p hp).sub (tendsto_finsetSum _ fun t _ => (hq t).mul_const _)
    have hEq' : S j p - ∑ t ∈ range (j+1), q t * column j t p = initial j p := by
      rw [hSplit j p]; ring
    rwa [hEq'] at h
  · intro j t _ p _
    exact tendsto_const_nhds
  · intro j p _
    exact Eventually.of_forall fun L => by ring
  · intro j p hp
    have h : Tendsto (fun L => SL L j p - ∑ t ∈ range (j+1), qL L t * column j t p) atTop
        (𝓝 (initial j p)) := by
      have h' := (hS j p hp).sub (tendsto_finsetSum (range (j+1))
        fun t _ => (hq t).mul_const (column j t p))
      have hEq' : S j p - ∑ t ∈ range (j+1), q t * column j t p = initial j p := by
        rw [hSplit j p]; ring
      rwa [hEq'] at h'
    have hlt : ‖initial j p‖ < B₁ * d j :=
      (hInitialBound j p hp).trans_lt (mul_lt_mul_of_pos_right (lt_add_one B) (hd j))
    exact (h.norm.eventually (gt_mem_nhds hlt)).mono fun _ hL => hL.le
  · intro j t _ p hp
    exact Eventually.of_forall fun _ => (hColumnBound j t p hp).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hd _).le)


open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
open TiltedIsing.Impl.Reference GMT17Printed GMT20Parameters Packet7R1
open FiniteWindow FiniteWindow.TwoRun FiniteWindow.TwoRun.PlaneContract

/-- Construct the short-lag moving columns using the anchored shell limit and the
quarter-rate prices. -/
theorem selectedWardMovingColumns_of_anchoredRows_and_prices
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Proposition10Input)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    {rNative : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) rNative rho) :
    ∃ d > 0, ∀ {r R : ℝ}, r ≤ d →
    let I := W.weights × DressedSourceParameter s.val b
    let D := packet7C3SelectedChart P
    let c i := packet7InitialRadius (D i) / 2
    ∀ (μ : I → ℤˣ → ℂ → ℕ → ℝ → VectorMeasure (Pos 0 2) ℂ)
      (ν : I → ℤˣ → ℂ → ℕ → VectorMeasure (Pos 0 2) ℂ)
      [∀ i w g j L, IsFiniteMeasure (μ i w g j L).variation]
      [∀ i w g j, IsFiniteMeasure (ν i w g j).variation],
      (∀ i w g, g ∈ ball (0 : ℂ) r → ‖rho i w g‖ < 1 → ∀ j,
        Tendsto (fun L => (μ i w g j L).etvDist (ν i w g j)) atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ n : ℤ × ℤ,
          let p := packet7C3WardPeriodicMode (c i * L) n
          ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar (D i) g L w w
            (Pi.single (-n) 1) (Pi.single n 1) j =
            p8IndexedFourierChildReadout (μ i w g j L)
              (Sum.elim Fin.elim0 fun l => if l = 0 then -p else p)) →
      Packet8ShortLagMovingColumns D rho r R
        (fun i w g j => packet8AnchoredWardShellProfile (c i) (ν i w g j)) := by
  let density := selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10 support hsupport hPrinted
  obtain ⟨d, hd, hDensity⟩ := density.choose_spec.2 P (hs.trans (min_le_right ..))
  obtain ⟨e, he, hPrice⟩ := selectedWardSampledColumn_quarterRate support hsupport hPrinted P hs hDisc
  obtain ⟨f, hf, hAnchor⟩ := selectedWardAnchoredShell_calibratedSampledLimit P
  obtain ⟨k, hk, hSeed⟩ := selectedWardSampledSeeds_eq_nativeUVLimits P
  let δ := min d (min e (min f k))
  refine ⟨δ, lt_min hd (lt_min he (lt_min hf hk)), ?_⟩
  intro r R hr I D c μ ν hμ hν hRows
  have hSub (u : ℝ) (hu : δ ≤ u) : ball (0 : ℂ) r ⊆ ball 0 u := ball_subset_ball (hr.trans hu)
  intro i w g hg hρ
  obtain ⟨C, hC, hPriceAt⟩ := hPrice i w g (hSub e (by dsimp [δ]; simp) hg) hρ.le
  let a : ℂ := (4 * Real.pi^2 : ℝ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity : 0 < (4 * Real.pi^2 : ℝ)).ne'
  have hSeed' := hSeed i g (hSub k (by dsimp [δ]; simp) hg) w w
  let col (birth : Option ℕ) (L : ℝ) (j : ℕ) (p : ℝ × ℝ) :=
    wardSampledReceivingColumn (D i) g L w birth j (-packet8RoundedTransfer L p)
  let sampled (L : ℝ) (j : ℕ) (p : ℝ × ℝ) :=
    let n := packet8RoundedTransfer L p
    let f (m q : ℤ × ℤ) := if q = m then ((packet7C3Parameters (D i)).Z : ℂ)⁻¹ else 0
    ((L : ℂ)^2)⁻¹ * packet7C3WardTestedShellScalar (D i) g L w w (f (-n)) (f n) j
  have hSampled (j : ℕ) (p : ℝ × ℝ) : Tendsto (fun L => sampled L j p) atTop
      (𝓝 (a * packet8AnchoredWardShellProfile (c i) (ν i w g j) p)) := by
    obtain ⟨hVariation, hRead⟩ := hRows i w g hg hρ j
    have hCalibrated := hAnchor i g (hSub f (by dsimp [δ]; simp) hg)
      w j (μ i w g j) (ν i w g j) hVariation hRead p
    simpa only [sampled, a, D, c, packet7C3_bareField_eq_one, Complex.ofReal_one, inv_one,
      one_pow, one_mul] using hCalibrated
  have hPlane (j : ℕ) (p : ℝ × ℝ) : ∀ᶠ L : ℝ in atTop, sampled L j p =
      col none L j p + ∑ t ∈ Finset.range (j+1), nativeFiniteDensity (D i) g w L t * col (some t) L j p := by
    filter_upwards [hSeed'] with L hL
    simpa only [sampled, col, neg_neg] using wardSampledShell_eq_calibratedColumnScalars (D i) g L w j p hL.1
  have hna : 0 ≤ ‖a⁻¹‖ := norm_nonneg _
  apply movingColumns_of_prices (ball 0 R) (fun k => decay (1/4)^k)
    (fun k => pow_pos (decay_pos _) k)
    (fun t => packet7C3ComplexDensity (D i) g t w)
    (fun L t => nativeFiniteDensity (D i) g w L t)
    (fun j p => packet8AnchoredWardShellProfile (c i) (ν i w g j) p)
    (fun L j p => a⁻¹ * sampled L j p) (fun L j p => a⁻¹ * col none L j p)
    (fun L j t p => a⁻¹ * col (some t) L j p) (‖a⁻¹‖ * C) (mul_nonneg hna hC)
  · intro t
    exact hDensity i g (hSub d (by dsimp [δ]; simp) hg) w t
  · intro j p _
    have h := (hSampled j p).const_mul a⁻¹
    rwa [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at h
  · intro j p _
    filter_upwards [hPlane j p] with L hL
    rw [hL, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring
  · intro j p _
    refine (hPriceAt none j (Nat.zero_le j) (fun L => -packet8RoundedTransfer L p)).mono fun L hL => ?_
    change ‖col none L j p‖ ≤ C * decay (1/4)^(j-0) at hL
    rw [Nat.sub_zero] at hL
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hL hna
  · intro j t ht p _
    refine (hPriceAt (some t) j ht (fun L => -packet8RoundedTransfer L p)).mono fun L hL => ?_
    change ‖col (some t) L j p‖ ≤ C * decay (1/4)^(j-t) at hL
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hL hna

end TiltedIsing.Impl.RG.Weak51
