-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticTransport
import all TiltedIsing.Impl.Reference.GMT17NativeChartStencil
import Mathlib.Tactic

/-! # Checkerboard kinetic localization under changes of cell representatives

The folded symbol is the native physical sine symbol times the
relative sublattice phase. A lattice reanchoring cannot remove the
phase from both directions.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

/-- The relative phase and the dual map of the checkerboard cell give
the exact symbol of the native kinetic insertion at conserving momenta. -/
theorem chartCellKineticSymbol_factor (ω : Fin 2) (z : ℂ) (q : ℝ × ℝ) :
    chartCellKineticSymbol ω z q =
      Complex.exp (((chartCellMomentum q).1 : ℂ) * Complex.I) *
        (chartNativeUnit ω 0 * z * (Real.sin (chartCellMomentum q).1 : ℂ) +
         chartNativeUnit ω 1 * z * (Real.sin (chartCellMomentum q).2 : ℂ)) := by
  let p := chartCellMomentum q
  have h0 : positionCharacter (-q) 0 = 1 := by simp [positionCharacter]
  have h11 : positionCharacter (-q) (-1, -1) = Complex.exp ((p.1 : ℂ) * Complex.I * 2) := by
    unfold positionCharacter
    congr 1
    simp [p, chartCellMomentum]
    ring
  have h01 : positionCharacter (-q) (0, -1) =
      Complex.exp ((p.1 : ℂ) * Complex.I) * Complex.exp ((-p.2 : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    unfold positionCharacter
    congr 1
    simp [p, chartCellMomentum]
    ring
  have h10 : positionCharacter (-q) (-1, 0) =
      Complex.exp ((p.1 : ℂ) * Complex.I) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    unfold positionCharacter
    congr 1
    simp [p, chartCellMomentum]
    ring
  have hsin (t : ℝ) :
      Complex.I / 2 * (Complex.exp ((-t : ℝ) * Complex.I) -
        Complex.exp ((t : ℝ) * Complex.I)) = (Real.sin t : ℂ) := by
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring_nf
    norm_num [Complex.I_sq]
  have he0 : Complex.exp ((p.1 : ℂ) * Complex.I) *
      Complex.exp ((-p.1 : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have he1 : Complex.exp ((p.1 : ℂ) * Complex.I) *
      Complex.exp ((p.1 : ℂ) * Complex.I) = Complex.exp ((p.1 : ℂ) * Complex.I * 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [chartCellKineticSymbol_eq, h0, h11, h01, h10, ← he0, ← he1]
  change _ = Complex.exp ((p.1 : ℂ) * Complex.I) *
    (chartNativeUnit ω 0 * z * (Real.sin p.1 : ℂ) +
     chartNativeUnit ω 1 * z * (Real.sin p.2 : ℂ))
  rw [← hsin p.1, ← hsin p.2]
  simp only [Complex.ofReal_neg]
  ring

/-- The symbol under an integer shift of the relative cell representative. -/
noncomputable def chartReanchoredKineticSymbol (ω : Fin 2) (z : ℂ) (b : Position)
    (q : ℝ × ℝ) : ℂ :=
  positionCharacter (-q) b * chartCellKineticSymbol ω z q

private theorem chartReanchoredKineticSymbol_path (ω a : Fin 2) (z : ℂ)
    (b : Position) (t : ℝ) :
    let q := if a = 0 then (t, t) else (t, -t)
    let k : ℤ := if a = 0 then 1 - b.1 - b.2 else b.2 - b.1
    chartReanchoredKineticSymbol ω z b q =
      Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) *
        (chartNativeUnit ω a * z * (Real.sin t : ℂ)) := by
  fin_cases a
  · have hp : chartCellMomentum (t, t) = (t, 0) := by
      apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
    simp only [Fin.isValue, Fin.zero_eta, ite_true, chartReanchoredKineticSymbol,
      chartCellKineticSymbol_factor, hp, Real.sin_zero, Complex.ofReal_zero, mul_zero, add_zero]
    unfold positionCharacter
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    simp
    ring
  · have hp : chartCellMomentum (t, -t) = (0, t) := by
      apply Prod.ext <;> dsimp [chartCellMomentum] <;> ring
    change chartReanchoredKineticSymbol ω z b (t, -t) =
      Complex.exp (((((b.2 - b.1 : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) *
        (chartNativeUnit ω 1 * z * (Real.sin t : ℂ))
    simp only [chartReanchoredKineticSymbol, chartCellKineticSymbol_factor, hp, Real.sin_zero, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, one_mul, zero_add]
    congr 2
    simp [positionCharacter]
    ring_nf

private theorem chartReanchoredKineticSymbol_not_odd_on_path
    (ω a : Fin 2) (z : ℂ) (hz : z ≠ 0) (b : Position)
    (hk : (if a = 0 then 1 - b.1 - b.2 else b.2 - b.1 : ℤ) ≠ 0)
    {d : ℝ} (hd : 0 < d) :
    ∃ t : ℝ, |t| < d ∧
      let q := if a = 0 then (t, t) else (t, -t)
      chartReanchoredKineticSymbol ω z b q + chartReanchoredKineticSymbol ω z b (-q) ≠ 0 := by
  let k : ℤ := if a = 0 then 1 - b.1 - b.2 else b.2 - b.1
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  let t := min (d / 2) (Real.pi / (2 * (1 + |(k : ℝ)|)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htd : |t| < d := by rw [abs_of_pos ht]; exact (min_le_left _ _).trans_lt (by linarith)
  have htb : t ≤ Real.pi / (2 * (1 + |(k : ℝ)|)) := min_le_right _ _
  have hb := (le_div_iff₀ (show 0 < 2 * (1 + |(k : ℝ)|) by positivity)).mp htb
  have htπ : t < Real.pi := by
    nlinarith [mul_nonneg ht.le (abs_nonneg (k : ℝ)), Real.pi_pos]
  have hkπ : |(k : ℝ) * t| < Real.pi := by
    rw [abs_mul, abs_of_pos ht]
    nlinarith [Real.pi_pos]
  have hst : (Real.sin t : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne'
  have hsk : (Real.sin ((k : ℝ) * t) : ℂ) ≠ 0 := by
    exact_mod_cast mt ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hkπ).1
      (abs_lt.mp hkπ).2).mp) (mul_ne_zero hkr ht.ne')
  have hu : chartNativeUnit ω a ≠ 0 := by
    fin_cases ω <;> fin_cases a <;> norm_num [chartNativeUnit, Complex.I_ne_zero]
  refine ⟨t, htd, ?_⟩
  have hq : -(if a = 0 then (t, t) else (t, -t) : ℝ × ℝ) =
      if a = 0 then (-t, -t) else (-t, -(-t)) := by split <;> rfl
  dsimp only
  rw [hq, chartReanchoredKineticSymbol_path, chartReanchoredKineticSymbol_path]
  change Complex.exp ((((k : ℝ) * t : ℝ) : ℂ) * Complex.I) * _ +
      Complex.exp ((((k : ℝ) * -t : ℝ) : ℂ) * Complex.I) * _ ≠ 0
  rw [mul_neg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, Real.sin_neg]
  push_cast [-Complex.ofReal_sin]
  convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
    (mul_ne_zero hsk (mul_ne_zero hu (mul_ne_zero hz hst))) using 1
  ring

/-- No integer choice of relative checkerboard representative makes the
native conserving kinetic symbol agree with an odd symbol on a slow box.
Oddness is preserved by a linear change of the cell momentum coordinates. -/
theorem chartReanchoredKineticSymbol_ne_odd_germ (ω : Fin 2) {z : ℂ} (hz : z ≠ 0)
    (b : Position) (f : (ℝ × ℝ) → ℂ) (hf : ∀ q, f (-q) = -f q)
    {d : ℝ} (hd : 0 < d) :
    ¬ ∀ q : ℝ × ℝ, |q.1| < d → |q.2| < d →
      chartReanchoredKineticSymbol ω z b q = f q := by
  have h (a : Fin 2)
      (hk : (if a = 0 then 1 - b.1 - b.2 else b.2 - b.1 : ℤ) ≠ 0) :
      ∃ q : ℝ × ℝ, |q.1| < d ∧ |q.2| < d ∧
        chartReanchoredKineticSymbol ω z b q + chartReanchoredKineticSymbol ω z b (-q) ≠ 0 := by
    obtain ⟨t, ht, hn⟩ := chartReanchoredKineticSymbol_not_odd_on_path ω a z hz b hk hd
    fin_cases a
    · exact ⟨(t, t), ht, ht, hn⟩
    · exact ⟨(t, -t), ht, by simpa only [abs_neg] using ht, hn⟩
  have hn : 1 - b.1 - b.2 ≠ 0 ∨ b.2 - b.1 ≠ 0 := by omega
  obtain ⟨q, hq₁, hq₂, hsum⟩ := hn.elim
    (fun h₀ => h 0 (by simpa using h₀))
    (fun h₁ => h 1 (by simpa using h₁))
  intro he
  apply hsum
  rw [he q hq₁ hq₂, he (-q) (by simpa using hq₁) (by simpa using hq₂), hf, add_neg_cancel]

end TiltedIsing.Impl.Reference.GMT17Native
