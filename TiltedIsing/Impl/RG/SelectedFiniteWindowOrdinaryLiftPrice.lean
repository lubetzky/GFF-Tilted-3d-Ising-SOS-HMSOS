-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftCompactMoment
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedShellStep

/-! # Field-unit prices for the signed ordinary window lift -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters

private theorem finiteWindow_ordinaryDilationFactor_weight
    {s b : ℝ} (hs : 0 < s) (hb : 0 < b) {r k : ℕ}
    (hr : 0 < r) (hk : k ≤ 2*r) :
    let d := (-(s / b)) ^ ((4*r-2*k)/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))
    ENNReal.ofReal ((s/b)^k * (b^2)^r) * ‖d‖ₑ = ENNReal.ofReal (s^2) := by
  intro d
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  have hp : (4*r-2*k)/2 = 2*r-k := by omega
  have hv : 2*r-1+1 = 2*r := by omega
  have hk' : k+(2*r-k) = 2*r := Nat.add_sub_of_le hk
  have hsb : 0 < s/b := div_pos hs hb
  have hDiv : (s/b)^(2*r) * (b^2)^r = (s^2)^r := by
    rw [← pow_mul, ← mul_pow, div_mul_cancel₀ _ hb.ne', pow_mul]
  have hScale : (s^2)^(2*r) * (s⁻¹^2)^(2*r-1) = s^2 := by
    have hV : (s^2)^(2*r) = (s^2)^(2*r-1) * s^2 :=
      (congrArg ((s^2) ^ ·) hv.symm).trans (pow_succ _ _)
    rw [hV, inv_pow, inv_pow, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hs.ne')), one_mul]
  calc
    _ = ((s/b)^k * (b^2)^r) * ((s/b)^(2*r-k) * ((s^2)^r * (s⁻¹^2)^(2*r-1))) := by
      simp only [d, hp, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
        abs_of_pos hsb, abs_of_pos hs, abs_of_pos (inv_pos.mpr hs)]
    _ = ((s/b)^(2*r) * (b^2)^r) * ((s^2)^r * (s⁻¹^2)^(2*r-1)) := by
      have hPow : (s/b)^(2*r) = (s/b)^k * (s/b)^(2*r-k) :=
        (congrArg ((s/b) ^ ·) hk'.symm).trans (pow_add _ _ _)
      rw [hPow]
      ring
    _ = _ := by rw [hDiv, ← mul_assoc, ← pow_add, ← two_mul, hScale]

/-- The ordinary coefficient vanishes in degrees exceeding the bare
slot count. The signed lift keeps this support at every cutoff. -/
theorem finiteWindow_ordinaryLift_eq_zero_of_degree_gt
    {f : ℕ} (w : Window) (r : ℕ) (h : 4*r < f)
    (β : Fin f → Bool × Bool) (o : Slots f 0) :
    (lift w r Fin.elim0 β o).plane = 0 := by
  have hc : referenceUV_bareSelections r 0 f = ∅ :=
    referenceUV_bareSelections_eq_empty_of_degree_gt (by omega)
  have hz (η : Fin 0 → Bool) (α : Fin f → Bool × Bool) (j : Slots f 0) :
      ordered w r η α j = 0 := by
    haveI : IsEmpty {i // i ∈ referenceUV_bareSelections r 0 f} :=
      ⟨fun i => by simpa only [hc, Finset.notMem_empty] using i.property⟩
    simp [ordered]
  simp [lift, referenceUV_symmetrizeCoefficient, hz, treeLift, VectorMeasure.withDensity_zero]

/-- In native field and coupling units, the second-moment majorant
retains the full prescribed degree and order prices. Its prefactor is
independent of the degree, cutoff and physical period. -/
theorem finiteWindow_ordinaryLiftMoment_nativePrice_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ γ > 0, ∃ C > 0,
      ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ K →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          ∀ (r k : ℕ), 0 < r → 0 < k →
          ∀ (β : Fin (2*k) → Bool × Bool) (o i j : Slots (2*k) 0),
          let s := packet7InitialRadius D / 2
          let b := (packet7C3Parameters D).sqrtDisc
          let μ := (lift ⟨D,L,hL,N⟩ r Fin.elim0 β o).plane
          ENNReal.ofReal (a^(2*k) * (s/b)^k * (γ*b^2)^r) *
            (∫⁻ x, ENNReal.ofReal (‖x i - x j‖^2) ∂μ.variation) ≤
              ENNReal.ofReal (C * (max 1 s⁻¹)^2 * s^2) := by
  obtain ⟨γ,hγ,C,hC,H⟩ := finiteWindow_ordinaryLiftMoment_tail_on_compact K hK hpos a ha
  refine ⟨γ,hγ,C,hC,?_⟩
  intro D hWidth
  filter_upwards [H D hWidth] with L hL
  intro hLp
  filter_upwards [hL hLp] with N hSeed r k hr hk β o i j
  intro s b μ
  by_cases hf : k ≤ 2*r
  · have hs : 0 < s := hpos hWidth
    have hb : 0 < b := (packet7C3Parameters D).sqrtDisc_pos
    have hBudget := hSeed r (2*k) hr (by omega) (even_two_mul k) β o i j
    let w := ENNReal.ofReal ((s/b)^k * (b^2)^r)
    have hScale := finiteWindow_ordinaryDilationFactor_weight hs hb hr hf
    dsimp only at hBudget hScale
    calc
      _ = w * (ENNReal.ofReal (a^(2*k) * γ^r) *
          (∫⁻ x, ENNReal.ofReal (‖x i - x j‖^2) ∂μ.variation)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (s/b)^k * (b^2)^r), mul_pow]
        congr 2
        ring
      _ ≤ w * _ := mul_le_mul' le_rfl hBudget
      _ = _ := by
        rw [mul_left_comm, show w * _ = ENNReal.ofReal (s^2) from hScale,
          ← ENNReal.ofReal_mul (by positivity)]
  · have hzero : μ = 0 := finiteWindow_ordinaryLift_eq_zero_of_degree_gt _ r (by omega) β o
    simp [hzero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
