-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredCarry
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
import TiltedIsing.Impl.RG.JetKernelWeights
import Mathlib.Tactic

/-! # Spatial reserve for the half-scale self-contraction output -/

public section

namespace TiltedIsing.Impl.RG

/-- A single larger source-anchored spatial weight pays for the two
half-scale position weights and the marginal output's first moment.
The moment occurs only for two retained fields with zero jet order
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRemainderSpatial_half_le {κ κa : ℝ}
    (hκ : 0 ≤ κ) (hpos : 0 < κ + κa) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → ∀ i : SourceRGRawSourceIndex,
      jetPositionWeight κ (s / 2) i.2.2 *
        jetPositionWeight κa (s / 2) (Fin.cons 0 i.2.2) *
        (if i.1 + jetWordOrder i.2.1 = 0 then
          (s / 2) * ∑ l, ‖rgIntegerDisplacement (i.2.2 l)‖ else 1) ≤
        C * jetPositionWeight (κ + κa) s (Fin.cons 0 i.2.2) := by
  obtain ⟨B, hB, hb⟩ := jetPositionWeight_scale_moment (κ + κa) hpos
  refine ⟨2 * B, by positivity, ?_⟩
  intro s hs i
  let x := i.2.2
  let y : Fin ((2 * i.1 + 2) + 1) → ℤ × ℤ := Fin.cons 0 x
  let t := s / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hts : 2 * t ≤ s := by dsimp [t]; linarith
  have hy : x = y ∘ Fin.succ := by
    funext j
    simp [y]
  have hx : jetPositionWeight κ t x ≤ jetPositionWeight κ t y := by
    rw [hy]
    exact jetPositionWeight_comap_le y Fin.succ hκ ht
  have hw : jetPositionWeight κ t x * jetPositionWeight κa t y ≤
      jetPositionWeight (κ + κa) t y := by
    calc
      _ ≤ jetPositionWeight κ t y * jetPositionWeight κa t y :=
        mul_le_mul_of_nonneg_right hx (Real.exp_nonneg _)
      _ = _ := by simp only [jetPositionWeight, ← Real.exp_add, add_mul]
  have hdist (l : Fin (2 * i.1 + 2)) :
      ‖rgIntegerDisplacement (x l)‖ ≤ (jetPositionDiameter y : ℝ) := by
    have hh : ‖rgIntegerDisplacement (x l)‖₊ ≤ jetPositionDiameter y := by
      calc
        _ = ‖rgIntegerDisplacement (y l.succ - y 0)‖₊ := by simp [y]
        _ ≤ _ := Finset.le_sup (s := Finset.univ)
          (f := fun ij : Fin ((2 * i.1 + 2) + 1) × Fin ((2 * i.1 + 2) + 1) =>
            ‖rgIntegerDisplacement (y ij.1 - y ij.2)‖₊)
          (b := (l.succ, 0)) (Finset.mem_univ _)
    exact_mod_cast hh
  change jetPositionWeight κ t x * jetPositionWeight κa t y *
    (if i.1 + jetWordOrder i.2.1 = 0 then
      t * ∑ l, ‖rgIntegerDisplacement (x l)‖ else 1) ≤ _
  by_cases h : i.1 + jetWordOrder i.2.1 = 0
  · rw [ite_eq_left h]
    have hi : i.1 = 0 := by omega
    have hsum : (∑ l, ‖rgIntegerDisplacement (x l)‖) ≤
        2 * (jetPositionDiameter y : ℝ) := by
      calc
        _ ≤ ∑ _l : Fin (2 * i.1 + 2), (jetPositionDiameter y : ℝ) :=
          Finset.sum_le_sum fun l _ => hdist l
        _ = _ := by simp [Finset.sum_const, hi, nsmul_eq_mul]
    have hm := hb s t hs ht hts _ y 1 (by decide)
    rw [pow_one] at hm
    calc
      _ ≤ jetPositionWeight (κ + κa) t y * (t * ∑ l, ‖rgIntegerDisplacement (x l)‖) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
      _ ≤ jetPositionWeight (κ + κa) t y * (t * (2 * (jetPositionDiameter y : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum ht) (Real.exp_nonneg _)
      _ = 2 * ((t * (jetPositionDiameter y : ℝ)) * jetPositionWeight (κ + κa) t y) := by ring
      _ ≤ _ := by
        exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
          (by change _ = 2 * B * jetPositionWeight (κ + κa) s y; ring)
  · rw [ite_eq_right h, mul_one]
    have hm := hb s t hs ht hts _ y 0 (by decide)
    rw [pow_zero, one_mul] at hm
    exact hw.trans (hm.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)))

/-- The half-scale remainder of a normalized even output is controlled
by the weighted self-contraction mass at the input scale. The retained
leg cost, relative to the input degree weight, is
`√(‖ζ⁻¹‖ / 2)` (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRemainderWeight_normalize_half_le {κ κa : ℝ}
    (hκ : 0 ≤ κ) (hpos : 0 < κ + κa) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ρ s : ℝ}, 0 ≤ ρ → 0 < s →
      ∀ (ζ : ℂ) (K : SourceRGRawKernel) (i : SourceRGRawSourceIndex),
        let n := 2 * i.1 + 2
        let a := Real.sqrt (‖ζ⁻¹‖ / 2)
        sourceRGRawAnchoredRemainderWeight κ κa ρ (s / 2) i *
          ‖sourceRGRawNormalize ζ K n i.2.1 i.2.2‖ ≤
          (2 * s * C) * ((a * (ρ * Real.sqrt s)) ^ n *
            (sourceAnchoredAreaWeight (κ + κa) s 0 i.2.2 *
              (s ^ jetWordOrder i.2.1 * ‖K n i.2.1 i.2.2‖) / (n.factorial : ℝ))) := by
  obtain ⟨C, hC, hspace⟩ := sourceRGRemainderSpatial_half_le hκ hpos
  refine ⟨C, hC, ?_⟩
  intro ρ s hρ hs ζ K i n a
  let k := i.1
  let x := i.2.2
  let e := jetWordOrder i.2.1
  let t := s / 2
  let H := jetPositionWeight κ t x * jetPositionWeight κa t (Fin.cons 0 x) *
    (if k + e = 0 then t * ∑ l, ‖rgIntegerDisplacement (x l)‖ else 1)
  let Q := ‖ζ⁻¹‖
  let M := ‖K n i.2.1 i.2.2‖
  have ht : 0 < t := by dsimp [t]; positivity
  have htn : t ^ e ≤ s ^ e :=
    pow_le_pow_left₀ ht.le (by dsimp [t]; linarith) _
  have hQ : 0 ≤ Q := norm_nonneg _
  have hn : n = 2 * (k + 1) := by dsimp [n, k]; omega
  have hb : ((a * (ρ * Real.sqrt s)) ^ n) = ρ ^ n * (Q * t) ^ (k + 1) := by
    rw [show a * (ρ * Real.sqrt s) = ρ * (a * Real.sqrt s) by ring, mul_pow, hn,
      pow_mul (a * Real.sqrt s), mul_pow, Real.sq_sqrt (div_nonneg hQ (by norm_num)),
      Real.sq_sqrt hs.le]
    congr 2
    dsimp [t]
    ring
  have hspace' : H ≤ C * jetPositionWeight (κ + κa) s (Fin.cons 0 x) := hspace s hs i
  have hspace₀ : 0 ≤ H := by
    dsimp only [H, jetPositionWeight]
    have ht₀ := ht.le
    split <;> positivity
  have hprod : t ^ e * H ≤ s ^ e * (C * jetPositionWeight (κ + κa) s (Fin.cons 0 x)) :=
    mul_le_mul htn hspace' hspace₀ (pow_nonneg hs.le _)
  have hnorm : n / 2 = k + 1 := by omega
  unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight sourceRGRawSourceWeight
  rw [sourceRGRawNormalize, norm_mul, norm_pow]
  change (ρ ^ n / (n.factorial : ℝ) * t ^ (k + e) * jetPositionWeight κ t x *
    (if k + e = 0 then t * ∑ l, ‖rgIntegerDisplacement (x l)‖ else 1) *
    jetPositionWeight κa t (Fin.cons 0 x)) * (Q ^ (n / 2) * M) ≤ _
  rw [hnorm, pow_add t, hb]
  calc
    _ = ((ρ ^ n / (n.factorial : ℝ)) * t ^ k * Q ^ (k + 1) * M) * (t ^ e * H) := by
      dsimp only [H]
      ring
    _ ≤ ((ρ ^ n / (n.factorial : ℝ)) * t ^ k * Q ^ (k + 1) * M) *
        (s ^ e * (C * jetPositionWeight (κ + κa) s (Fin.cons 0 x))) :=
      mul_le_mul_of_nonneg_left hprod (by dsimp [M]; positivity)
    _ = _ := by
      unfold sourceAnchoredAreaWeight
      rw [mul_pow, pow_succ t]
      change _ = (2 * s * C) * (ρ ^ n * (Q ^ (k + 1) * (t ^ k * t)) *
        ((s ^ 2)⁻¹ * jetPositionWeight (κ + κa) s (Fin.cons 0 x) * (s ^ e * M) /
          (n.factorial : ℝ)))
      dsimp only [t]
      field_simp [hs.ne']

end TiltedIsing.Impl.RG
