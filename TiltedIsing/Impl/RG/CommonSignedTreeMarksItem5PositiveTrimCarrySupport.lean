-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimIdentity

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSampling
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Paths
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedCarry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelDecoratedNormalization
import Mathlib.Tactic

/-! # Zero-jet support of each positive bilinear carry occurrence -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5SourceTrimAddress

/-- At a singleton zero-jet output every selected column has zero
coefficient. This holds individually, including the signed Taylor
columns, so it also holds in the absolute occurrence norm. -/
theorem probe_weight_eq_zero_of_zeroJets (D : KernelChart) (k : ℕ) (e : CoefficientRgEdge)
    (l : Fin 2 → Fin 4) (x : Fin 2 → Pt) (Z : Item5SamplingWindow) (i : Item5SourceTrimAddress)
    (hi : i ∈ window Z (e, []) 2) :
    (probe D k (e, []) 2 (fun v => (l v, JetMultiIndex.zero)) x i).weight = 0 := by
  rcases i with u | ⟨π, u | ⟨v, i, a, y⟩⟩
  · simp only [window, true_and, ite_true, Finset.inl_mem_disjSum, Finset.notMem_empty] at hi
  · simp only [probe, dite_true, Fin.cast_refl, Function.comp_id, bilinearProbe, ite_true, mul_zero]
  · have hn : sourceBilinearUnit i a ≠ fun _ => JetMultiIndex.zero := by
      intro h
      have horder := congrArg (fun w : Fin 2 → JetMultiIndex => ∑ q, (w q).order) h
      rw [sourceBilinearUnit_order] at horder
      simp [JetMultiIndex.zero, JetMultiIndex.order] at horder
    simp only [probe, dite_true, Fin.cast_refl, Function.comp_id, bilinearProbe,
      Prod.mk.injEq, hn, false_and, ite_false, mul_zero]

end Item5SourceTrimAddress

namespace Item5RemainderSlot

/-- The actual trim carries no zero-jet singleton bilinear occurrence
with positive mass, including under arbitrary endpoint restrictions
and paid segment weights. -/
theorem trimFamily_bilinear_zeroJet_mass_eq_zero (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let r : Item5RemainderSlot := ⟨[e], 2, fun v => (l v, JetMultiIndex.zero), x⟩
    (r.trimFamily D j A).cutoffMass F w = 0 := by
  intro r
  simp only [trimFamily, Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale]
  apply Finset.sum_eq_zero
  intro i hi
  change ‖(Item5SourceTrimAddress.probe D (j + 1) (e, []) 2
    (fun v => (l v, JetMultiIndex.zero)) x i).weight‖ₑ * _ = 0
  rw [Item5SourceTrimAddress.probe_weight_eq_zero_of_zeroJets D (j + 1) e l x (F.1.sourceTrim j) i hi,
    enorm_zero, zero_mul]

end Item5RemainderSlot

namespace Item5PrimitivePrefix

/-- At a positive shell the inherited singleton remainder has
no zero-jet carry even in the absolute marked occurrence mass. -/
theorem addressRemainderChange_bilinear_zeroJet_mass_eq_zero {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
    (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let r : Item5RemainderSlot := ⟨[e], 2, fun v => (l v, JetMultiIndex.zero), x⟩
    (X.addressRemainderChange Y (j + 1) r).cutoffMass F w = 0 := by
  intro r
  rw [addressRemainderChange_succ_eq_trimFamily]
  exact Item5RemainderSlot.trimFamily_bilinear_zeroJet_mass_eq_zero D j _ F e l x w

/-- The untouched remainder has the same occurrence-level support
at a positive shell. -/
theorem addressRemainder_bilinear_zeroJet_mass_eq_zero {D : KernelChart}
    (X : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
    (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let r : Item5RemainderSlot := ⟨[e], 2, fun v => (l v, JetMultiIndex.zero), x⟩
    (X.addressRemainder (j + 1) r).cutoffMass F w = 0 := by
  intro r
  rw [addressRemainder_succ_eq_trimFamily]
  exact Item5RemainderSlot.trimFamily_bilinear_zeroJet_mass_eq_zero D j _ F e l x w

end Item5PrimitivePrefix

namespace Item5RelativeSourceSlot

/-- The positive direct carry spends the degree normalization and
the changed scale on each inherited occurrence. In the singleton
bilinear sector the requisite derivative is supplied by the previous
trim's zero-jet support. -/
theorem weight_normalize_halve_le_of_sourceGain {m : ℕ} (r : Item5RelativeSourceSlot m)
    (ζ : ℂ) (κ b s ℓ : ℝ) (u : Pt) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (hℓ : ℓ ≤ 1 / 192) (he : Even (r.1 + 2))
    (hjet : r.1 = 0 → m = 0 → 1 ≤ jetWordOrder r.2.2)
    (hζ : ‖ζ⁻¹ ^ ((r.1 + 2) / 2)‖ ≤ (2 : ℝ) ^ (ℓ * ((r.1 + 2 : ℕ) : ℝ))) :
    r.weight κ b (s / 2) (s / 2) u * ‖ζ⁻¹ ^ ((r.1 + 2) / 2)‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * r.weight κ b s s u := by
  let n := r.1 + 2
  let a := jetWordOrder r.2.2
  let d := -engineeringDimension n (m + 1)
  let D := d + (a : ℝ)
  let p := item5TranslateSourcePlacement n m 0 u r.2.1
  let x := Fin.append p.1 (anchor ∘ p.2.val)
  let L (s : ℝ) := Real.exp (κ * wickSpatialLength (wickSpatialSites s x))
  let W := b ^ n / (n.factorial : ℝ)
  have hw : 0 ≤ W := by dsimp only [W]; positivity
  have hD : sourceGain n (m + 1) ≤ D := by
    unfold sourceGain D d engineeringDimension
    split_ifs with h
    · have hzero : r.1 = 0 := by dsimp only [n] at h; omega
      have hm : m = 0 := by omega
      have ha : (1 : ℝ) ≤ a := by exact_mod_cast hjet hzero hm
      linarith
    · linarith [Nat.cast_nonneg (α := ℝ) a]
  have hpower : ℓ * (n : ℝ) - D ≤ -(15 / 16 : ℝ) := by
    linarith [item5_sourceDegree_reserve n (m + 1) (by dsimp [n]; omega) he (by omega) ℓ hℓ]
  have hnorm : (2 : ℝ) ^ (-D) * ‖ζ⁻¹ ^ (n / 2)‖ ≤ 2 ^ (-(15 / 16 : ℝ)) := by
    calc
      _ ≤ (2 : ℝ) ^ (-D) * 2 ^ (ℓ * (n : ℝ)) := mul_le_mul_of_nonneg_left hζ (by positivity)
      _ = (2 : ℝ) ^ (ℓ * (n : ℝ) - D) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hpower
  have hL : L (s / 2) ≤ L s :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (wickSpatialLength_sites_halve_le s hs x) hκ)
  have heval (t : ℝ) (ht : 0 < t) :
      r.weight κ b t t u = ENNReal.ofReal (W * t ^ D * L t) := by
    change ENNReal.ofReal (W * t ^ d * t ^ a * L t) = _
    rw [← Real.rpow_natCast t a, mul_assoc W, ← Real.rpow_add ht]
  rw [heval (s / 2) (by positivity), heval s hs, ← ofReal_norm,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hscale : (s / 2) ^ D = s ^ D * (2 : ℝ) ^ (-D) := by
    rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_eq_mul_inv]
  rw [hscale]
  calc
    _ = (W * s ^ D) * ((2 ^ (-D) * ‖ζ⁻¹ ^ (n / 2)‖) * L (s / 2)) := by ring
    _ ≤ (W * s ^ D) * ((2 ^ (-(15 / 16 : ℝ))) * L s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hnorm hL (Real.exp_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

/-- The prescribed ratio cutoff pays the pure positive carry directly
on the relative row. The normalization loss is counted once per
original fermion field. -/
theorem weight_normalize_halve_le_of_ratio {m : ℕ} (r : Item5RelativeSourceSlot m)
    (z : ℂ) (κ b s ℓ : ℝ) (u : Pt) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (hℓ₀ : 0 < ℓ) (hℓ : ℓ ≤ 1 / 192) (he : Even (r.1 + 2))
    (hjet : r.1 = 0 → m = 0 → 1 ≤ jetWordOrder r.2.2)
    (hz : ‖z‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ))) :
    r.weight κ b (s / 2) (s / 2) u * ‖(1 + z)⁻¹ ^ ((r.1 + 2) / 2)‖ₑ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * r.weight κ b s s u := by
  refine r.weight_normalize_halve_le_of_sourceGain (1 + z) κ b s ℓ u hκ hb hs hℓ he hjet ?_
  obtain ⟨_, _, ξ, hξ, hdegree⟩ := decoratedNormalizationFactors_of_small
    Unit ℓ hℓ₀ (fun _ => z) (fun _ => hz)
  rw [← hdegree () (r.1 + 2) he, norm_pow]
  calc
    _ ≤ ((2 : ℝ) ^ ℓ) ^ (r.1 + 2) := pow_le_pow_left₀ (norm_nonneg _) (hξ ()) _
    _ = _ := by rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

end Item5RelativeSourceSlot

end TiltedIsing.Impl.RG.Packet3
