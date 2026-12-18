-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickChildSlices
public import TiltedIsing.Impl.RG.JetKernelQuadraticTrimBound

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import Mathlib.Tactic

/-! # The quadratic sample with an explicit scale gap -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The fixed quadratic sampler pays two powers of the scale ratio,
including both the Taylor remainder order and the retained jet order.
The constants are uniform for a fixed spatial rate and every gap.
This is the coefficient estimate needed on the sine-slope correction. -/
theorem wickQuadraticTrimCoefficient_mass_gap_le [JetSamplingKernel] :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → κ ≤ c →
      ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (k : ℕ),
        JetSamplingKernel.Valid D k → ∀ s : ℝ, 0 < s → infraredScale D k ≤ s / 2 →
        ∀ {p : Fin 2 → ℝ × ℝ} (K : JetKernel p),
        let t := infraredScale D k
        (∑ a : Fin 2 → JetLeg, ∑' y : Pt,
          ‖K.quadraticTrimCoefficient D k a y‖ₑ *
            ENNReal.ofReal (t ^ jetWordOrder a * jetPositionWeight κ t ![0, y])) ≤
          ENNReal.ofReal (6 * C * (t / s) ^ 2) * ∑ b : Fin 2 → JetMultiIndex,
            if (∑ i, (b i).order) < 2 then ∑ α : Fin 2 → Fin 4, ∑' z : Pt,
              ENNReal.ofReal (s ^ (∑ i, (b i).order) * jetPositionWeight κ s ![0, z]) *
                ‖K.value 2 (fun i => (α i, b i)) ![0, z]‖ₑ else 0 := by
  obtain ⟨c, hc, hb⟩ := wickSpatialSample_mass_le
  refine ⟨c, hc, fun κ hκ hκc => ?_⟩
  obtain ⟨C, hC, hb⟩ := hb κ hκ hκc
  refine ⟨C, hC, ?_⟩
  intro D k hd s hs hgap p K t
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let F := fun (α : Fin 2 → Fin 4) (j : JetQuadraticTaylorIndex) =>
    jetQuadraticTaylorTerm (fun z => K.value 2
      (fun i => (α i, j.val.1 i)) ![0, z]) D k j.val.2
  let w := fun y : ℤ × ℤ => ENNReal.ofReal (t ^ 2 * jetPositionWeight κ t ![0, y])
  let B := fun (b : Fin 2 → JetMultiIndex) (α : Fin 2 → Fin 4) =>
    ∑' z : ℤ × ℤ, ENNReal.ofReal (s ^ (∑ i, (b i).order) *
      jetPositionWeight κ s ![0, z]) *
      ‖K.value 2 (fun i => (α i, b i)) ![0, z]‖ₑ
  let H := C * (t / s) ^ 2
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hrow (α : Fin 2 → Fin 4) (j : JetQuadraticTaylorIndex) :
      (∑' y : Pt, w y * ‖F α j y‖ₑ) ≤ ENNReal.ofReal H * B j.val.1 α := by
    let b := j.val.1
    let m := j.val.2
    let u := ∑ i, (b i).order
    have hu : u + m.order = 2 := by
      have hlt := j.property.1
      have he := j.property.2
      dsimp only [u, m, b]
      omega
    let f (x : Pt) := K.value 2 (fun i => (α i, b i)) ![0, x]
    let G (x y : Pt) := jetTaylorMonomial x m * (m.order.factorial : ℂ) *
      jetTaylorSampling D k m.order x y
    let v (z : Pt) := ENNReal.ofReal (s ^ u * jetPositionWeight κ s ![0, z])
    have hG (z : Pt) : (∑' y : Pt, w y * ‖G z y‖ₑ) ≤ ENNReal.ofReal H * v z := by
      have hsample := hb D k hd s hs hgap 1 (by decide) (jetQuadraticRelativeEquiv.symm z) 1 m
      have ht' : 0 ≤ infraredScale D k := ht.le
      simp only [jetTaylorOutput_quadratic,
        wickSpatialLength_sites_eq_of_degree_le_four (by decide : 1 + 1 ≤ 4) (infraredScale D k) ht',
        wickSpatialLength_sites_eq_of_degree_le_four (by decide : 1 + 1 ≤ 4) s hs.le] at hsample
      change (∑' y : Pt, ENNReal.ofReal (t ^ m.order * jetPositionWeight κ t ![0, y]) *
        ‖G z y‖ₑ) ≤ ENNReal.ofReal (C * (t / s) ^ m.order * jetPositionWeight κ s ![0, z]) at hsample
      have ht₂ : t ^ 2 = t ^ u * t ^ m.order := by rw [← pow_add, hu]
      calc
        _ = ENNReal.ofReal (t ^ u) * ∑' y : Pt,
            ENNReal.ofReal (t ^ m.order * jetPositionWeight κ t ![0, y]) * ‖G z y‖ₑ := by
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro y
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg ht.le _)]
          congr 2
          unfold w
          rw [ht₂, mul_assoc]
        _ ≤ ENNReal.ofReal (t ^ u) *
            ENNReal.ofReal (C * (t / s) ^ m.order * jetPositionWeight κ s ![0, z]) :=
          mul_le_mul_right hsample _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (pow_nonneg ht.le _), ← ENNReal.ofReal_mul hH]
          congr 1
          have hp : t ^ u = (t / s) ^ u * s ^ u := by
            rw [← mul_pow, div_mul_cancel₀ _ hs.ne']
          dsimp only [H]
          rw [hp, ← hu, pow_add]
          ring
    have hh := jetWeightedSeriesRow_bound f G v w (ENNReal.ofReal H) hG
    refine le_trans ?_ hh
    apply ENNReal.tsum_le_tsum
    intro y
    apply mul_le_mul_right
    have he : F α j y = ∑' z, f z * G z y := by
      unfold F jetQuadraticTaylorTerm
      apply tsum_congr
      intro z
      unfold f G
      ring
    rw [he]
  have hleft :
      (∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ,
        ‖K.quadraticTrimCoefficient D k a y‖ₑ *
          ENNReal.ofReal (t ^ jetWordOrder a * jetPositionWeight κ t ![0, y])) =
        ∑ a : Fin 2 → JetLeg, ∑' y : ℤ × ℤ, w y *
          ‖∑ j : JetQuadraticTaylorIndex,
            if (∀ i, (a i).2 = jetQuadraticTaylorWord j i)
              then F (fun i => (a i).1) j y else 0‖ₑ := by
    apply Finset.sum_congr rfl
    intro a _
    apply tsum_congr
    intro y
    rw [← K.quadraticTrimCoefficient_eq_valid_sum D k a y]
    by_cases ha : jetWordOrder a = 2
    · simp only [ha, w, mul_comm]
    · rw [K.quadraticTrimCoefficient_eq_zero_of_order_ne_two D k a ha y]
      simp
  rw [hleft]
  calc
    _ ≤ ∑ j : JetQuadraticTaylorIndex, ∑ α : Fin 2 → Fin 4,
        ∑' y : ℤ × ℤ, w y * ‖F α j y‖ₑ :=
      jetWord_prescribed_mass_le 2 jetQuadraticTaylorWord F w
    _ ≤ ∑ j : JetQuadraticTaylorIndex, ∑ α : Fin 2 → Fin 4,
        ENNReal.ofReal H * B j.val.1 α :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun α _ => hrow α j))
    _ = ENNReal.ofReal H * ∑ j : JetQuadraticTaylorIndex, ∑ α : Fin 2 → Fin 4, B j.val.1 α := by
      simp only [Finset.mul_sum]
    _ ≤ ENNReal.ofReal H * (6 * ∑ b : Fin 2 → JetMultiIndex,
        if (∑ i, (b i).order) < 2 then ∑ α : Fin 2 → Fin 4, B b α else 0) := by
      apply mul_le_mul_right
      refine (Finset.sum_le_sum (fun j _ => ?_)).trans
        (jetQuadraticTaylorIndex_sum_le_six (fun b => ∑ α, B b α))
      simpa only [one_mul] using mul_le_mul_left
        (show (1 : ENNReal) ≤ (j.val.2.order.factorial : ENNReal) by
          exact_mod_cast Nat.factorial_pos j.val.2.order) (∑ α, B j.val.1 α)
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_ofNat (n := 6), ← ENNReal.ofReal_mul hH]
      unfold H
      rw [show C * (t / s) ^ 2 * 6 = 6 * C * (t / s) ^ 2 by ring]

end TiltedIsing.Impl.RG.Packet3
