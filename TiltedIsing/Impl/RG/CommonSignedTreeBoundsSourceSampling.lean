-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsLocalization
public import TiltedIsing.Impl.RG.JetKernelTaylorRow

import TiltedIsing.Impl.RG.JetKernelSampledLowTaylor
import TiltedIsing.Impl.RG.JetKernelTaylorFourierRemainder
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import Mathlib.Tactic

/-! # Spatial sampling of the source bilinear subtraction

The zeroth-order source subtraction telescopes the two fields towards the
source. The anchor is a separate slot, even when either field is at the source.
-/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The source at zero and the two ordered field positions. -/
@[expose] def sourceBilinearAnchor (x : Fin 2 → ℤ × ℤ) : RGAnchoredPositionTuple 2 :=
  ⟨Fin.cases 0 x, rfl⟩

/-- Keep the later field at its input position and move the selected
field to its lattice sample. Any earlier field is now at the source. -/
@[expose] def sourceBilinearSample (x : Fin 2 → ℤ × ℤ)
    (i : Fin 2) (y : ℤ × ℤ) : Fin 2 → ℤ × ℤ :=
  jetTaylorOutput (sourceBilinearAnchor x) i.succ y ∘ Fin.succ

/-- The ordered derivative on a single selected field occurrence. -/
@[expose] def sourceBilinearUnit (i a : Fin 2) : Fin 2 → JetMultiIndex :=
  fun j => if j = i then JetMultiIndex.unit a else JetMultiIndex.zero

/-- The displacement factor and integrated Taylor sampler on one
selected field occurrence and one derivative coordinate. -/
@[expose] noncomputable def sourceBilinearRow [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (x : Fin 2 → ℤ × ℤ) (i a : Fin 2) (y : ℤ × ℤ) : ℂ :=
  jetTaylorMonomial (x i) (JetMultiIndex.unit a) * jetTaylorSampling D k 1 (x i) y

private theorem sourceBilinearSample_anchor (x : Fin 2 → ℤ × ℤ) (i : Fin 2) (y : ℤ × ℤ) :
    (sourceBilinearAnchor (sourceBilinearSample x i y)).val =
      jetTaylorOutput (sourceBilinearAnchor x) i.succ y := by
  funext j
  refine Fin.cases ?_ (fun _ => rfl) j
  simp [sourceBilinearAnchor, jetTaylorOutput, Ne.symm (Fin.succ_ne_zero i)]

private theorem sourceBilinearUnit_order (i a : Fin 2) :
    (∑ j, (sourceBilinearUnit i a j).order) = 1 := by
  classical
  have he : (JetMultiIndex.unit a).order = 1 := by
    fin_cases a <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
  have hz : JetMultiIndex.zero.order = 0 := by simp [JetMultiIndex.order, JetMultiIndex.zero]
  fin_cases i <;> simp [sourceBilinearUnit, he, hz, Fin.sum_univ_two]

private theorem sourceBilinearRow_monomial_le (z : ℤ × ℤ) (a : Fin 2) :
    ‖jetTaylorMonomial z (JetMultiIndex.unit a)‖ ≤ momentumNorm (rgIntegerDisplacement z) := by
  have h := jetTaylorMonomial_norm_le z (JetMultiIndex.unit a)
  have ha : (JetMultiIndex.unit a).order = 1 := by
    fin_cases a <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]
  rw [ha, pow_one] at h
  exact h.trans (momentumProductNorm_le _)

/-- Each source-anchored sampled row has the full gain from the ratio
of scales. The sole moment is measured from the selected field to the
source, with both fields and the source included in the diameter. -/
theorem sourceBilinearRow_mass_le [JetSamplingKernel] :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D k →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c → ∀ s : ℝ, 0 < s → infraredScale D k ≤ s →
      ∀ (x : Fin 2 → ℤ × ℤ) (i a : Fin 2),
      let t := infraredScale D k
      (∑' y : ℤ × ℤ,
        ENNReal.ofReal (t ^ (∑ j, (sourceBilinearUnit i a j).order) *
          jetPositionWeight κ t (sourceBilinearAnchor (sourceBilinearSample x i y)).val) *
          ‖sourceBilinearRow D k x i a y‖ₑ) ≤
        ENNReal.ofReal (C * (t / s) * (s * momentumNorm (rgIntegerDisplacement (x i))) *
          jetPositionWeight κ s (sourceBilinearAnchor x).val) := by
  obtain ⟨C, c, hC, hc, hr⟩ := jetTaylorSampling_output_mass_le
  refine ⟨C, c, hC, hc, ?_⟩
  intro D k hd κ hκ hκc s hs hts x i a t
  have ht : 0 ≤ t := (div_pos D.dStar.property (by positivity : (0 : ℝ) < 2 ^ k)).le
  have h := hr D k hd κ hκ hκc 2 (sourceBilinearAnchor x) i.succ 1
  change (∑' y : ℤ × ℤ,
    ENNReal.ofReal (jetPositionWeight κ t (jetTaylorOutput (sourceBilinearAnchor x) i.succ y)) *
      ‖jetTaylorSampling D k 1 (x i) y‖ₑ) ≤
      ENNReal.ofReal (C * jetPositionWeight κ t (sourceBilinearAnchor x).val) at h
  simp only [sourceBilinearUnit_order, pow_one, sourceBilinearSample_anchor, sourceBilinearRow,
    enorm_mul, ENNReal.ofReal_mul ht]
  calc
    _ = (ENNReal.ofReal t * ‖jetTaylorMonomial (x i) (JetMultiIndex.unit a)‖ₑ) *
        (∑' y : ℤ × ℤ,
          ENNReal.ofReal (jetPositionWeight κ t (jetTaylorOutput (sourceBilinearAnchor x) i.succ y)) *
            ‖jetTaylorSampling D k 1 (x i) y‖ₑ) := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro y
      ac_rfl
    _ ≤ (ENNReal.ofReal t * ‖jetTaylorMonomial (x i) (JetMultiIndex.unit a)‖ₑ) *
        ENNReal.ofReal (C * jetPositionWeight κ t (sourceBilinearAnchor x).val) :=
      mul_le_mul' le_rfl h
    _ ≤ _ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul ht,
        ← ENNReal.ofReal_mul (mul_nonneg ht (norm_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have he : t / s * (s * momentumNorm (rgIntegerDisplacement (x i))) =
          t * momentumNorm (rgIntegerDisplacement (x i)) := by
        field_simp
      rw [mul_assoc C (t / s), he]
      calc
        _ = (C * t) * (‖jetTaylorMonomial (x i) (JetMultiIndex.unit a)‖ *
              jetPositionWeight κ t (sourceBilinearAnchor x).val) := by ring
        _ ≤ (C * t) * (momentumNorm (rgIntegerDisplacement (x i)) *
              jetPositionWeight κ s (sourceBilinearAnchor x).val) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (sourceBilinearRow_monomial_le _ _)
              (jetPositionWeight_scale_mono _ hκ hts) (Real.exp_pos _).le
              (momentumNorm_nonneg _)) (mul_nonneg hC.le ht)
        _ = _ := by ring

private noncomputable def legPhase (a : Fin 4) (q : ℝ × ℝ) (u : ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((jetLabelSign a * momentumPairing q (rgIntegerDisplacement u) : ℝ) : ℂ))

private theorem planeWave_latticeValue {R : ℝ} (a : Fin 4) (q : ℝ × ℝ)
    (hq : ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ R) (u : ℤ × ℤ) :
    (JetLowFunction.planeWave R a ⟨q.1, q.2⟩ hq).latticeValue u = legPhase a q u := by
  rw [JetLowFunction.latticeValue, JetLowFunction.value_eq_integral_phase]
  simp [JetLowFunction.planeWave, legPhase, real_inner_eq_re_inner ℂ, momentumPairing,
    rgIntegerDisplacement, mul_comm]

private theorem directional_eq_sum (a : Fin 4) (q : ℝ × ℝ) (u : ℤ × ℤ) :
    jetDirectionalMultiplier a (⟨(u.1 : ℝ), (u.2 : ℝ)⟩ : ℂ) ⟨q.1, q.2⟩ =
      ∑ e : Fin 2, jetTaylorMonomial u (JetMultiIndex.unit e) *
        jetLegMultiplier a (JetMultiIndex.unit e) q := by
  simp [Fin.sum_univ_two, Fin.prod_univ_two, jetDirectionalMultiplier,
    jetTaylorMonomial, jetLegMultiplier, JetMultiIndex.unit, jetMomentumCoordinate,
    real_inner_eq_re_inner ℂ, rgIntegerDisplacement]
  ring

private theorem wordMultiplier_unit (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (i a : Fin 2) :
    jetWordMultiplier α (sourceBilinearUnit i a) q = jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i) := by
  fin_cases i <;> simp [jetWordMultiplier, sourceBilinearUnit, Fin.prod_univ_two]

private theorem symbolPhase_two (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (x : Fin 2 → ℤ × ℤ) :
    jetSymbolPhase α q x = legPhase (α 0) (q 0) (x 0) * legPhase (α 1) (q 1) (x 1) := by
  simp only [jetSymbolPhase, Fin.sum_univ_two, mul_add, Complex.exp_add, legPhase, Complex.ofReal_mul]

private theorem sourceSample_zero (x : Fin 2 → ℤ × ℤ) (y : ℤ × ℤ) :
    sourceBilinearSample x 0 y 0 = y ∧ sourceBilinearSample x 0 y 1 = x 1 := by
  constructor <;> rfl

private theorem sourceSample_one (x : Fin 2 → ℤ × ℤ) (y : ℤ × ℤ) :
    sourceBilinearSample x 1 y 0 = 0 ∧ sourceBilinearSample x 1 y 1 = y := by
  constructor <;> rfl

private theorem sampledLegDifference [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    {R : ℝ} (hR : R ≤ JetSamplingKernel.plateau D k) (hπ : R ≤ Real.pi)
    (a : Fin 4) (q : ℝ × ℝ) (hq : momentumNorm q ≤ R) (u : ℤ × ℤ) :
    (∑ e : Fin 2, jetTaylorMonomial u (JetMultiIndex.unit e) *
        jetLegMultiplier a (JetMultiIndex.unit e) q) *
      (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 u y * legPhase a q y) =
      legPhase a q u - 1 := by
  have hq' : ‖(⟨q.1, q.2⟩ : ℂ)‖ ≤ R := by
    rw [← jetKernelOneStep_momentumNorm]
    exact hq
  let φ := JetLowFunction.planeWave R a ⟨q.1, q.2⟩ hq'
  have h := φ.sampled_taylor_first D k hd hR hπ u
  have hdir (y : ℤ × ℤ) :
      (φ.directional (⟨(u.1 : ℝ), (u.2 : ℝ)⟩ : ℂ)).latticeValue y =
        jetDirectionalMultiplier a (⟨(u.1 : ℝ), (u.2 : ℝ)⟩ : ℂ) ⟨q.1, q.2⟩ *
          legPhase a q y := by
    change ((JetLowFunction.planeWave R a ⟨q.1, q.2⟩ hq').directional _).value _ = _
    rw [JetLowFunction.planeWave_directional_value]
    exact congrArg (_ * ·) (planeWave_latticeValue a q hq' y)
  have hφ₀ : φ.value 0 = 1 := by
    rw [JetLowFunction.value_eq_integral_phase]
    simp [φ, JetLowFunction.planeWave]
  simp only [hdir, hφ₀] at h
  change (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 u y *
    (jetDirectionalMultiplier a (⟨(u.1 : ℝ), (u.2 : ℝ)⟩ : ℂ) ⟨q.1, q.2⟩ * legPhase a q y)) =
      (JetLowFunction.planeWave R a ⟨q.1, q.2⟩ hq').latticeValue u - 1 at h
  rw [planeWave_latticeValue] at h
  simpa only [← directional_eq_sum, ← tsum_mul_left, mul_left_comm] using h

/-- The sampled rows realize the full zero-jet source subtraction on
the common low ball. Each telescope branch keeps the color sign of
its own ordered occurrence. -/
theorem sourceBilinearRow_symbol [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    {R : ℝ} (hR : R ≤ JetSamplingKernel.plateau D k) (hπ : R ≤ Real.pi)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (hq : ∀ i, momentumNorm (q i) ≤ R)
    (x : Fin 2 → ℤ × ℤ) :
    (∑ i : Fin 2, ∑ a : Fin 2, ∑' y : ℤ × ℤ,
      sourceBilinearRow D k x i a y *
        (jetSymbolPhase α q (sourceBilinearSample x i y) *
          jetWordMultiplier α (sourceBilinearUnit i a) q)) =
      jetSymbolPhase α q x - 1 := by
  let P (i : Fin 2) := legPhase (α i) (q i)
  let S (i : Fin 2) := ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (x i) y * P i y
  have hphase₀ (y : ℤ × ℤ) :
      jetSymbolPhase α q (sourceBilinearSample x 0 y) = P 0 y * P 1 (x 1) := by
    rw [symbolPhase_two, (sourceSample_zero x y).1, (sourceSample_zero x y).2]
  have hphase₁ (y : ℤ × ℤ) :
      jetSymbolPhase α q (sourceBilinearSample x 1 y) = P 1 y := by
    rw [symbolPhase_two, (sourceSample_one x y).1, (sourceSample_one x y).2]
    simp [legPhase, momentumPairing, rgIntegerDisplacement, P]
  let A (i a : Fin 2) := jetTaylorMonomial (x i) (JetMultiIndex.unit a) *
    jetLegMultiplier (α i) (JetMultiIndex.unit a) (q i)
  have h₀ (a : Fin 2) :
      (∑' y : ℤ × ℤ, sourceBilinearRow D k x 0 a y *
        (jetSymbolPhase α q (sourceBilinearSample x 0 y) *
          jetWordMultiplier α (sourceBilinearUnit 0 a) q)) = A 0 a * S 0 * P 1 (x 1) := by
    simp only [sourceBilinearRow, hphase₀, wordMultiplier_unit, A, S,
      ← tsum_mul_left, ← tsum_mul_right]
    exact tsum_congr fun _ => by ring
  have h₁ (a : Fin 2) :
      (∑' y : ℤ × ℤ, sourceBilinearRow D k x 1 a y *
        (jetSymbolPhase α q (sourceBilinearSample x 1 y) *
          jetWordMultiplier α (sourceBilinearUnit 1 a) q)) = A 1 a * S 1 := by
    simp only [sourceBilinearRow, hphase₁, wordMultiplier_unit, A, S, ← tsum_mul_left]
    exact tsum_congr fun _ => by ring
  simp only [Fin.sum_univ_two (f := fun i : Fin 2 => ∑ a : Fin 2, ∑' y : ℤ × ℤ,
    sourceBilinearRow D k x i a y * (jetSymbolPhase α q (sourceBilinearSample x i y) *
      jetWordMultiplier α (sourceBilinearUnit i a) q)), h₀, h₁, ← Finset.sum_mul]
  rw [show (∑ a, A 0 a) * S 0 = P 0 (x 0) - 1 from
    sampledLegDifference D k hd hR hπ (α 0) (q 0) (hq 0) (x 0),
    show (∑ a, A 1 a) * S 1 = P 1 (x 1) - 1 from
    sampledLegDifference D k hd hR hπ (α 1) (q 1) (hq 1) (x 1), symbolPhase_two]
  change (P 0 (x 0) - 1) * P 1 (x 1) + (P 1 (x 1) - 1) = P 0 (x 0) * P 1 (x 1) - 1
  ring

end TiltedIsing.Impl.RG.Packet3
