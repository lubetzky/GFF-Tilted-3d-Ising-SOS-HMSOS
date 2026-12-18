-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelNormAlgebra
public import TiltedIsing.Impl.RG.JetKernelPretrimNorm
public import TiltedIsing.Impl.RG.JetKernelTrimAssembly
public import TiltedIsing.Impl.RG.JetKernelPretrimComparison
import Mathlib.Tactic

/-!
# Summing the integration data on the jet carrier
 Infinite sums are constructed on the
full unpinned carrier. The ENNReal inequalities hold without finiteness
premises; finite summed norm then gives coefficient convergence.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Pointwise sum of a family of full jet kernels. -/
@[expose] noncomputable def JetKernel.tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) : JetKernel p where
  value n a x := ∑' i, (K i).value n a x
  antisymmetric n a x π := by simp only [(K _).antisymmetric, tsum_mul_left]
  support n a h x := by simp only [(K _).support n a h x, tsum_zero]
  translate n a x z := by simp only [(K _).translate, tsum_mul_right]

/-- The spatial norm of a series is at most its summed spatial norms.
The proof keeps infinite sums in ENNReal throughout. -/
theorem JetKernel.tsum_sectorNorm_le {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ s : ℝ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    (JetKernel.tsum K).sectorNorm κ s n a ≤ ∑' i, (K i).sectorNorm κ s n a := by
  rw [(JetKernel.tsum K).sectorNorm_eq_at κ s n a 0]
  simp_rw [(K _).sectorNorm_eq_at κ s n a 0]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro z
  simp only [Pi.add_apply, add_zero]
  change ENNReal.ofReal (‖∑' i, (K i).value (n + 1) a z.val‖ * _) ≤ _
  simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  calc
    _ ≤ (∑' i, ‖(K i).value (n + 1) a z.val‖ₑ) *
        ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val) :=
      mul_le_mul enorm_tsum_le_tsum_enorm le_rfl bot_le bot_le
    _ = _ := ENNReal.tsum_mul_right.symm

/-- Full degree normalization is preserved by the series estimate. -/
theorem JetKernel.tsum_degreeNorm_le {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ s : ℝ) (n : ℕ) :
    (JetKernel.tsum K).degreeNorm κ s n ≤ ∑' i, (K i).degreeNorm κ s n := by
  unfold degreeNorm
  calc
    _ ≤ (Nat.factorial (n + 2) : ENNReal)⁻¹ *
        ∑' a : Fin (n + 2) → JetLeg, ∑' i, (K i).sectorNorm κ s (n + 1) a :=
      mul_le_mul_right (ENNReal.tsum_le_tsum (fun a =>
        JetKernel.tsum_sectorNorm_le K κ s (n + 1) a)) _
    _ = _ := by rw [ENNReal.tsum_comm, ENNReal.tsum_mul_left]

/-- Absolute integration-data norm sums dominate the actual summed
kernel, without degree or range restrictions. -/
theorem JetKernel.tsum_normAt_le {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ) :
    (JetKernel.tsum K).normAt κ ρ s ≤ ∑' i, (K i).normAt κ ρ s := by
  unfold normAt
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ∑' i, (K i).degreeNorm κ s n :=
      ENNReal.tsum_le_tsum (fun n =>
        mul_le_mul_right (JetKernel.tsum_degreeNorm_le K κ s n) _)
    _ = _ := by simp_rw [← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]

/-- Summing irrelevant outputs remains inside the irrelevant carrier. -/
theorem JetKernel.IsIrrelevant.tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} {K : I → JetKernel p} (hK : ∀ i, (K i).IsIrrelevant) :
    (JetKernel.tsum K).IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x
    simp only [JetKernel.tsum, (hK _).1 a ha x, tsum_zero]
  · intro a ha x
    simp only [JetKernel.tsum, (hK _).2.1 a ha x, tsum_zero]
  · intro a ha x
    simp only [JetKernel.tsum, (hK _).2.2 a ha x, tsum_zero]

/-- Weighted anchored sums obey the same series inequality for any
real weight. This also covers the two different scales in N dagger. -/
theorem JetKernel.tsum_pinnedNorm_le {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (n : ℕ)
    (a : Fin (n + 1) → JetLeg) (w : RGAnchoredPositionTuple n → ℝ) :
    ((JetKernel.tsum K).sector (n + 1) a).pinnedNorm w ≤
      ∑' i, ((K i).sector (n + 1) a).pinnedNorm w := by
  rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ w 0]
  simp_rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ w 0]
  simp only [RenormalizedCovariantKernel.anchorMass, JetKernel.sector,
    JetKernel.tsum, add_zero, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  rw [ENNReal.tsum_comm]
  apply ENNReal.tsum_le_tsum
  intro z
  calc
    _ ≤ (∑' i, ‖(K i).value (n + 1) a z.val‖ₑ) * ENNReal.ofReal (w z) :=
      mul_le_mul enorm_tsum_le_tsum_enorm le_rfl bot_le bot_le
    _ = _ := ENNReal.tsum_mul_right.symm

/-- The complete pre-trimming degree norm of a series. -/
theorem JetKernel.tsum_pretrimDegreeNorm_le {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ s : ℝ) (n : ℕ) :
    (JetKernel.tsum K).pretrimDegreeNorm κ s n ≤
      ∑' i, (K i).pretrimDegreeNorm κ s n := by
  unfold pretrimDegreeNorm
  calc
    _ ≤ (Nat.factorial (n + 2) : ENNReal)⁻¹ *
        ∑' a : Fin (n + 2) → JetLeg, ∑' i,
          ((K i).sector (n + 2) a).pinnedNorm (fun z =>
            (s / 2) ^ jetWordOrder a * jetPositionWeight κ s z.val) :=
      mul_le_mul_right (ENNReal.tsum_le_tsum (fun a =>
        JetKernel.tsum_pinnedNorm_le K (n + 1) a _)) _
    _ = _ := by rw [ENNReal.tsum_comm, ENNReal.tsum_mul_left]

/-- Infinite integration-data sums retain the actual pre-trimming
norm, with current spatial and next-scale dimensional weights. -/
theorem JetKernel.tsum_pretrimNorm_le {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ) :
    (JetKernel.tsum K).pretrimNorm κ ρ s ≤ ∑' i, (K i).pretrimNorm κ ρ s := by
  unfold pretrimNorm
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
        ∑' i, (K i).pretrimDegreeNorm κ s n :=
      ENNReal.tsum_le_tsum (fun n =>
        mul_le_mul_right (JetKernel.tsum_pretrimDegreeNorm_le K κ s n) _)
    _ = _ := by simp_rw [← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]

/-- Normalization commutes with an integration-data sum exactly. -/
theorem JetKernel.normalize_tsum {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (ζ : ℂ) :
    (JetKernel.tsum K).normalize ζ = JetKernel.tsum (fun i => (K i).normalize ζ) := by
  apply JetKernel.ext_value
  funext n a x
  exact (tsum_mul_left : (∑' i, ζ⁻¹ ^ (n / 2) * (K i).value n a x) = _).symm

/-- A finite sum of input norms proves convergence of every actual
coefficient series. Thus the integration sum is an absolutely convergent
series whenever the numerical estimates are applied. -/
theorem JetKernel.coefficient_summable_of_sum_normAt_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    Summable (fun i => (K i).value (n + 2) a x) := by
  let c := ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2))
  have hc : c ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (mul_pos (pow_pos hρ _) (Real.rpow_pos_of_pos hs _)))
  have hd : (∑' i, (K i).degreeNorm κ s n) < ⊤ := by
    apply ENNReal.lt_top_of_mul_ne_top_right _ hc
    have hh : c * ∑' i, (K i).degreeNorm κ s n ≤ ∑' i, (K i).normAt κ ρ s := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro i
      exact ENNReal.le_tsum (f := fun j : ℕ =>
        ENNReal.ofReal (ρ ^ (j + 2) * s ^ ((j + 2 : ℝ) / 2 - 2)) *
          (K i).degreeNorm κ s j) n
    exact (lt_of_le_of_lt hh hK).ne
  have hsec : (∑' i, (K i).sectorNorm κ s (n + 1) a) < ⊤ := by
    apply ENNReal.lt_top_of_mul_ne_top_right _
      (show (Nat.factorial (n + 2) : ENNReal)⁻¹ ≠ 0 by simp)
    have hh : (Nat.factorial (n + 2) : ENNReal)⁻¹ *
        (∑' i, (K i).sectorNorm κ s (n + 1) a) ≤ ∑' i, (K i).degreeNorm κ s n := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro i
      exact mul_le_mul_right (ENNReal.le_tsum a) _
    exact (lt_of_le_of_lt hh hd).ne
  let z : RGAnchoredPositionTuple (n + 1) := ⟨fun j => x j - x 0, sub_self _⟩
  let w := s ^ jetWordOrder a * jetPositionWeight κ s z.val
  have hw : 0 < w := mul_pos (pow_pos hs _) (Real.exp_pos _)
  have hcoeff : (∑' i, ‖(K i).value (n + 2) a z.val‖ₑ) < ⊤ := by
    apply ENNReal.lt_top_of_mul_ne_top_right _
      (ne_of_gt (ENNReal.ofReal_pos.mpr hw))
    have hh : ENNReal.ofReal w * (∑' i, ‖(K i).value (n + 2) a z.val‖ₑ) ≤
        ∑' i, (K i).sectorNorm κ s (n + 1) a := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro i
      rw [(K i).sectorNorm_eq_at κ s (n + 1) a 0]
      simp only [add_zero]
      calc
        _ = ENNReal.ofReal (‖(K i).value (n + 2) a z.val‖ *
            (s ^ jetWordOrder a * jetPositionWeight κ s z.val)) := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
          exact mul_comm _ _
        _ ≤ _ := ENNReal.le_tsum (f := fun y : RGAnchoredPositionTuple (n + 1) =>
          ENNReal.ofReal (‖(K i).value (n + 2) a y.val‖ *
            (s ^ jetWordOrder a * jetPositionWeight κ s y.val))) z
    exact (lt_of_le_of_lt hh hsec).ne
  have hz : Summable (fun i => ‖(K i).value (n + 2) a z.val‖) := by
    simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.summable_toReal hcoeff.ne
  apply Summable.of_norm
  apply hz.congr
  intro i
  have he : (fun j => z.val j + x 0) = x := by
    funext j
    simp [z]
  exact ((K i).norm_translate (n + 2) a z.val (x 0)).symm.trans (congrArg norm
    (congrArg ((K i).value (n + 2) a) he))

/-- Absolute coefficient convergence from the actual pre-trimming
norm, rather than an assumed spatial envelope. -/
theorem JetKernel.coefficient_summable_of_sum_pretrimNorm_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).pretrimNorm κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    Summable (fun i => (K i).value (n + 2) a x) :=
  JetKernel.coefficient_summable_of_sum_normAt_lt_top K κ ρ (s / 2) hρ (by positivity)
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun i =>
      (K i).normAt_half_le_pretrimNorm κ ρ s hκ hs.le)) hK) n a x

end TiltedIsing.Impl.RG
