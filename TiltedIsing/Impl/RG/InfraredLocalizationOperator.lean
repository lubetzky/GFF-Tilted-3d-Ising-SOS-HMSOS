-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredLocalizationTaylor
public import TiltedIsing.Impl.RG.InfraredLocalizationAlternating
import Mathlib.Tactic

/-! # Taylor gains for the actual localization operator

The source operator acts on every ordering of the same-flavor quadratic
and distinct-label quartic classes (§5.4.1 [`sec:infrared-scales`]). The canonical-order
identifications below retain compatibility with the recursion API.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

open Classical

private theorem quadraticLabels_injective : Function.Injective rgLocalQuadraticLabels := by
  intro a b h
  have h0 := congrFun h 0
  fin_cases a <;> fin_cases b <;> simp_all [rgLocalQuadraticLabels]

/-- The actual local quadratic multiplier is its value plus momentum times
its Fourier derivative, as required by `v · (-i∇)` (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredLocalization_quadratic_eq
    (W : RGTranslationInvariantOrderedKernel) (ω : Fin 2)
    (q : Fin 2 → ℝ × ℝ) :
    rgOrderedKernelLocalizationFourier W 1 (rgLocalQuadraticLabels ω) q =
      rgOrderedKernelFourier W 1 (rgLocalQuadraticLabels ω) (fun _ => (0, 0)) +
        (q 1).1 * Complex.I * rgOrderedKernelFirstMoment W 1 (rgLocalQuadraticLabels ω) 1 0 +
        (q 1).2 * Complex.I * rgOrderedKernelFirstMoment W 1 (rgLocalQuadraticLabels ω) 1 1 := by
  have hex : ∃ a, rgLocalQuadraticLabels ω = rgLocalQuadraticLabels a := ⟨ω, rfl⟩
  have hc : Classical.choose hex = ω :=
    quadraticLabels_injective (Classical.choose_spec hex).symm
  simp [rgOrderedKernelLocalizationFourier, hex, hc,
    rgOrderedKernelQuadraticLocalJet, rgOrderedKernelFermiJet]
  ring

private theorem coordinate_summable (W : RGTranslationInvariantOrderedKernel)
    (α : Fin 2 → Fin 4) (a : Fin 2) :
    Summable (fun x : RGAnchoredPositionTuple 1 =>
      (((if a = 0 then (x.1 1).1 else (x.1 1).2 : ℤ) : ℂ) * W.coefficient 2 α x.1)) := by
  apply Summable.of_norm
  apply (W.moment_summable 1 α 1).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have hcoord : |((if a = 0 then (x.1 1).1 else (x.1 1).2 : ℤ) : ℝ)| ≤
      momentumNorm (rgIntegerDisplacement (x.1 1)) := by
    by_cases ha : a = 0
    · simpa [ha, rgIntegerDisplacement, Real.norm_eq_abs] using
        (norm_fst_le (rgIntegerDisplacement (x.1 1))).trans
          (momentumProductNorm_le (rgIntegerDisplacement (x.1 1)))
    · simpa [ha, rgIntegerDisplacement, Real.norm_eq_abs] using
        (norm_snd_le (rgIntegerDisplacement (x.1 1))).trans
          (momentumProductNorm_le (rgIntegerDisplacement (x.1 1)))
  have hlen : momentumNorm (rgIntegerDisplacement (x.1 1)) ≤ rgAnchoredTupleLength x := by
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun i : Fin 2 => momentumNorm (rgIntegerDisplacement (x.1 i)))
      (fun i _ => momentumNorm_nonneg _) (Finset.mem_univ 1)
  have hle : |((if a = 0 then (x.1 1).1 else (x.1 1).2 : ℤ) : ℝ)| ≤
      1 + rgAnchoredTupleLength x := by linarith
  by_cases ha : a = 0 <;>
    simpa [ha, norm_mul, pow_one, mul_comm] using
      mul_le_mul_of_nonneg_right hle (norm_nonneg (W.coefficient 2 α x.1))

/-- The local quadratic subtraction agrees with the absolutely convergent
coefficientwise Taylor remainder in every momentum direction (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredLocalization_quadraticRemainder_eq
    (W : RGTranslationInvariantOrderedKernel) (ω : Fin 2)
    (q : Fin 2 → ℝ × ℝ) :
    rgOrderedKernelRemainderFourier W 1 (rgLocalQuadraticLabels ω) q =
      ∑' x : RGAnchoredPositionTuple 1,
        W.coefficient 2 (rgLocalQuadraticLabels ω) x.1 *
          (rgOrderedKernelFourierPhase q x - 1 - infraredOrderedLinearTerm q x) := by
  let α := rgLocalQuadraticLabels ω
  let c := fun x : RGAnchoredPositionTuple 1 => W.coefficient 2 α x.1
  let z := fun (a : Fin 2) (x : RGAnchoredPositionTuple 1) =>
    (((if a = 0 then (x.1 1).1 else (x.1 1).2 : ℤ) : ℂ) * c x)
  have hz (a : Fin 2) : Summable (z a) := coordinate_summable W α a
  have hc : Summable c := by
    apply Summable.of_norm
    simpa [c] using W.moment_summable 1 α 0
  have heq (x : RGAnchoredPositionTuple 1) :
      c x * infraredOrderedLinearTerm q x =
        ((q 1).1 : ℂ) * Complex.I * z 0 x + ((q 1).2 : ℂ) * Complex.I * z 1 x := by
    have hx := x.2
    simp [infraredOrderedLinearTerm, Fin.sum_univ_two, sourceMomentumDot,
      rgIntegerDisplacement, hx, z]
    ring
  have hl : Summable (fun x => c x * infraredOrderedLinearTerm q x) := by
    simp_rw [heq]
    exact ((hz 0).mul_left _).add ((hz 1).mul_left _)
  have hsum : (∑' x, c x * infraredOrderedLinearTerm q x) =
      ((q 1).1 : ℂ) * Complex.I * rgOrderedKernelFirstMoment W 1 α 1 0 +
      ((q 1).2 : ℂ) * Complex.I * rgOrderedKernelFirstMoment W 1 α 1 1 := by
    simp_rw [heq]
    rw [(((hz 0).mul_left _).tsum_add ((hz 1).mul_left _))]
    simp only [tsum_mul_left]
    rfl
  rw [rgOrderedKernelRemainderFourier, infraredLocalization_quadratic_eq]
  rw [add_assoc, ← hsum, sub_add_eq_sub_sub]
  rw [rgOrderedKernelFourier_at_Fermi_eq_tsum, rgOrderedKernelFourier,
    ← (rgOrderedKernelFourier_summable W 1 α q).tsum_sub hc,
    ← ((rgOrderedKernelFourier_summable W 1 α q).sub hc).tsum_sub hl]
  apply tsum_congr
  intro x
  dsimp [c, α]
  ring

/-- The source's quadratic gain holds for the actual `R = 1-L`, with
absolute constant one, in the full two-dimensional momentum neighborhood. -/
theorem infraredLocalization_quadraticGain
    (W : RGTranslationInvariantOrderedKernel) (ω : Fin 2)
    (q : Fin 2 → ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖rgOrderedKernelRemainderFourier W 1 (rgLocalQuadraticLabels ω) q‖ ≤
      rgOrderedKernelSpatialMoment W 1 2 * s ^ 2 := by
  rw [infraredLocalization_quadraticRemainder_eq]
  exact infraredOrderedKernel_quadraticGain W _ q hs hq

/-- The canonical local quartic multiplier is the actual zero-momentum
Fourier value (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredLocalization_quartic_eq (W : RGTranslationInvariantOrderedKernel)
    (q : Fin 4 → ℝ × ℝ) :
    rgOrderedKernelLocalizationFourier W 3 rgLocalQuarticLabels q =
      rgOrderedKernelFourier W 3 rgLocalQuarticLabels (fun _ => (0, 0)) := by
  simp [rgOrderedKernelLocalizationFourier, rgOrderedKernelQuarticLocalValue,
    rgOrderedKernelFermiJet]

/-- The source's quartic gain holds for the actual local quartic subtraction,
with absolute constant one (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredLocalization_quarticGain
    (W : RGTranslationInvariantOrderedKernel) (q : Fin 4 → ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖rgOrderedKernelRemainderFourier W 3 rgLocalQuarticLabels q‖ ≤
      rgOrderedKernelSpatialMoment W 3 1 * s := by
  rw [rgOrderedKernelRemainderFourier, infraredLocalization_quartic_eq]
  exact infraredOrderedKernel_quarticGain W _ q hs hq

/-- Same-flavor black/white labels, in either order (§5.4.1 [`sec:infrared-scales`]).
Labels retain the pair order. -/
@[expose] def InfraredQuadraticLabels (α : Fin 2 → Fin 4) : Prop :=
  (α 0).val / 2 = (α 1).val / 2 ∧ (α 0).val % 2 ≠ (α 1).val % 2

/-- The Taylor polynomial of the ordering's own Fourier transform.
The anchored root has zero derivative, leaving the two coordinates of q₁
(§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def infraredQuadraticTaylor
    (W : RGTranslationInvariantOrderedKernel) (α : Fin 2 → Fin 4)
    (q : Fin 2 → ℝ × ℝ) : ℂ :=
  (rgOrderedKernelFermiJet W 1 α).value +
    (q 1).1 * (rgOrderedKernelFermiJet W 1 α).firstDerivative 1 0 +
    (q 1).2 * (rgOrderedKernelFermiJet W 1 α).firstDerivative 1 1

/-- Source-faithful localization on ordered kernels (§5.4.1 [`sec:infrared-scales`]).
Every quadratic order uses its own first-order Taylor jet; every permutation
of the four distinct quartic labels uses its own value at zero. -/
@[expose] noncomputable def infraredOrderedLocalizationFourier
    (W : RGTranslationInvariantOrderedKernel) :
      (k : ℕ) → (Fin (k + 1) → Fin 4) →
        (Fin (k + 1) → ℝ × ℝ) → ℂ
  | 1, α, q => if InfraredQuadraticLabels α then infraredQuadraticTaylor W α q else 0
  | 3, α, _ => if Function.Injective α then
      rgOrderedKernelFourier W 3 α (fun _ => (0, 0)) else 0
  | _, _, _ => 0

/-- The ordered irrelevant remainder is precisely 1 − L. -/
@[expose] noncomputable def infraredOrderedRemainderFourier
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) : ℂ :=
  rgOrderedKernelFourier W k α q - infraredOrderedLocalizationFourier W k α q

/-- Agreement with the recursion's quadratic multiplier on canonical orders. -/
theorem infraredOrderedLocalization_canonicalQuadratic
    (W : RGTranslationInvariantOrderedKernel) (ω : Fin 2)
    (q : Fin 2 → ℝ × ℝ) :
    infraredOrderedLocalizationFourier W 1 (rgLocalQuadraticLabels ω) q =
      rgOrderedKernelLocalizationFourier W 1 (rgLocalQuadraticLabels ω) q := by
  rw [infraredLocalization_quadratic_eq]
  have h : InfraredQuadraticLabels (rgLocalQuadraticLabels ω) := by
    fin_cases ω <;> norm_num [InfraredQuadraticLabels, rgLocalQuadraticLabels]
  simp [infraredOrderedLocalizationFourier, h, infraredQuadraticTaylor,
    rgOrderedKernelFermiJet]
  ring

/-- Agreement with the recursion's quartic multiplier on its canonical order. -/
theorem infraredOrderedLocalization_canonicalQuartic
    (W : RGTranslationInvariantOrderedKernel) (q : Fin 4 → ℝ × ℝ) :
    infraredOrderedLocalizationFourier W 3 rgLocalQuarticLabels q =
      rgOrderedKernelLocalizationFourier W 3 rgLocalQuarticLabels q := by
  rw [infraredLocalization_quartic_eq]
  simp [infraredOrderedLocalizationFourier, rgLocalQuarticLabels, Function.injective_id]

/-- Taylor subtraction identity for every quadratic ordering (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredQuadraticTaylor_remainder_eq
    (W : RGTranslationInvariantOrderedKernel) (α : Fin 2 → Fin 4)
    (q : Fin 2 → ℝ × ℝ) :
    rgOrderedKernelFourier W 1 α q - infraredQuadraticTaylor W α q =
      ∑' x : RGAnchoredPositionTuple 1,
        W.coefficient 2 α x.1 *
          (rgOrderedKernelFourierPhase q x - 1 - infraredOrderedLinearTerm q x) := by
  let c := fun x : RGAnchoredPositionTuple 1 => W.coefficient 2 α x.1
  let z := fun (a : Fin 2) (x : RGAnchoredPositionTuple 1) =>
    (((if a = 0 then (x.1 1).1 else (x.1 1).2 : ℤ) : ℂ) * c x)
  have hz (a : Fin 2) : Summable (z a) := coordinate_summable W α a
  have hc : Summable c := by
    apply Summable.of_norm
    simpa [c] using W.moment_summable 1 α 0
  have heq (x : RGAnchoredPositionTuple 1) :
      c x * infraredOrderedLinearTerm q x =
        ((q 1).1 : ℂ) * Complex.I * z 0 x + ((q 1).2 : ℂ) * Complex.I * z 1 x := by
    have hx := x.2
    simp [infraredOrderedLinearTerm, Fin.sum_univ_two, sourceMomentumDot,
      rgIntegerDisplacement, hx, z]
    ring
  have hl : Summable (fun x => c x * infraredOrderedLinearTerm q x) := by
    simp_rw [heq]
    exact ((hz 0).mul_left _).add ((hz 1).mul_left _)
  have hsum : (∑' x, c x * infraredOrderedLinearTerm q x) =
      ((q 1).1 : ℂ) * Complex.I * rgOrderedKernelFirstMoment W 1 α 1 0 +
      ((q 1).2 : ℂ) * Complex.I * rgOrderedKernelFirstMoment W 1 α 1 1 := by
    simp_rw [heq]
    rw [(((hz 0).mul_left _).tsum_add ((hz 1).mul_left _))]
    simp only [tsum_mul_left]
    rfl
  have hpoly : infraredQuadraticTaylor W α q =
      rgOrderedKernelFourier W 1 α (fun _ => (0, 0)) +
        (q 1).1 * Complex.I * rgOrderedKernelFirstMoment W 1 α 1 0 +
        (q 1).2 * Complex.I * rgOrderedKernelFirstMoment W 1 α 1 1 := by
    simp [infraredQuadraticTaylor, rgOrderedKernelFermiJet]
    ring
  rw [hpoly]
  rw [add_assoc, ← hsum, sub_add_eq_sub_sub]
  rw [rgOrderedKernelFourier_at_Fermi_eq_tsum, rgOrderedKernelFourier,
    ← (rgOrderedKernelFourier_summable W 1 α q).tsum_sub hc,
    ← ((rgOrderedKernelFourier_summable W 1 α q).sub hc).tsum_sub hl]
  apply tsum_congr
  intro x
  dsimp [c]
  ring

/-- The ordered quadratic remainder gains two powers for both field orders. -/
theorem infraredOrderedLocalization_quadraticGain
    (W : RGTranslationInvariantOrderedKernel) (α : Fin 2 → Fin 4)
    (hα : InfraredQuadraticLabels α) (q : Fin 2 → ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖infraredOrderedRemainderFourier W 1 α q‖ ≤
      rgOrderedKernelSpatialMoment W 1 2 * s ^ 2 := by
  simp only [infraredOrderedRemainderFourier, infraredOrderedLocalizationFourier,
    if_pos hα]
  rw [infraredQuadraticTaylor_remainder_eq]
  exact infraredOrderedKernel_quadraticGain W α q hs hq

/-- The ordered quartic projection is its zero-momentum value even for
repeated labels: alternation makes that value zero (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredOrderedLocalization_quartic_eq
    (W : RGTranslationInvariantOrderedKernel) (α : Fin 4 → Fin 4)
    (q : Fin 4 → ℝ × ℝ) :
    infraredOrderedLocalizationFourier W 3 α q =
      rgOrderedKernelFourier W 3 α (fun _ => (0, 0)) := by
  classical
  by_cases h : Function.Injective α
  · simp [infraredOrderedLocalizationFourier, h]
  · have hc : ∃ i j, i ≠ j ∧ α i = α j := by
      simpa only [Function.Injective, not_forall, not_imp, exists_prop,
        and_comm] using h
    obtain ⟨i, j, hij, heq⟩ := hc
    simp [infraredOrderedLocalizationFourier, h,
      infraredFermiValue_repeated W 3 α i j hij heq]

/-- The ordered quartic remainder gains one power for every label ordering,
including all repeated-label choices (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredOrderedLocalization_quarticGain
    (W : RGTranslationInvariantOrderedKernel) (α : Fin 4 → Fin 4)
    (q : Fin 4 → ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖infraredOrderedRemainderFourier W 3 α q‖ ≤
      rgOrderedKernelSpatialMoment W 3 1 * s := by
  rw [infraredOrderedRemainderFourier, infraredOrderedLocalization_quartic_eq]
  exact infraredOrderedKernel_quarticGain W α q hs hq

end TiltedIsing.Impl.RG
