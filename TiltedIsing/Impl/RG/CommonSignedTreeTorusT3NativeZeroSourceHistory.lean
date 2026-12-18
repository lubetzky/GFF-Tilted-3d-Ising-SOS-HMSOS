-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeTerminal
import all TiltedIsing.Impl.Transfer.LastModeShellAbsorption
import Mathlib.Tactic

/-! # The common native scalar history at all stops -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Transfer

/-- Every incoming native state records the last ratios of the same
successor history. This identifies the absorption ratios on every
prefix of a supplied terminal state. -/
theorem PhysicalT3ReferenceHistory.scalar_prefix
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) :
    let z j := KernelChart.z (u j).1
    z 0 = 0 ∧ ∀ j k, k ≤ j → physicalShellRatio (u j).1 k = z k := by
  intro z
  have hz : z 0 = 0 := by
    change KernelChart.z (u 0).1 = 0
    rw [h.1]
    rfl
  refine ⟨hz, ?_⟩
  intro j
  induction j with
  | zero =>
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact physicalShellRatio_at_last _
  | succ j ih =>
    intro k hk
    by_cases hLast : k = j+1
    · subst k
      exact physicalShellRatio_at_last _
    · have hle : k ≤ j := by omega
      have he :
          physicalShellRatio (u (j+1)).1 k = physicalShellRatio (u j).1 k := by
        unfold physicalShellRatio
        simp only [dite_eq_left hk, dite_eq_left hle]
        have hstep := h.2 j
        dsimp only at hstep
        have hCarry (v : Fin (j+1)) :
            ((u (j+1)).1 (Fin.castSucc v)).2 = ((u j).1 v).2 := by
          simp only [hstep, Fin.snoc_castSucc]
        exact hCarry ⟨k, Nat.lt_succ_of_le hle⟩
      exact he.trans (ih k hle)

/-- The product in the native terminal denominator and the kinetic grid
readout is taken from the same ratios on every prefix. -/
theorem PhysicalT3ReferenceHistory.scalar_normalization
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (j k : ℕ) (hk : k ≤ j) :
    criticalComplexCumulativeNormalization (physicalShellRatio (u j).1) k =
      criticalComplexCumulativeNormalization (fun i => KernelChart.z (u i).1) k :=
  criticalComplexCumulativeNormalization_congr_prefix k (fun i hi => h.scalar_prefix.2 j i (hi.trans hk))

/-- On a fixed quarter-disc for the incoming ratios, inverse normalization
grows by at most 4/3 per step. Multiplication by the outgoing dyadic
radius leaves the strict geometric factor 2/3. -/
theorem physicalT3_nativeKineticHistory_guards_of_ratios
    (A : AdaptedInfraredCutoffData) (z : ℕ → ℂ)
    {d I margin : ℝ} (hd : A.shell.dStar.val ≤ d) (hI : 0 ≤ I) (hm : 0 ≤ margin)
    (hsmall : margin * I * d ≤ 1) (hπ : I * d / 2 < Real.pi)
    (hLocal : ∀ w, I * d / 2 < shellLocalRadius A.shell.toShellDispersionData w)
    (hz : ∀ j, ‖z (j+1)‖ ≤ 1 / 4) :
    let Z := criticalComplexCumulativeNormalization z
    ∀ j, let s := infraredScale A.shell (j+1)
      Z j ≠ 0 ∧ ‖Z j‖⁻¹ ≤ (4/3 : ℝ)^j ∧
      s ≤ (d/2) * ‖Z j‖ ∧ margin * I * s ≤ ‖Z j‖ / 2 ∧ I * s < Real.pi ∧
      ∀ w, I * s < shellLocalRadius A.shell.toShellDispersionData w := by
  intro Z
  have hnorm (j : ℕ) : (3/4 : ℝ)^j ≤ ‖Z j‖ := by
    induction j with
    | zero => simp [Z, criticalComplexCumulativeNormalization]
    | succ j ih =>
      have hratio : (3/4 : ℝ) ≤ ‖1 + z (j+1)‖ := by
        linarith [norm_one_add_ge (x := z (j+1)), hz j]
      rw [pow_succ, show Z (j+1) = Z j * (1 + z (j+1)) from rfl, norm_mul]
      exact mul_le_mul ih hratio (by norm_num) (norm_nonneg _)
  intro j s
  have hZ : 0 < ‖Z j‖ := (by positivity : 0 < (3/4 : ℝ)^j).trans_le (hnorm j)
  have hInv : ‖Z j‖⁻¹ ≤ (4/3 : ℝ)^j := by
    calc
      _ ≤ ((3/4 : ℝ)^j)⁻¹ := (inv_le_inv₀ hZ (by positivity)).2 (hnorm j)
      _ = _ := by rw [← inv_pow]; norm_num
  have hd₀ : 0 ≤ d := A.shell.dStar.property.le.trans hd
  have hs : s ≤ d / (2 : ℝ)^(j+1) := div_le_div_of_nonneg_right hd (by positivity)
  have hw : s / ‖Z j‖ ≤ d / 2 := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (d / (2 : ℝ)^(j+1)) * ((4/3 : ℝ)^j) :=
        mul_le_mul hs hInv (inv_nonneg.mpr hZ.le) (by positivity)
      _ = d / 2 * ((4/3 : ℝ)^j / 2^j) := by
        rw [pow_succ]
        ring
      _ = d / 2 * (2/3 : ℝ)^j := by rw [← div_pow]; norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))
  have hsZ := (div_le_iff₀ hZ).mp hw
  have hcurv : margin * I * s ≤ ‖Z j‖ / 2 := by
    calc
      _ ≤ margin * I * ((d/2) * ‖Z j‖) := mul_le_mul_of_nonneg_left hsZ (mul_nonneg hm hI)
      _ = (margin * I * d) * (‖Z j‖ / 2) := by ring
      _ ≤ 1 * (‖Z j‖ / 2) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := one_mul _
  have hs' : I * s ≤ I * d / 2 := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hI
    refine hs.trans (div_le_div_of_nonneg_left hd₀ (by norm_num) ?_)
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ j+1 by omega)
  exact ⟨norm_pos_iff.mp hZ, hInv, hsZ, hcurv, hs'.trans_lt hπ, fun w => hs'.trans_lt (hLocal w)⟩

/-- On an unselected native index, splitting the absorbed slow covariance
uses the actual regular contraction and the next slow covariance in its
outgoing units. The same inverse field factor applies to both lines. -/
theorem physicalT3_nativeRegularCovarianceSplit_of_referenceHistory
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u)
    (selected : Fin 2 → Fin G.modes) (j : ℕ)
    (i : {i : Fin G.modes // i ∉ Finset.univ.image selected}) :
    let z k := KernelChart.z (u k).1
    let Z := criticalComplexCumulativeNormalization z
    let q := physicalT3NativeMomentum G A i.val
    let L := linearDispersion A.shell (G.grid i.val).1 q
    let R := localDispersion A.shell (G.grid i.val).1 q - L
    let χ := (nativeAdaptedInfraredCutoff A j q : ℂ)
    let χ' := (nativeAdaptedInfraredCutoff A (j+1) q : ℂ)
    let ζ := 1 + z j
    let ν := (1 + z j * χ) * L + R / Z (j-1)
    ζ ≠ 0 →
    χ / ν = ζ⁻¹ *
      (physicalTorusGridMatrix G A j (u j).1 i.val i.val + χ' / (L + R / Z j)) := by
  intro z Z q L R χ χ' ζ ν hζ
  have hZ : Z j = Z (j-1) * ζ := by
    cases j with
    | zero =>
      have hz : z 0 = 0 := h.scalar_prefix.1
      change Z 0 = Z 0 * (1 + z 0)
      rw [hz, add_zero, mul_one]
    | succ j => rfl
  have hCov : physicalTorusGridMatrix G A j (u j).1 i.val i.val = ζ * ((χ - χ') / ν) := by
    rw [physicalTorusGridMatrix_eq_grid]
    unfold finiteVolumeBBFGridCovariance
    rw [Matrix.diagonal_apply_eq]
    change criticalComplexShells (physicalNativeShellChart A) (physicalShellRatio (u j).1)
      false j (G.grid i.val).1 q = _
    rw [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_eq_right Bool.false_ne_true,
      h.scalar_prefix.2 j j le_rfl, h.scalar_normalization j (j-1) (Nat.sub_le ..)]
    simp only [adaptedInfraredShellCutoff, Complex.ofReal_sub]
    rfl
  rw [hCov, mul_add, ← mul_assoc, inv_mul_cancel₀ hζ, one_mul]
  suffices hh : χ' / ν = ζ⁻¹ * (χ' / (L + R / Z j)) by rw [← hh]; ring
  by_cases hzero : χ' = 0
  · simp only [hzero, zero_div, mul_zero]
  · have hcut : χ = 1 := by
      have hbefore : adaptedInfraredCutoff (physicalNativeShellChart A) j q = 1 := by
        apply adaptedCutoff_prev_eq_one_of_succ_ne_zero (physicalNativeShellChart A) j q
        intro he
        exact hzero (Complex.ofReal_eq_zero.mpr he)
      change (adaptedInfraredCutoff (physicalNativeShellChart A) j q : ℂ) = 1
      rw [hbefore, Complex.ofReal_one]
    have hν : ν = ζ * (L + R / Z j) := by
      change (1 + z j * χ) * L + R / Z (j-1) = _
      rw [hcut, mul_one, hZ, mul_add, div_mul_eq_div_div]
      change ζ * L + R / Z (j-1) = ζ * L + ζ * (R / Z (j-1) / ζ)
      rw [mul_div_cancel₀ _ hζ]
    rw [hν]
    simp only [div_eq_mul_inv, mul_inv]
    ring

end TiltedIsing.Impl.RG.Packet3
