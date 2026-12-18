-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputOneStep
public import TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarTestLinear
import Mathlib.Tactic

/-! # The vacuum shell from the signed two-source readout -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- See the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. Opening a vacuum vertex and
subtracting the two bands before testing retains the mixed-source sign
and cancels the translation area. Both bands use the same upper carrier. -/
theorem nativeUVVacuumCoefficient_shell_readout
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (h M r : ℕ) (hM : h ≤ M)
    (vInf : ℝ) (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (hev : ∀ z, nativeUVTorusPotential L w hL hw (-z) = nativeUVTorusPotential L w hL hw z)
    (hvInf : ∀ z, ‖nativeUVTorusPotential L w hL hw z‖ ≤ vInf) :
    let v := nativeUVTorusPotential L w hL hw
    let χ : Fin 2 → Bool := fun i => decide (i = 0)
    let U (k : ℕ) := nativeUVCoefficient L hL w hw k M r χ Fin.elim0 (.inr 1)
    (↑(r+1) : ℂ) *
      (nativeUVVacuumCoefficient L w hL hw (h-1) M r.succ -
        nativeUVVacuumCoefficient L w hL hw h M r.succ) =
      2 * ∫ᵛ z, v z ∂[ContinuousLinearMap.mul ℝ ℂ;
        (U (h-1) - U h).map (referenceUV_torusScalarDisplacement L)] := by
  intro v χ U
  let D := referenceUV_torusScalarDisplacement L
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hread (k : ℕ) (hk : k ≤ M) :
      (↑(r+1) : ℂ) * nativeUVVacuumCoefficient L w hL hw k M r.succ =
        2 * ∫ᵛ z, v z ∂[B; (U k).map D] := by
    have hcast : (k : ℤ) + ((M-k : ℕ) : ℤ) = M := by omega
    have H := gmt20UVBand_vacuumCoeff_succ_general L hL M k (M-k) r hcast.le v hv hev vInf hvInf
    have hχ : (Fin.addCases (motive := fun _ : Fin (0+2) => Bool)
        (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))) = χ := by
      funext i
      fin_cases i <;> decide
    dsimp only at H
    rw [hcast, hχ] at H
    change (↑(r+1) : ℂ) * (_⁻¹ * _) = _
    rw [mul_left_comm, H]
    have harea : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
    rw [mul_comm (2 : ℂ) ((L : ℂ)^2), mul_assoc ((L : ℂ)^2), ← mul_assoc,
      inv_mul_cancel₀ harea, one_mul]
    rfl
  have hU (k : ℕ) : IsFiniteMeasure (U k).variation :=
    referenceUV_torusCoefficient_finiteVariation L hL v χ Fin.elim0 M k (M-k) (.inr 1)
  have hI (k : ℕ) : ((U k).map D).Integrable v := by
    have := hU k
    exact Integrable.of_bound hv.aestronglyMeasurable vInf (Filter.Eventually.of_forall hvInf)
  rw [mul_sub, hread (h-1) (by omega), hread h hM, ← mul_sub]
  congr 1
  change _ = ∫ᵛ z, v z ∂[B; VectorMeasure.mapGm D (U (h-1) - U h)]
  rw [map_sub]
  exact (VectorMeasure.integral_sub_vectorMeasure (hI (h-1)) (hI h)).symm

/-- The all-order vacuum increment is paid by the two-source bound
with one extra power of the coupling radius. The bound is per unit area. -/
theorem nativeUVVacuumShellSeries_le_of_twoSource
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (h M : ℕ) (hM : h ≤ M) (κ vInf : ℝ) (hκ : 0 ≤ κ)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (hev : ∀ z, nativeUVTorusPotential L w hL hw (-z) = nativeUVTorusPotential L w hL hw z)
    (hvInf : ∀ z, ‖nativeUVTorusPotential L w hL hw z‖ ≤ vInf)
    (γ B : ℝ≥0∞)
    (hB : (∑' r, γ^r * nativeUVFamilyMass (f := 0) (m := 2)
      (referenceUV_torusSteinerWeight L κ)
      (fun χ α =>
        nativeUVCoefficient L hL w hw (h-1) M r χ α (.inr 1) -
        nativeUVCoefficient L hL w hw h M r χ α (.inr 1))) ≤ B) :
    (∑' r, γ^r * nativeUVScalarShellMass L w hL hw κ h M 0 r) ≤
      2 * ENNReal.ofReal vInf * γ * B := by
  classical
  let v := nativeUVTorusPotential L w hL hw
  let D := referenceUV_torusScalarDisplacement L
  let C := ContinuousLinearMap.mul ℝ ℂ
  let χ₀ : Fin 2 → Bool := fun i => decide (i = 0)
  let U (r : ℕ) (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) :=
    nativeUVCoefficient L hL w hw (h-1) M r χ α (.inr 1) -
      nativeUVCoefficient L hL w hw h M r χ α (.inr 1)
  let S r := nativeUVFamilyMass (referenceUV_torusSteinerWeight L κ) (U r)
  have hzero (k : ℕ) : nativeUVVacuumCoefficient L w hL hw k M 0 = 0 := by
    simp [nativeUVVacuumCoefficient, diracSuccessiveConnectedCoefficient,
      diracLogMomentCoefficient]
  have hstep (r : ℕ) :
      nativeUVScalarShellMass L w hL hw κ h M 0 r.succ ≤ 2 * ENNReal.ofReal vInf * S r := by
    let μ := U r χ₀ Fin.elim0
    have hread := nativeUVVacuumCoefficient_shell_readout L w hL hw h M r hM vInf hv hev hvInf
    change _ = 2 * ∫ᵛ z, v z ∂[C; μ.map D] at hread
    have hr : (1 : ℝ≥0∞) ≤ ‖(↑(r+1) : ℂ)‖ₑ := by
      rw [← ofReal_norm, Complex.norm_natCast]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le r)
    have hpair : ‖(∫ᵛ z, v z ∂[C; μ.map D])‖ₑ ≤
        ENNReal.ofReal vInf * (μ.map D).variation Set.univ := by
      have ht : ‖(∫ᵛ z, v z ∂[C; μ.map D])‖ₑ ≤ referenceUV_torusScalarTestNorm L v (μ.map D) := by
        simpa [referenceUV_torusScalarTest, C] using
          referenceUV_torusScalarTest_pair_le L v (μ.map D) 0 false
      exact ht.trans (referenceUV_torusScalarTestNorm_le_variation L v _ (fun z => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hvInf z)) _)
    have hvar : (μ.map D).variation Set.univ ≤ S r := by
      calc
        _ ≤ ∫⁻ x, referenceUV_torusScalarEdgeWeight L κ x ∂(μ.map D).variation := by
          rw [← lintegral_one]
          exact lintegral_mono (referenceUV_torusScalarEdgeWeight_one_le L κ hκ)
        _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation :=
          referenceUV_torusScalarDisplacement_weightedVariation_le L κ μ
        _ ≤ _ := by
          unfold S nativeUVFamilyMass
          exact (Finset.single_le_sum (f := fun α =>
            ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U r χ₀ α).variation)
            (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0)).trans
            (Finset.single_le_sum (f := fun χ => ∑ α,
              ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U r χ α).variation)
              (fun _ _ => zero_le) (Finset.mem_univ χ₀))
    simp only [nativeUVScalarShellMass, lt_self_iff_false, dite_false]
    calc
      _ ≤ ‖(↑(r+1) : ℂ) * _‖ₑ := by rw [enorm_mul]; exact le_mul_of_one_le_left' hr
      _ = 2 * ‖(∫ᵛ z, v z ∂[C; μ.map D])‖ₑ := by
        rw [hread, enorm_mul]
        norm_num [← ofReal_norm]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (hpair.trans (mul_le_mul' le_rfl hvar))
  have hfirst : nativeUVScalarShellMass L w hL hw κ h M 0 0 = 0 := by
    simp [nativeUVScalarShellMass, hzero]
  rw [tsum_eq_zero_add' ENNReal.summable, hfirst, mul_zero, zero_add]
  calc
    _ ≤ ∑' r, γ ^ (r+1) * (2 * ENNReal.ofReal vInf * S r) :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hstep r)
    _ = (2 * ENNReal.ofReal vInf * γ) * ∑' r, γ ^ r * S r := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      rw [pow_succ]
      ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl hB

end TiltedIsing.Impl.Reference
