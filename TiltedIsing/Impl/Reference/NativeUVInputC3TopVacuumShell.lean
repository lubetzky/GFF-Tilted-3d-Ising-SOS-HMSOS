-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumTrace
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.RG.ReferenceUVTorusScalarTestLinear
import Mathlib.Tactic

/-! # Per-area compact-width vacuum shell readout -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Opening one interaction of the per-area vacuum gives the pinned
two-source trace. The area cancels before the two bands are compared. -/
theorem nativeUVC3TopVacuumCoefficient_succ_eq_pinnedTrace
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (top : NativeUVC3TopDilation) (h M r : ℕ) (hh : h ≤ M+1)
    (vInf : ℝ) (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (hev : ∀ z, nativeUVTorusPotential L w hL hw (-z) = nativeUVTorusPotential L w hL hw z)
    (hb : ∀ z, ‖nativeUVTorusPotential L w hL hw z‖ ≤ vInf) :
    let v := nativeUVTorusPotential L w hL hw
    let χ : Fin 2 → Bool := fun i => decide (i = 0)
    let U := nativeUVC3TopCoefficient L w hL hw top h M r χ Fin.elim0 (.inr 1)
    (↑(r+1) : ℂ) * nativeUVC3TopVacuumCoefficient L w hL hw top h M r.succ =
      2 * ∫ᵛ z, v z ∂[ContinuousLinearMap.mul ℝ ℂ;
        U.map (referenceUV_torusScalarDisplacement L)] := by
  intro v χ U
  have H := nativeUVC3TopVacuumCoeff_succ L hL top h M r (by exact_mod_cast hh) v hv hev vInf hb
  dsimp only at H
  have hχ : (Fin.addCases (motive := fun _ : Fin (0+2) => Bool)
      (Fin.elim0 : Fin 0 → Bool) (fun i : Fin 2 => decide (i = 0))) = χ := by
    funext i
    fin_cases i <;> decide
  rw [hχ] at H
  change (↑(r+1) : ℂ) * (((L : ℂ)^2)⁻¹ * grassmannScalarPart _
    (diracSuccessiveConnectedCoefficient [-nativeUVC3TopBandCovarianceOn L hL top h M (M+1)]
      (referenceDensityTorusInteraction L hL (M+1) 1 (referenceUV_potentialFourier L v))
      (r+1))) = _
  rw [mul_left_comm, H]
  have harea : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  rw [mul_comm (2 : ℂ) ((L : ℂ)^2), mul_assoc ((L : ℂ)^2), ← mul_assoc,
    inv_mul_cancel₀ harea, one_mul]
  rfl

/-- The actual scalar vacuum increment reads the signed mixed-source
difference, including the partial shell where the upper band is empty. -/
theorem nativeUVC3TopVacuumCoefficient_shell_readout
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (top : NativeUVC3TopDilation)
    (h M r : ℕ) (hh : h ≤ M+1) (vInf : ℝ)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (hev : ∀ z, nativeUVTorusPotential L w hL hw (-z) = nativeUVTorusPotential L w hL hw z)
    (hb : ∀ z, ‖nativeUVTorusPotential L w hL hw z‖ ≤ vInf) :
    let v := nativeUVTorusPotential L w hL hw
    let χ : Fin 2 → Bool := fun i => decide (i = 0)
    let upper : NativeUVC3TopDilation := if h = M + 1 then ⟨1, by norm_num⟩ else top
    let retained := min h M
    let U (t : NativeUVC3TopDilation) (k : ℕ) :=
      nativeUVC3TopCoefficient L w hL hw t k M r χ Fin.elim0 (.inr 1)
    (↑(r+1) : ℂ) *
      (nativeUVC3TopVacuumCoefficient L w hL hw top (h-1) M r.succ -
        nativeUVC3TopVacuumCoefficient L w hL hw upper retained M r.succ) =
      2 * ∫ᵛ z, v z ∂[ContinuousLinearMap.mul ℝ ℂ;
        (U top (h-1) - U upper retained).map (referenceUV_torusScalarDisplacement L)] := by
  intro v χ upper retained U
  let D := referenceUV_torusScalarDisplacement L
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hfin (t : NativeUVC3TopDilation) (k : ℕ) : IsFiniteMeasure (U t k).variation := by
    have : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
    change IsFiniteMeasure (referenceUV_symmetrizeCoefficient
      (nativeUVC3TopOrderedCoefficient (r := r) L hL v t k M) χ Fin.elim0 (.inr 1)).variation
    exact referenceUV_symmetrizeCoefficient_finiteVariation _
      (fun χ' α' j => nativeUVC3TopOrderedCoefficient_finiteVariation L hL v hv t k M χ' α' j)
      χ Fin.elim0 (.inr 1)
  have hI (t : NativeUVC3TopDilation) (k : ℕ) : ((U t k).map D).Integrable v := by
    have := hfin t k
    exact Integrable.of_bound hv.aestronglyMeasurable vInf (Filter.Eventually.of_forall hb)
  have hretained : retained ≤ M+1 := (min_le_right _ _).trans (Nat.le_succ _)
  rw [mul_sub, nativeUVC3TopVacuumCoefficient_succ_eq_pinnedTrace
    L w hL hw top (h-1) M r (by omega) vInf hv hev hb,
    nativeUVC3TopVacuumCoefficient_succ_eq_pinnedTrace
      L w hL hw upper retained M r hretained vInf hv hev hb, ← mul_sub]
  congr 1
  change _ = ∫ᵛ z, v z ∂[B; VectorMeasure.mapGm D (U top (h-1) - U upper retained)]
  rw [map_sub]
  exact (VectorMeasure.integral_sub_vectorMeasure (hI top (h-1)) (hI upper retained)).symm

private theorem nativeUVWeight_one_le {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    (c : ℝ) (hc : 0 ≤ c) (x : I → X) : 1 ≤ nativeUVWeight c x := by
  classical
  let s := Finset.univ.image x
  have hlen : 0 ≤ nativeUVTreeLength s := by
    unfold nativeUVTreeLength
    apply Real.sInf_nonneg
    rintro _ ⟨T, _, rfl⟩
    unfold referenceUV_steinerTreeCost
    exact Finset.sum_nonneg fun e _ => steinerEdge_nonneg s e
  change 1 ≤ ENNReal.ofReal ((1 + Metric.diam (s : Set X))^2 *
    Real.exp (c * nativeUVTreeLength s))
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Metric.diam_nonneg (s := (s : Set X))]))
    (Real.one_le_exp (mul_nonneg hc hlen))

/-- The all-order vacuum increment is paid by the two-source bound
with one extra power of the coupling radius. The bound is per unit area. -/
theorem nativeUVC3TopVacuumShellSeries_le_of_twoSource
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hM : h ≤ M+1) (κ vInf : ℝ) (hκ : 0 ≤ κ)
    (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (hev : ∀ z, nativeUVTorusPotential L w hL hw (-z) = nativeUVTorusPotential L w hL hw z)
    (hvInf : ∀ z, ‖nativeUVTorusPotential L w hL hw z‖ ≤ vInf)
    (γ B : ℝ≥0∞)
    :
    let upper : NativeUVC3TopDilation := if h = M+1 then ⟨1, by norm_num⟩ else top
    (hB : (∑' r, γ^r * nativeUVFamilyMass (f := 0) (m := 2)
      (fun x => nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x))
      (fun χ α =>
        nativeUVC3TopCoefficient L w hL hw top (h-1) M r χ α (.inr 1) -
        nativeUVC3TopCoefficient L w hL hw upper (min h M) M r χ α (.inr 1))) ≤ B) →
    (∑' r, γ^r * nativeUVC3TopScalarShellMass L w hL hw top κ h M 0 r) ≤
      2 * ENNReal.ofReal vInf * γ * B := by
  classical
  intro upper hB
  let v := nativeUVTorusPotential L w hL hw
  let D := referenceUV_torusScalarDisplacement L
  let C := ContinuousLinearMap.mul ℝ ℂ
  let χ₀ : Fin 2 → Bool := fun i => decide (i = 0)
  let U (r : ℕ) (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) :=
    nativeUVC3TopCoefficient L w hL hw top (h-1) M r χ α (.inr 1) -
      nativeUVC3TopCoefficient L w hL hw upper (min h M) M r χ α (.inr 1)
  let S r := nativeUVFamilyMass (fun x => nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x)) (U r)
  have hzero (t : NativeUVC3TopDilation) (k : ℕ) : nativeUVC3TopVacuumCoefficient L w hL hw t k M 0 = 0 := by
    simp [nativeUVC3TopVacuumCoefficient, diracSuccessiveConnectedCoefficient,
      diracLogMomentCoefficient]
  have hstep (r : ℕ) :
      nativeUVC3TopScalarShellMass L w hL hw top κ h M 0 r.succ ≤ 2 * ENNReal.ofReal vInf * S r := by
    let μ := U r χ₀ Fin.elim0
    have hread := nativeUVC3TopVacuumCoefficient_shell_readout L w hL hw top h M r hM vInf hv hev hvInf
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
        _ ≤ μ.variation Set.univ := by
          calc
            _ ≤ (Measure.map D μ.variation) Set.univ := VectorMeasure.variation_map_le _
            _ = μ.variation (D ⁻¹' Set.univ) :=
              Measure.map_apply (show Measurable D from referenceUV_torusScalarDisplacement_measurable L)
                MeasurableSet.univ
            _ = _ := by rw [Set.preimage_univ]
        _ ≤ ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂μ.variation := by
          rw [← lintegral_one]
          exact lintegral_mono fun x => nativeUVWeight_one_le κ hκ _
        _ ≤ _ := by
          unfold S nativeUVFamilyMass
          exact (Finset.single_le_sum (f := fun α =>
            ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U r χ₀ α).variation)
            (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0)).trans
            (Finset.single_le_sum (f := fun χ => ∑ α,
              ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus L ∘ x) ∂(U r χ α).variation)
              (fun _ _ => zero_le) (Finset.mem_univ χ₀))
    simp only [nativeUVC3TopScalarShellMass, lt_self_iff_false, dite_false]
    calc
      _ ≤ ‖(↑(r+1) : ℂ) * _‖ₑ := by rw [enorm_mul]; exact le_mul_of_one_le_left' hr
      _ = 2 * ‖(∫ᵛ z, v z ∂[C; μ.map D])‖ₑ := by
        rw [hread, enorm_mul]
        norm_num [← ofReal_norm]
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (hpair.trans (mul_le_mul' le_rfl hvar))
  have hfirst : nativeUVC3TopScalarShellMass L w hL hw top κ h M 0 0 = 0 := by
    simp [nativeUVC3TopScalarShellMass, hzero]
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
