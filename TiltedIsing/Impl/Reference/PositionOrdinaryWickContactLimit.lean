-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionConnectedContactSeries
public import TiltedIsing.Impl.Reference.PositionOrdinaryContactLimit
import TiltedIsing.Impl.Reference.PositionContactSeriesLimit
import Mathlib.Tactic

/-! # Large-period summation of the ordinary Wick contact rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- For fixed plane words, the absolute ordinary contact mass of each
contracted tuple is bounded by its undivided engineering mass. -/
theorem nativePositionOrdinaryWickContact_enorm_le_undividedMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ a : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹ / 2) * (packet7InitialRadius D / 2 * L))]
    (hκ : 0 < κ) (ha : 0 < a) (U : NativePositionWords labels)
    (lab : NativePositionLocalLabel 0) {r : ℕ} (p : NativePositionShellTuple I 0 r) :
    let R := ((2 : ℝ)^j)⁻¹
    let ζ := nativeDivisor D g (j+1)
    let C := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ *
      (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    (∑' K, ‖nativePositionConnectedContactRowT labels D g j L lab U p K‖ₑ) ≤
      C * nativePositionUndividedTupleEngineeringMass labels D g j L κ a U p := by
  classical
  intro R ζ C
  let T := packet7InitialRadius D / 2 * L
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let hf (i : Fin (r+1)) := labels.even _ (p i)
  let β (i : Fin (r+1)) := labels.colors _ (p i)
  let dirs (i : Fin (r+1)) := labels.directions _ (p i)
  let e := nativePositionRetainedSubsetSlotsEquiv hf β
  let factor : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
  have hFactor : ‖factor‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    simp only [factor, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
  let weight (K : NativePositionRetainedSubset _ β) :=
    ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  let spatial (K : NativePositionRetainedSubset _ β)
      (μ : VectorMeasure ((Fin K.degree ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂μ.variation
  let price (K : NativePositionRetainedSubset _ β) :=
    weight K * spatial K (nativePositionUndividedTupleRow labels D g j L U p (e.symm K))
  have hSum : (∑' K, price K) = nativePositionUndividedTupleEngineeringMass labels D g j L κ a U p := by
    rw [← e.tsum_eq, tsum_fintype]
    apply Finset.sum_congr rfl
    intro k _
    rfl
  calc
    _ ≤ ∑' K : {K : NativePositionRetainedSubset _ β // 0 < K.pairs}, C * price K.val := by
      apply ENNReal.tsum_le_tsum
      intro K
      let keep : Fin 0 → Σ i : Fin (r+1), Fin (nativePositionTupleSector 0 i).val := Fin.elim0
      let row : VectorMeasure ((Fin K.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ :=
        nativePositionUndividedTupleRow labels D g j L U p (e.symm K.val)
      have hRow : K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i))
          (fun i => if nativePositionTupleSector 0 i = 0 then 1 else (nativeDivisor D g j)⁻¹)
          factor = factor • row := by
        have hScale (i : Fin (r+1)) : nativePositionTupleSector 0 i = 0 := by
          cases i using Fin.cases <;> rfl
        simp only [hScale, ite_true]
        rw [NativePositionRetainedSubset.coefficient_eq_smul_unit]
        simp only [one_pow, Finset.prod_const_one, mul_one]
        have hKeep : nativePositionTupleSource (m := 0) (r := r) = keep :=
          funext fun x => x.elim0
        simp only [hKeep]
        congr 1
      change ‖nativePositionContactAmplitude (K.val.trim dirs (nativePositionSourceDegree_le 0))
        (nativePositionTrimGeometryT T R hR) K.val.colors ζ
        (K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i))
          (fun i => if nativePositionTupleSector 0 i = 0 then 1 else (nativeDivisor D g j)⁻¹)
          factor) lab‖ₑ ≤ _
      rw [hRow]
      refine (nativePositionContactAmplitudeT_enorm_le_engineeringMass
        (K.val.trim dirs (nativePositionSourceDegree_le 0)) T κ R a hR hκ ha
        K.val.colors ζ (factor • row) lab).trans ?_
      have hSpatial : spatial K.val (factor • row) ≤ spatial K.val row := by
        unfold spatial
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
          smul_eq_mul, ← enorm_eq_nnnorm]
        exact mul_le_of_le_one_left' hFactor
      change C * (weight K.val * spatial K.val (factor • row)) ≤
        C * (weight K.val * spatial K.val row)
      gcongr
    _ ≤ ∑' K, C * price K :=
      ENNReal.tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun K : NativePositionRetainedSubset _ β => 0 < K.pairs))
        (fun K => C * price K)
    _ = _ := by rw [ENNReal.tsum_mul_left, hSum]

end TiltedIsing.Impl.Reference.Packet7R1
