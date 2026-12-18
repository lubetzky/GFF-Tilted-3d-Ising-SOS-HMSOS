-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
import all TiltedIsing.Impl.RG.TorusFatTransformationAreaBridge
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import Mathlib.Tactic

/-! # The common diameter weight on the ultraviolet tails -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

private theorem sampledUV_frobenius_entry_le (u v w z : ℝ) :
    |u| ≤ rgMatrixFrobenius u v w z ∧ |v| ≤ rgMatrixFrobenius u v w z ∧
      |w| ≤ rgMatrixFrobenius u v w z ∧ |z| ≤ rgMatrixFrobenius u v w z := by
  unfold rgMatrixFrobenius
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← Real.sqrt_sq_eq_abs] <;>
    apply Real.sqrt_le_sqrt <;> linarith [sq_nonneg u, sq_nonneg v, sq_nonneg w, sq_nonneg z]

/-- In the actual first-step mode coordinates, every difference of torus
positions has a lift of size at most twice the common shape bound times
the torus scale. Rounding the two period coordinates gives the lift
(Definition 4.3 [`def:rg-admissible`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVModeDistance_le_scale
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    finiteVolumeJetDistance (torusFirstStepModePeriodLattice T) q ≤
      2 * F.shapeConstant * (T.scale : ℝ) := by
  let N : ℝ := T.scale
  have hN : 0 < N := by
    change (0 : ℝ) < (T.scale : ℕ)
    exact_mod_cast T.scale.pos
  let B := T.basis
  have hshape := F.bounded_shape T hT
  have hfrob : rgMatrixFrobenius ((B.a : ℝ) / N) ((B.b : ℝ) / N)
      ((B.c : ℝ) / N) ((B.d : ℝ) / N) ≤ F.shapeConstant := by
    unfold rgTorusShapeNorm at hshape
    exact le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hshape
  obtain ⟨ha, hb, hc, hd⟩ := sampledUV_frobenius_entry_le
    ((B.a : ℝ) / N) ((B.b : ℝ) / N) ((B.c : ℝ) / N) ((B.d : ℝ) / N)
  have hentry (x : ℤ) (hx : |(x : ℝ) / N| ≤ F.shapeConstant) :
      |(x : ℝ)| ≤ F.shapeConstant * N := by
    rwa [abs_div, abs_of_pos hN, div_le_iff₀ hN] at hx
  let v := (torusFirstStepModeQuotientEquiv T).symm q
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective (rgPeriodLattice B) v
  let xy := torusCutCoordinates B (realHex x)
  let u : HexCoord := x - rgTorusPeriodVectorRaw B ⌊xy.1⌋ ⌊xy.2⌋
  have hu : (u : HexCoord ⧸ rgPeriodLattice B) = v := by
    change QuotientAddGroup.mk' _ (x - _) = v
    have hperiod : QuotientAddGroup.mk' (rgPeriodLattice B)
        (rgTorusPeriodVectorRaw B ⌊xy.1⌋ ⌊xy.2⌋) = 0 :=
      (QuotientAddGroup.eq_iff_sub_mem (x := rgTorusPeriodVectorRaw B ⌊xy.1⌋ ⌊xy.2⌋)
        (y := 0)).mpr (by simpa using rgTorusPeriodVectorRaw_mem B ⌊xy.1⌋ ⌊xy.2⌋)
    rw [map_sub, hx, hperiod, sub_zero]
  have hqu : (torusFirstStepModeCoordinates u : HexCoord ⧸ torusFirstStepModePeriodLattice T) = q := by
    rw [← torusFirstStepModeQuotientEquiv_mk T u, hu]
    exact (torusFirstStepModeQuotientEquiv T).apply_symm_apply q
  have hxy := rgTorusPeriodMap_cutCoordinates B (realHex x)
  have hu₁ : (u.1 : ℝ) = Int.fract xy.1 * B.a + Int.fract xy.2 * B.b := by
    have h₁ := congrArg Prod.fst hxy
    change xy.1 * (B.a : ℝ) + xy.2 * (B.b : ℝ) = (x.1 : ℝ) at h₁
    simp only [u, Prod.fst_sub, rgTorusPeriodVectorRaw, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.fract]
    rw [← h₁]
    ring
  have hu₂ : (u.2 : ℝ) = Int.fract xy.1 * B.c + Int.fract xy.2 * B.d := by
    have h₂ := congrArg Prod.snd hxy
    change xy.1 * (B.c : ℝ) + xy.2 * (B.d : ℝ) = (x.2 : ℝ) at h₂
    simp only [u, Prod.snd_sub, rgTorusPeriodVectorRaw, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.fract]
    rw [← h₂]
    ring
  have hcoord (a b : ℤ)
      (ha : |(a : ℝ)| ≤ F.shapeConstant * N) (hb : |(b : ℝ)| ≤ F.shapeConstant * N) :
      |Int.fract xy.1 * a + Int.fract xy.2 * b| ≤ 2 * F.shapeConstant * N := by
    have hfract (t : ℝ) (i : ℤ) : |Int.fract t * i| ≤ |(i : ℝ)| := by
      rw [abs_mul, abs_of_nonneg (Int.fract_nonneg t)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one t).le
    calc
      _ ≤ |Int.fract xy.1 * a| + |Int.fract xy.2 * b| := abs_add_le _ _
      _ ≤ _ := by linarith [hfract xy.1 a, hfract xy.2 b]
  apply le_trans ((hqu ▸ finiteVolumeJetDistance_le_lift
    (torusFirstStepModePeriodLattice T) (torusFirstStepModeCoordinates u)))
  change ‖rgIntegerDisplacement (torusFirstStepModeCoordinates u)‖ ≤ _
  rw [rgIntegerDisplacement, Prod.norm_def]
  simp only [torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    Int.cast_neg, Real.norm_eq_abs, abs_neg, hu₁, hu₂]
  exact max_le (hcoord B.a B.b (hentry _ (ha.trans hfrob)) (hentry _ (hb.trans hfrob)))
    (hcoord B.c B.d (hentry _ (hc.trans hfrob)) (hentry _ (hd.trans hfrob)))

/-- The physical all-output weight is bounded by one common exponential
of the square root of the torus scale. No cardinality of the output
coordinate set occurs in the bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVOutputDiameterWeight_le_scale
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {O : Type*} (x : O → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (U : Finset O) {cD : ℝ} (hcD : 0 ≤ cD) :
    Real.exp (cD * Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T) x U)) ≤
      Real.exp ((cD * Real.sqrt (2 * F.shapeConstant)) * Real.sqrt (T.scale : ℝ)) := by
  rw [mul_assoc, ← Real.sqrt_mul (by positivity [F.shapeConstant_pos])]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hcD
  unfold lastModeOutputDiameter
  have hR : 0 ≤ 2 * F.shapeConstant * (T.scale : ℝ) := by positivity [F.shapeConstant_pos]
  rw [← Real.coe_toNNReal _ hR, NNReal.coe_le_coe]
  exact Finset.sup_le fun ij _ => Real.toNNReal_mono (hmsosSampledUVModeDistance_le_scale F hT _)

/-- Reserve half the input decay for the common output diameter weight.
A size tail first uses the square-root bound on the scale. A collision
tail already has that rate. This transfers either absolute tail to the
regular spatial norm with constants independent of torus and twist
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVTail_diameterWeighted_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {O : Type*} (x : O → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (outputs : Finset (Finset O)) (mass : Finset O → ℝ≥0∞) (sizeTail : Bool)
    {cD c : ℝ} (hcD : 0 ≤ cD) (hc : 0 ≤ c)
    (hreserve : cD * Real.sqrt (2 * F.shapeConstant) ≤ c / 2) (B : ℝ≥0∞)
    (hmass : ∑ U ∈ outputs, mass U ≤
      ENNReal.ofReal (Real.exp (-c * (if sizeTail then (T.scale : ℝ) else Real.sqrt (T.scale : ℝ)))) * B) :
    (∑ U ∈ outputs, ENNReal.ofReal
      (Real.exp (cD * Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T) x U))) * mass U) ≤
      ENNReal.ofReal (Real.exp (-(c / 2) * Real.sqrt (T.scale : ℝ))) * B := by
  let r := Real.sqrt (T.scale : ℝ)
  let d := cD * Real.sqrt (2 * F.shapeConstant)
  have hN : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hr : r ≤ (T.scale : ℝ) := (Real.sqrt_le_sqrt (by nlinarith : (T.scale : ℝ) ≤
    (T.scale : ℝ) ^ 2)).trans_eq (Real.sqrt_sq (zero_le_one.trans hN))
  have hrate : Real.exp (d * r) * Real.exp (-c * (if sizeTail then (T.scale : ℝ) else r)) ≤
      Real.exp (-(c / 2) * r) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ : d * r ≤ (c / 2) * r := mul_le_mul_of_nonneg_right hreserve (Real.sqrt_nonneg _)
    have h₂ : -c * (if sizeTail then (T.scale : ℝ) else r) ≤ -c * r := by
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc)
      split <;> first | exact hr | exact le_rfl
    linarith
  calc
    _ ≤ ∑ U ∈ outputs, ENNReal.ofReal (Real.exp (d * r)) * mass U :=
      Finset.sum_le_sum fun U _ => mul_le_mul' (ENNReal.ofReal_le_ofReal
        (hmsosSampledUVOutputDiameterWeight_le_scale F hT x U hcD)) le_rfl
    _ ≤ ENNReal.ofReal (Real.exp (d * r)) *
        (ENNReal.ofReal (Real.exp (-c * (if sizeTail then (T.scale : ℝ) else r))) * B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul' le_rfl hmass
    _ ≤ _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hrate) le_rfl

end TiltedIsing.Impl.Transfer

end
