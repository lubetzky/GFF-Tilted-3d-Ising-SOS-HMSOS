-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionKineticTestLimit
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import Mathlib.Tactic

/-! # Signed splitting of the undivided plane kinetic rows -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The plane quadratic contact is linear in the signed row measure. -/
theorem nativePositionQuadraticContactAmplitudeP_smul
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (raw : Fin f → Bool × Bool) (ζ : ℂ) (z : ℝ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)) :
    nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP raw ζ (z • μ)
      (.inl (β, slope)) =
    (z : ℂ) * nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP raw ζ μ
      (.inl (β, slope)) := by
  classical
  by_cases hf : f = 2
  · subst f
    have hmap : (nativePositionTrimGeometryP.quadraticReanchor (z • μ)) =
        z • nativePositionTrimGeometryP.quadraticReanchor μ := by
      change VectorMeasure.mapGm _ (z • μ) = z • VectorMeasure.mapGm _ μ
      simp
    have hcontact :
        nativePositionQuadraticContact nativePositionTrimGeometryP (z • μ) =
        z * nativePositionQuadraticContact nativePositionTrimGeometryP μ := by
      simp [nativePositionQuadraticContact, hmap, smul_apply, smul_eq_mul]
    have hslope (axis : Fin 2) :
        nativePositionQuadraticSlopeContact nativePositionTrimGeometryP (z • μ) axis =
        z * nativePositionQuadraticSlopeContact nativePositionTrimGeometryP μ axis := by
      rw [nativePositionQuadraticSlopeContact, hmap, VectorMeasure.integral_smul_vectorMeasure,
        Complex.real_smul]
      rfl
    unfold nativePositionContactAmplitude
    simp only [show nativePositionLocalWordLabels.degree 0 (.inl (β, slope)) = 2 from rfl,
      dite_true]
    cases tr with
    | keep => simp [NativePositionTrim.contactAmplitudes]
    | quadratic hf hm hd => simp [NativePositionTrim.contactAmplitudes, hcontact, hslope] <;> ring
    | slope hf hm hd => simp [NativePositionTrim.contactAmplitudes, hcontact] <;> ring
    | quartic hf => omega
    | marked hf hm => omega
  · have hn : f ≠ nativePositionLocalWordLabels.degree 0 (.inl (β, slope)) := hf
    simp [nativePositionContactAmplitude, hn]

/-- The undivided kinetic tuple sum consists of the signed shell's contracted
rows and the rows with no pair. At positive logarithm order the latter vanish. -/
theorem nativePositionPlaneKineticTuple_split
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels)
    {r : ℕ} (p : NativePositionShellTuple I 0 r) :
    let β := fun i => labels.colors _ (p i)
    let dirs := fun i => labels.directions _ (p i)
    let hf := fun i => labels.even _ (p i)
    let S := NativePositionRetainedSubset _ β
    let e := nativePositionRetainedSubsetSlotsEquiv hf β
    let w : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    let lab := nativePositionKineticLabel true 1
    w * (∑ k, nativePositionUndividedRowKineticContactP labels D g j U p k) =
      (∑' K : {K : S // 0 < K.pairs},
        nativePositionContactAmplitude (m := 0)
          (K.val.trim dirs (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.val.colors 1
          (K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
            nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) w) lab) +
      w * (∑ K : {K : S // ¬ 0 < K.pairs},
        nativePositionUndividedRowKineticContactP labels D g j U p (e.symm K.val)) ∧
    (0 < r → (∑ K : {K : S // ¬ 0 < K.pairs},
      nativePositionUndividedRowKineticContactP labels D g j U p (e.symm K.val)) = 0) := by
  classical
  intro β dirs hf S e w lab
  let read (K : S) := nativePositionUndividedRowKineticContactP labels D g j U p (e.symm K)
  have hRow (K : S) : read K =
      nativePositionContactAmplitude (m := 0)
        (K.trim dirs (nativePositionSourceDegree_le 0))
        nativePositionTrimGeometryP K.colors 1
        (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) 1) lab := by
    have hKeep : nativePositionTupleSource (m := 0) (r := r) = Fin.elim0 :=
      funext fun x => x.elim0
    unfold read nativePositionUndividedRowKineticContactP nativePositionUndividedTupleRowP
    change nativePositionContactAmplitude _ _ _ _ _ _ = _
    simp only [hKeep]
    have hK : nativePositionRetainedSubsetOfSlots hf β (e.symm K) = K :=
      e.apply_symm_apply K
    rw [hK]
  constructor
  · rw [show (∑ k, nativePositionUndividedRowKineticContactP labels D g j U p k) =
        ∑ K, read K from by
          simpa only [read, Equiv.symm_apply_apply] using e.sum_comp read,
      ← Fintype.sum_subtype_add_sum_subtype (fun K : S => 0 < K.pairs) read,
      mul_add, Finset.mul_sum, tsum_fintype]
    congr 1
    apply Finset.sum_congr rfl
    intro K _
    let a : ℝ := ((r+1 : ℕ) : ℝ)⁻¹
    have hw : w = (a : ℂ) := by simp [w, a]
    let μ := K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
      nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) 1
    let tr := K.val.trim dirs (nativePositionSourceDegree_le 0)
    have hScaled :
        K.val.coefficient (nativePositionShellGeometryP D g j) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) w = w • μ := by
      simpa only [one_pow, Finset.prod_const_one, mul_one] using
        K.val.coefficient_eq_smul_unit (nativePositionShellGeometryP D g j) 0 dirs
          nativePositionTupleSource (fun i => U _ (p i)) (fun _ => 1) w
    rw [hRow, hScaled]
    change w * nativePositionContactAmplitude (m := 0) tr nativePositionTrimGeometryP
      K.val.colors 1 μ lab = nativePositionContactAmplitude (m := 0) tr
        nativePositionTrimGeometryP K.val.colors 1 (w • μ) lab
    have ha : w • μ = a • μ := by
      rw [hw]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) a μ).symm
    rw [ha, hw]
    exact (nativePositionQuadraticContactAmplitudeP_smul tr K.val.colors 1 a μ
      (nativePositionLocalPairColors true) (some (1, 1))).symm
  · intro hr
    apply Finset.sum_eq_zero
    intro K _
    change read K.val = 0
    rw [hRow, K.val.coefficient_eq_zero_of_pairs_lt
      ((Nat.eq_zero_of_not_pos K.property).trans_lt hr)]
    simpa only [lab, nativePositionKineticLabel, zero_smul, Complex.ofReal_zero, zero_mul] using
      (nativePositionQuadraticContactAmplitudeP_smul
        (K.val.trim dirs (nativePositionSourceDegree_le 0)) K.val.colors 1 0
        (0 : VectorMeasure ((Fin K.val.degree ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (nativePositionLocalPairColors true) (some (1, 1)))

end TiltedIsing.Impl.Reference.Packet7R1
