-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionConnectedContactSeries
public import TiltedIsing.Impl.Reference.PositionUndividedKinetic
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import Mathlib.Tactic

/-! # Signed quadratic Wick contacts before and after field division -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The torus quadratic contact is linear in the signed row measure. -/
theorem nativePositionQuadraticContactAmplitudeT_smul
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 dirs)
    (T R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R)
    (raw : Fin f → Bool × Bool) (ζ : ℂ) (z : ℝ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)) :
    nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR) raw ζ (z • μ)
      (.inl (β, slope)) =
    (z : ℂ) * nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR) raw ζ μ
      (.inl (β, slope)) := by
  classical
  by_cases hf : f = 2
  · subst f
    have hmap : (nativePositionTrimGeometryT T R hR).quadraticReanchor (z • μ) =
        z • (nativePositionTrimGeometryT T R hR).quadraticReanchor μ := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact referenceUV_wrappedCoefficientReanchor_smul T (.inl 0) (z : ℂ) μ
    have hcontact :
        nativePositionQuadraticContact (nativePositionTrimGeometryT T R hR) (z • μ) =
        z * nativePositionQuadraticContact (nativePositionTrimGeometryT T R hR) μ := by
      simp [nativePositionQuadraticContact, hmap, smul_apply, smul_eq_mul]
    have hslope (axis : Fin 2) :
        nativePositionQuadraticSlopeContact (nativePositionTrimGeometryT T R hR) (z • μ) axis =
        z * nativePositionQuadraticSlopeContact (nativePositionTrimGeometryT T R hR) μ axis := by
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

/-- For a genuinely contracted subset, the shell's quadratic contact is the
undivided quadratic contact multiplied by the log-order weight and the
inverse outgoing divisor. -/
theorem nativePositionConnectedQuadraticContact_eq_undivided
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (K : {K : NativePositionRetainedSubset (fun l => labels.degree _ (p l))
        (fun l => labels.colors _ (p l)) // 0 < K.pairs}) :
    ∀ (β : Fin 2 → Bool × Bool) (slope : Option (Fin 2 × Fin 2)),
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let dirs := fun l => labels.directions _ (p l)
    let e := nativePositionRetainedSubsetSlotsEquiv (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l))
    nativePositionConnectedContactRowT (m := 0) labels D g j L (.inl (β, slope)) U p K =
      (nativeDivisor D g (j+1))⁻¹ * (((r+1 : ℕ) : ℂ)⁻¹ *
        nativePositionContactAmplitude (m := 0) (K.val.trim dirs (by decide))
          (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))) K.val.colors 1
          (nativePositionUndividedTupleRow labels D g j L U p (e.symm K.val))
          (.inl (β, slope))) := by
  intro β slope T R dirs e
  let row := nativePositionUndividedTupleRow labels D g j L U p (e.symm K.val)
  let w : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
  have hScale (l : Fin (r+1)) : nativePositionTupleSector 0 l = 0 := by
    cases l using Fin.cases <;> rfl
  have hRow : K.val.coefficient (nativePositionShellGeometryT D g j L) 0 dirs
      nativePositionTupleSource (fun l => U _ (p l))
      (fun l => if nativePositionTupleSector 0 l = 0 then 1 else (nativeDivisor D g j)⁻¹) w =
        w • row := by
    simp only [hScale, ite_true]
    rw [NativePositionRetainedSubset.coefficient_eq_smul_unit]
    simp only [one_pow, Finset.prod_const_one, mul_one]
    have hKeep : nativePositionTupleSource (m := 0) (r := r) = Fin.elim0 :=
      funext fun x => x.elim0
    simp only [hKeep]
    congr 1
  simp only [nativePositionConnectedContactRowT, ite_true]
  change nativePositionContactAmplitude (m := 0) (K.val.trim dirs (by decide)) _
    K.val.colors _ (K.val.coefficient _ _ _ _ _ _ w) _ = _
  rw [hRow]
  let tr := K.val.trim dirs (nativePositionSourceDegree_le 0)
  let geom := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
  let lab : NativePositionLocalLabel 0 := .inl (β, slope)
  have hDiv := nativePositionContactAmplitude_eq_rescale (m := 0)
    tr geom K.val.colors (nativeDivisor D g (j+1)) (w • row) lab
  change nativePositionContactAmplitude (m := 0) tr geom K.val.colors
    (nativeDivisor D g (j+1)) (w • row) lab =
      (nativeDivisor D g (j+1))⁻¹ *
        (w * nativePositionContactAmplitude (m := 0) tr geom K.val.colors 1 row lab)
  have hDegree : nativePositionLocalWordLabels.degree 0 lab = 2 := rfl
  rw [hDiv, hDegree, show (2 : ℕ) / 2 = 1 by decide, pow_one]
  let v : ℝ := ((r+1 : ℕ) : ℝ)⁻¹
  have hv : w = (v : ℂ) := by simp [w, v]
  have hSmul : w • row = v • row := by
    rw [hv]
    exact (RCLike.real_smul_eq_coe_smul (K := ℂ) v row).symm
  rw [hSmul, hv]
  exact congrArg ((nativeDivisor D g (j+1))⁻¹ * ·)
    (nativePositionQuadraticContactAmplitudeT_smul tr T R _ K.val.colors 1 v row β slope)

end TiltedIsing.Impl.Reference.Packet7R1
