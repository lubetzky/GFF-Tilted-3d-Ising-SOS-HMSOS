-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuarticSeries
public import TiltedIsing.Impl.Reference.PositionConnectedContactSeries
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import Mathlib.Tactic

/-! # Normalization of the untrimmed quartic Wick contacts -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The signed quartic contact is complex-linear in the row measure. -/
theorem nativePositionQuarticContactT_smul
    {f : ℕ} {ds : Fin f → List (Fin 2)} (tr : NativePositionTrim f 0 ds)
    (T R : ℝ) (hR : 0 < R) [Fact (0 < T)] [Fact (0 < R*T)]
    (colors : Fin f → Bool × Bool) (ζ z : ℂ)
    (μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR)
      colors ζ (z • μ) (.inr nativePositionLocalQuarticColors) =
    z * nativePositionContactAmplitude (m := 0) tr (nativePositionTrimGeometryT T R hR)
      colors ζ μ (.inr nativePositionLocalQuarticColors) := by
  classical
  by_cases hf : f = 4
  · subst f
    simp only [nativePositionContactAmplitude_canonical_quartic]
    by_cases hd : ordinaryJetOrder ds = 0
    · simp only [hd, ite_true]
      have hContact : nativePositionTrimFirstContact (nativePositionTrimGeometryT T R hR)
          (.inl (0 : Fin 4)) (m := 0) (z • μ) =
          z * nativePositionTrimFirstContact (nativePositionTrimGeometryT T R hR)
            (.inl (0 : Fin 4)) (m := 0) μ := by
        simp only [nativePositionTrimFirstContact, nativePositionTrimGeometryT,
          nativePositionFirstSigned, AddMonoidHom.sub_apply, _root_.sub_apply,
          VectorMeasure.restrictGm_apply, VectorMeasure.restrict_smul,
          _root_.smul_apply, smul_eq_mul, mul_sub]
      rw [hContact]
      ring
    · simp [hd]
  · have hf' : f ≠ nativePositionLocalWordLabels.degree 0
        (.inr nativePositionLocalQuarticColors) := hf
    simp [nativePositionContactAmplitude, hf']

/-- For a genuinely contracted subset, the shell's quartic contact is the
undivided quartic contact multiplied by the log-order weight and the
square of the inverse outgoing divisor. -/
theorem nativePositionConnectedQuarticContact_eq_undivided
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : NativePositionWords labels) {r : ℕ} (p : NativePositionShellTuple I 0 r)
    (K : {K : NativePositionRetainedSubset (fun l => labels.degree _ (p l))
        (fun l => labels.colors _ (p l)) // 0 < K.pairs}) :
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let dirs := fun l => labels.directions _ (p l)
    let e := nativePositionRetainedSubsetSlotsEquiv (fun l => labels.even _ (p l))
      (fun l => labels.colors _ (p l))
    nativePositionConnectedContactRowT (m := 0) labels D g j L (.inr nativePositionLocalQuarticColors) U p K =
      (nativeDivisor D g (j+1))⁻¹ ^ 2 * (((r+1 : ℕ) : ℂ)⁻¹ *
        nativePositionContactAmplitude (m := 0) (K.val.trim dirs (by decide))
          (nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))) K.val.colors 1
          (nativePositionUndividedTupleRow labels D g j L U p (e.symm K.val))
          (.inr nativePositionLocalQuarticColors)) := by
  intro T R dirs e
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
  let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
  have hDiv := nativePositionContactAmplitude_eq_rescale (m := 0)
    tr geom K.val.colors (nativeDivisor D g (j+1)) (w • row) lab
  change nativePositionContactAmplitude (m := 0) tr geom K.val.colors
    (nativeDivisor D g (j+1)) (w • row) lab =
      (nativeDivisor D g (j+1))⁻¹ ^ 2 *
        (w * nativePositionContactAmplitude (m := 0) tr geom K.val.colors 1 row lab)
  have hDegree : nativePositionLocalWordLabels.degree 0 lab = 4 := rfl
  rw [hDiv, hDegree, show (4 : ℕ) / 2 = 2 by decide]
  exact congrArg (fun z : ℂ => (nativeDivisor D g (j+1))⁻¹ ^ 2 * z)
    (nativePositionQuarticContactT_smul tr T R _ K.val.colors 1 w row)

end TiltedIsing.Impl.Reference.Packet7R1
