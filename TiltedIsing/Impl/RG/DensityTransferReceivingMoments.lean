-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeTwoSource
public import TiltedIsing.Impl.Reference.Geometric
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.RG.O4ReferenceSourceCharge

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped Topology

/-- The finite receiving moment of a prepared insertion in the same
ordinary background and vacuum as the mixed readout. -/
@[expose] noncomputable def nativeReceivingMoment (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (X : Alg (irDim (packet7InitialRadius D) L)) : ℂ :=
  scalarPart (partialWick (nativeReceivingCovariance D g L j)
    (nativeReceivingWeight D g L j * X)) / nativeReceivingVacuum D g L j

/-- The outgoing mixed scalar is the normalized joint moment less the
product of the two normalized linear moments. -/
theorem scalarPart_nativeReceivingMixed_eq_moments
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y H : Alg (irDim (packet7InitialRadius D) L))
    (hV : nativeReceivingVacuum D g L j ≠ 0) :
    let prep (Z : Alg (irDim (packet7InitialRadius D) L)) :=
      substitute (rescaleEven (nativeDivisor D g j)⁻¹ Z)
    let μ := nativeReceivingMoment D g L j
    scalarPart (nativeReceivingMixed D g L j Y (X, H)) =
      μ (prep X * prep Y + prep H) - μ (prep X) * μ (prep Y) := by
  intro prep μ
  exact scalarPart_mixedLogInsertionLinear
    (partialWick (nativeReceivingCovariance D g L j))
    (nativeReceivingWeight D g L j) (prep X) (prep Y) (prep H) hV

/-- A nontrivial translation character kills a linear moment in the
translation-invariant receiving background. -/
theorem nativeReceivingMoment_prepared_eq_zero_of_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (T : ℝ) (z : ℝ × ℝ) (X : Alg (irDim (packet7InitialRadius D) L))
    {q : ℂ} (hq : q ≠ 1) :
    let trans := nativeOrdinaryTranslate (packet7InitialRadius D) L T z
    trans (nativeReceivingWeight D g L j) = nativeReceivingWeight D g L j →
    trans X = q • X →
    nativeReceivingMoment D g L j (substitute (rescaleEven (nativeDivisor D g j)⁻¹ X)) = 0 := by
  intro trans hW hX
  let c := packet7InitialRadius D
  let cov := nativeReceivingCovariance D g L j
  let W := nativeReceivingWeight D g L j
  let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ X)
  have hJ : trans J = q • J := by
    change nativeOrdinaryTranslate c L T z (substitute (rescaleEven _ X)) = _
    rw [translate_substitute, translate_rescale]
    change substitute (rescaleEven _ (trans X)) = _
    rw [hX, map_smul, map_smul]
  have hCov : trans (partialWick cov (W * J)) = q • partialWick cov (W * J) := by
    change nativeOrdinaryTranslate c L T z (partialWick cov (W * J)) = _
    rw [translate_partialWick, map_mul]
    change partialWick cov (trans W * trans J) = _
    rw [hW, hJ, mul_smul_comm, map_smul]
  have hScalar (Z : Alg (irDim c L)) : scalarPart (trans Z) = scalarPart Z :=
    charge_scalar _ Z
  have eq := congrArg scalarPart hCov
  rw [hScalar, map_smul, smul_eq_mul] at eq
  have hzero : scalarPart (partialWick cov (W * J)) = 0 := by
    apply (mul_eq_zero.mp (show (1 - q) * scalarPart (partialWick cov (W * J)) = 0 by
      rw [sub_mul, one_mul, ← eq, sub_self])).resolve_left
    exact sub_ne_zero.mpr hq.symm
  change scalarPart (partialWick cov (W * J)) / _ = 0
  rw [hzero, zero_div]

/-- Volume convergence of the normalized moments gives convergence of
the connected mixed readout on the same moving transfer. The incoming
joint endpoint appears inside the two-label moment. -/
theorem tendsto_nativeReceivingMixed_scalar_of_moments
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (X Y H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (hV : ∀ᶠ L in atTop, nativeReceivingVacuum D g L j ≠ 0)
    {u x y : ℂ} :
    let prep (L : ℝ) (Z : Alg (irDim (packet7InitialRadius D) L)) :=
      substitute (rescaleEven (nativeDivisor D g j)⁻¹ Z)
    let μ L := nativeReceivingMoment D g L j
    Tendsto (fun L => μ L (prep L (X L) * prep L (Y L) + prep L (H L))) atTop (𝓝 u) →
    Tendsto (fun L => μ L (prep L (X L))) atTop (𝓝 x) →
    Tendsto (fun L => μ L (prep L (Y L))) atTop (𝓝 y) →
    Tendsto (fun L => scalarPart (nativeReceivingMixed D g L j (Y L) (X L, H L)))
      atTop (𝓝 (u - x * y)) := by
  intro prep μ hJoint hX hY
  refine (hJoint.sub (hX.mul hY)).congr' ?_
  exact hV.mono fun L hL =>
    (scalarPart_nativeReceivingMixed_eq_moments D g L j (X L) (Y L) (H L) hL).symm

/-- A quarter-rate bound for the joint moment and the first linear
moment gives the same rate for the connected readout when the second
linear moment is bounded uniformly. -/
theorem nativeReceivingMixed_scalar_eventually_le_of_moment_bounds
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j b : ℕ)
    (X Y H : (L : ℝ) → Alg (irDim (packet7InitialRadius D) L))
    (hV : ∀ᶠ L in atTop, nativeReceivingVacuum D g L j ≠ 0)
    {A B C : ℝ} (hC : 0 ≤ C) :
    let prep (L : ℝ) (Z : Alg (irDim (packet7InitialRadius D) L)) :=
      substitute (rescaleEven (nativeDivisor D g j)⁻¹ Z)
    let μ L := nativeReceivingMoment D g L j
    let q := decay (1 / 4)^(j-b)
    (∀ᶠ L in atTop, ‖μ L (prep L (X L) * prep L (Y L) + prep L (H L))‖ ≤ A * q) →
    (∀ᶠ L in atTop, ‖μ L (prep L (X L))‖ ≤ B * q) →
    (∀ᶠ L in atTop, ‖μ L (prep L (Y L))‖ ≤ C) →
    ∀ᶠ L in atTop, ‖scalarPart (nativeReceivingMixed D g L j (Y L) (X L, H L))‖ ≤
      (A + B * C) * q := by
  intro prep μ q hJoint hX hY
  filter_upwards [hV, hJoint, hX, hY] with L hV hJoint hX hY
  rw [scalarPart_nativeReceivingMixed_eq_moments D g L j (X L) (Y L) (H L) hV]
  change ‖μ L (prep L (X L) * prep L (Y L) + prep L (H L)) -
    μ L (prep L (X L)) * μ L (prep L (Y L))‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  calc
    _ ≤ A * q + (B * q) * C :=
      add_le_add hJoint ((mul_le_mul_of_nonneg_left hY (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hX hC))
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
