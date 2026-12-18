-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightFourierCoordinates
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
public import TiltedIsing.Impl.Height.HeightSpectralHomogeneous
import Mathlib.Tactic

/-!
# Native momentum versus height momentum

The height dispersion of a selected native chart is the native dispersion `A` preceded by the
reflection `packet8ModeMomentum` (`Packet8NativeTrajectoryAt.heightDispersion`). We record that
its complex form `L(p) = (A_D p)_0 + i (A_D p)_1` is the native linear dispersion
`L_+(k) = ∇D(p⁺)·k` of the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.7.2 [`sec:height-covariance`] at the native momentum `k = (p_0, -p_1)`,
so that the Ward multiplier `conj L_+/L_+` of the native chart is `conj L/L` in height momentum.
-/

@[expose] public section

open TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG

noncomputable section

/-- The height dispersion of a native chart: the expression of the 
`Packet8NativeTrajectoryAt.heightDispersion` with `T.native.A` replaced by `N.A`. -/
noncomputable def packet8HeightDispersionOfChart (N : AdaptedInfraredCutoffData) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let coordinates :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)
  packet8ModeMomentum.toLinearEquiv.trans
    (coordinates.trans (N.A.toLinearEquiv.trans coordinates.symm))

theorem packet8ModeMomentum_coord (p : HeightTestPlane) :
    packet8ModeMomentum p 0 = p 0 ∧ packet8ModeMomentum p 1 = -p 1 := by
  obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective p
  have coords (w : ℂ) :
      (Complex.orthonormalBasisOneI.repr w 0, Complex.orthonormalBasisOneI.repr w 1) =
        (w.re, w.im) :=
    congrArg (fun a : Fin 2 → ℝ => (a 0, a 1)) (Complex.orthonormalBasisOneI_repr_apply w)
  rw [packet8ModeMomentum, referenceSamplingFlavorReflection, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hre (w : ℂ) : Complex.orthonormalBasisOneI.repr w 0 = w.re := congrArg Prod.fst (coords w)
  have him (w : ℂ) : Complex.orthonormalBasisOneI.repr w 1 = w.im := congrArg Prod.snd (coords w)
  rw [hre, hre, him, him]
  exact ⟨rfl, rfl⟩

/-- The complex form of the height dispersion of a native chart is the native linear dispersion
`L_+` at the reflected momentum `k = (p_0, -p_1) = packet8ModeMomentum p`. -/
theorem heightComplexForm_dispersionOfChart (N : AdaptedInfraredCutoffData)
    (p : HeightTestPlane) :
    heightComplexForm (packet8HeightDispersionOfChart N) p =
      linearDispersion N.shell 0 (p 0, -p 1) := by
  rw [N.linear_plus_coordinates]
  obtain ⟨h0, h1⟩ := packet8ModeMomentum_coord p
  apply Complex.ext
  · simp [heightComplexForm, packet8HeightDispersionOfChart, h0, h1]
  · simp [heightComplexForm, packet8HeightDispersionOfChart, h0, h1]

/-- Height momentum `p` pairs with a height displacement `Tx` as the native momentum `Mp` pairs
with the native displacement `x`; together with `heightComplexForm_dispersionOfChart` this is the
momentum convention of the native-to-height conversion. -/
theorem packet8_phase_convention (p : HeightTestPlane) (x : TiltedIsing.Impl.Lozenge.HexCoord) :
    heightTestPhase p (torusFirstStepModeCoordinates x) =
      heightTestPhase (packet8ModeMomentum p) x :=
  packet8ModeMomentum_phase p x

end

end TiltedIsing.Impl.RG

