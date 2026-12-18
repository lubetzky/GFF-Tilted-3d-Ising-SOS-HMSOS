-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingContractions
public import TiltedIsing.Impl.Reference.RecursiveShellReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.Reference.NativeInitialSymmetry
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The outgoing masked self-contraction and interaction each depend
only on the incoming masked word. This holds on the signed contractions
before any coefficient variation is taken. -/
theorem receivingContractions_eq_of_mask
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (x y : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    Q x = Q y →
      Q' (nativeSelfContraction D g L j x) = Q' (nativeSelfContraction D g L j y) ∧
      Q' (nativeInteractionInsertion D g L j x) = Q' (nativeInteractionInsertion D g L j y) := by
  intro c Q Q' hxy
  let S := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
  let C := nativeReceivingCovariance D g L j
  let W := nativeReceivingWeight D g L j
  let J (z : Alg (irDim c L)) := substitute (S z)
  have hScalar (z : Alg (irDim c L)) : scalarPart (Q z) = scalarPart z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (m := irDim c L)
        (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) z)
  have hScale (z : Alg (irDim c L)) : Q (S z) = S (Q z) := by
    simpa only [Q, S, nativeReceivingLowModeProjection_eq] using
      (torus_rescale (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0)
        (nativeDivisor D g j)⁻¹ z)
  have hSub (z : Alg (irDim c L)) : Q (substitute z) = substitute (Q z) := by
    simpa only [Q, nativeReceivingLowModeProjection_eq, Function.comp_def] using
      (torus_substitute_of_mode (fun i => if i ∈ lowShellModes c L j then 1 else 0) z)
  have hRestrict (z : Alg (irDim c L)) : Q (partialWick C (Q z)) = Q (partialWick C z) := by
    apply partialWick_lowModeProjection
    exact (packet7C3Parameters D).shellCovariance_eq_zero_off_lowShellModes c
      (packet7Radius_pos D) L j (nativeStepRatio D g j)
  have hWick {u v : Alg (irDim c L)} (h : Q u = Q v) :
      Q (partialWick C u) = Q (partialWick C v) :=
    (hRestrict u).symm.trans ((congrArg (Q ∘ partialWick C) h).trans (hRestrict v))
  have hSxy : Q (S x) = Q (S y) := by rw [hScale, hScale, hxy]
  have hJ : Q (J x) = Q (J y) := by
    simp only [J, hSub, hSxy]
  have hSucc (z : Alg (irDim c L)) : Q' (Q z) = Q' z :=
    nativeReceivingLowModeProjection_succ_apply c L (packet7Radius_pos D) j z
  have hLift {u v : Alg (irDim c L)} (h : Q u = Q v) : Q' u = Q' v :=
    (hSucc u).symm.trans ((congrArg Q' h).trans (hSucc v))
  constructor
  · apply hLift
    change Q (gmt20NativeLogInsertion 1 (partialWick C (J x)) - S x) =
      Q (gmt20NativeLogInsertion 1 (partialWick C (J y)) - S y)
    simp only [map_sub, algHom_logInsertion Q hScalar, hWick hJ, hSxy]
  · apply hLift
    have hMix : Q (partialWick C ((W - 1) * J x)) = Q (partialWick C ((W - 1) * J y)) := by
      apply hWick
      simp only [map_mul, hJ]
    change Q (gmt20NativeLogInsertion (partialWick C W)
      (partialWick C ((W - 1) * J x) - partialWick C (W - 1) * partialWick C (J x))) =
      Q (gmt20NativeLogInsertion (partialWick C W)
      (partialWick C ((W - 1) * J y) - partialWick C (W - 1) * partialWick C (J y)))
    simp only [algHom_logInsertion Q hScalar, map_sub, map_mul, hMix, hWick hJ]

end TiltedIsing.Impl.RG.Weak51.WardMerger
