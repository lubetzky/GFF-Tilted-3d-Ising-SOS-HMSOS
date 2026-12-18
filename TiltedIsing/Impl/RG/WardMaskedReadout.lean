-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardUVStemMeasuredIdentity
public import TiltedIsing.Impl.Reference.RecursiveShellReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

private theorem integrateMarks_mixedLog_eq_of_receivingMask
    (c L : ℝ) (j : ℕ) (cov : Fin (irDim c L) → ℂ)
    (hcov : ∀ i ∉ lowShellModes c L j, cov i = 0)
    (V x y z x' y' z' : Alg (irDim c L)) :
    let Q := nativeReceivingLowModeProjection c L j
    Q x = Q x' → Q y = Q y' → Q z = Q z' →
    Q (packet7C3IntegrateMarks cov V (x,y,z)).mixedLog =
      Q (packet7C3IntegrateMarks cov V (x',y',z')).mixedLog := by
  intro Q hx hy hz
  have hSub (Z : Alg (irDim c L)) : Q (substitute Z) = substitute (Q Z) := by
    simpa only [Q, nativeReceivingLowModeProjection_eq, Function.comp_def] using
      (torus_substitute_of_mode (fun i => if i ∈ lowShellModes c L j then 1 else 0) Z)
  have hWick {A B : Alg (irDim c L)} (h : Q A = Q B) :
      Q (partialWick cov A) = Q (partialWick cov B) := by
    have hRestrict (X : Alg (irDim c L)) :
        Q (partialWick cov (Q X)) = Q (partialWick cov X) :=
      partialWick_lowModeProjection c L j cov hcov X
    exact (hRestrict A).symm.trans ((congrArg (fun X => Q (partialWick cov X)) h).trans
      (hRestrict B))
  let W := expTrunc (substitute V)
  have hLeft : Q (partialWick cov (W * substitute x)) =
      Q (partialWick cov (W * substitute x')) := by
    apply hWick
    rw [map_mul, map_mul, hSub, hSub, hx]
  have hRight : Q (partialWick cov (W * substitute y)) =
      Q (partialWick cov (W * substitute y')) := by
    apply hWick
    rw [map_mul, map_mul, hSub, hSub, hy]
  have hMixed : Q (partialWick cov (W * (substitute z + substitute x * substitute y))) =
      Q (partialWick cov (W * (substitute z' + substitute x' * substitute y'))) := by
    apply hWick
    simp only [map_mul, map_add, hSub, hx, hy, hz]
  simp only [packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog, map_sub, map_mul]
  rw [hLeft, hRight, hMixed]

private theorem retainedCovariance_zero_off_receivingMask
    (D : AdaptedInfraredCutoffData) (L : ℝ) (j : ℕ)
    (i : Fin (irDim (packet7InitialRadius D) L))
    (hi : i ∉ lowShellModes (packet7InitialRadius D) L j) :
    packet7C3RetainedCovariance D L j i = 0 := by
  let c := packet7InitialRadius D
  let p := adaptedMode L ((irEquiv c L).symm i).1.val
  have hc : 0 < c := packet7Radius_pos D
  have hp : c / (2 : ℝ)^j < planeNorm p := by
    simpa [lowShellModes, c, p] using hi
  have hq : 2 ≤ 2 * ((2 : ℝ)^j * planeNorm p) / c := by
    rw [le_div_iff₀ hc]
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^j)).mp hp
    nlinarith
  let P := packet7C3Parameters D
  let k := (irEquiv c L).symm i
  change (L : ℂ)^2 * (P.chi.toFun (2 * ((2 : ℝ)^j * planeNorm p) / c) : ℂ) /
    P.dispersion k.2 (P.modeMomentum L k.1.val) = 0
  rw [P.chi.eq_zero _ hq]
  simp

/-- Both signed readouts admit masked representatives of the three
incoming words, including arbitrary position words. Projecting the
shell output preserves the scalar and allows a further receiving mask. -/
theorem read_eq_of_receivingMask (D : AdaptedInfraredCutoffData) (g L : ℝ) (b : Bool) (j : ℕ)
    (x y z x' y' z' : Field D L) :
    let Q := nativeReceivingLowModeProjection (packet7InitialRadius D) L j
    Q x = Q x' → Q y = Q y' → Q z = Q z' →
      Q (read D g L b j x y z) = Q (read D g L b j x' y' z') := by
  intro Q hx hy hz
  let c := packet7InitialRadius D
  cases b
  · let P := packet7C3Parameters D
    let r := nativeStepRatio D (g : ℂ) j
    let V := packet7C3Ordinary D g j L
    let S := rescaleEven (m := irDim c L) (1+r)⁻¹
    have hS (X : Field D L) : Q (S X) = S (Q X) := by
      simpa only [Q, S, nativeReceivingLowModeProjection_eq] using
        (torus_rescale (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0)
          (1+r)⁻¹ X)
    change Q (packet7C3IntegrateMarks (P.shellCovariance c L j r)
      (gmt20NativeShellInput P c L r V) (S x,S y,S z)).mixedLog =
      Q (packet7C3IntegrateMarks (P.shellCovariance c L j r)
      (gmt20NativeShellInput P c L r V) (S x',S y',S z')).mixedLog
    have hLift (X Y : Field D L) (h : Q X = Q Y) : Q (S X) = Q (S Y) :=
      (hS X).trans ((congrArg S h).trans (hS Y).symm)
    exact integrateMarks_mixedLog_eq_of_receivingMask c L j (P.shellCovariance c L j r)
      (P.shellCovariance_eq_zero_off_lowShellModes c (packet7Radius_pos D) L j r)
      (gmt20NativeShellInput P c L r V) (S x) (S y) (S z) (S x') (S y') (S z')
      (hLift x x' hx) (hLift y y' hy) (hLift z z' hz)
  · exact integrateMarks_mixedLog_eq_of_receivingMask c L j _
      (retainedCovariance_zero_off_receivingMask D L j) _ _ _ _ _ _ _ hx hy hz

/-- The outgoing projection applies directly to the update computed
from any representatives of the three incoming masked words. -/
theorem advance_eq_of_receivingMask (D : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ)
    (x y z x' y' z' : Field D L) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    Q x = Q x' → Q y = Q y' → Q z = Q z' →
      scalarPart (read D g L false j x y z) = scalarPart (read D g L false j x' y' z') ∧
      Q' (advance D g L j x y z) = Q' (advance D g L j x' y' z') := by
  intro c Q Q' hx hy hz
  have h := read_eq_of_receivingMask D g L false j x y z x' y' z' hx hy hz
  have hScalar (Z : Field D L) : scalarPart (Q Z) = scalarPart Z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (m := irDim c L)
        (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) Z)
  have hsc : scalarPart (read D g L false j x y z) =
      scalarPart (read D g L false j x' y' z') := by
    exact (hScalar _).symm.trans ((congrArg scalarPart h).trans (hScalar _))
  refine ⟨hsc, ?_⟩
  have hQ' (X : Field D L) : Q' (Q X) = Q' X :=
    nativeReceivingLowModeProjection_succ_apply c L (packet7Radius_pos D) j X
  have hm : Q' (read D g L false j x y z) = Q' (read D g L false j x' y' z') :=
    (hQ' _).symm.trans ((congrArg Q' h).trans (hQ' _))
  simp only [advance, map_sub, hm, hsc]

end TiltedIsing.Impl.RG.Weak51.WardMerger
