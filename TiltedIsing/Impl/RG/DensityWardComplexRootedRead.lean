-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexPointShell
public import TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.RG.WardMaskedReadout
import all TiltedIsing.Impl.RG.WardBelowVolume
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.Reference.C3WardDressedStep
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock
open scoped ENNReal

/-- Both signed readouts admit masked representatives of the three
incoming words, including arbitrary position words. Projecting the
shell output preserves the scalar and allows a further receiving mask. -/
theorem complexWardRead_eq_of_receivingMask (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (b : Bool) (j : ℕ)
    (x y z x' y' z' : Field D L) :
    let Q := nativeReceivingLowModeProjection (packet7InitialRadius D) L j
    Q x = Q x' → Q y = Q y' → Q z = Q z' →
      Q (complexWardRead D g L b j x y z) = Q (complexWardRead D g L b j x' y' z') := by
  intro Q hx hy hz
  let c := packet7InitialRadius D
  cases b
  · let P := packet7C3Parameters D
    let r := nativeStepRatio D g j
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L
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
theorem complexWardAdvance_eq_of_receivingMask (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (x y z x' y' z' : Field D L) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let Q' := nativeReceivingLowModeProjection c L (j+1)
    Q x = Q x' → Q y = Q y' → Q z = Q z' →
      scalarPart (complexWardRead D g L false j x y z) = scalarPart (complexWardRead D g L false j x' y' z') ∧
      Q' (complexWardAdvance D g L j x y z) = Q' (complexWardAdvance D g L j x' y' z') := by
  intro c Q Q' hx hy hz
  have h := complexWardRead_eq_of_receivingMask D g L false j x y z x' y' z' hx hy hz
  have hScalar (Z : Field D L) : scalarPart (Q Z) = scalarPart Z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (m := irDim c L)
        (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) Z)
  have hsc : scalarPart (complexWardRead D g L false j x y z) =
      scalarPart (complexWardRead D g L false j x' y' z') := by
    exact (hScalar _).symm.trans ((congrArg scalarPart h).trans (hScalar _))
  refine ⟨hsc, ?_⟩
  have hQ' (X : Field D L) : Q' (Q X) = Q' X :=
    nativeReceivingLowModeProjection_succ_apply c L (packet7Radius_pos D) j X
  have hm : Q' (complexWardRead D g L false j x y z) = Q' (complexWardRead D g L false j x' y' z') :=
    (hQ' _).symm.trans ((congrArg Q' h).trans (hQ' _))
  simp only [complexWardAdvance, map_sub, hm, hsc]

/-- A horizon strictly below the volume scale has no remaining
contribution from insertions with zero constant coefficient. -/
theorem complexWardRead_scalar_eq_zero_of_below_volume
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (j : ℕ)
    (hcut : L / (2 : ℝ)^j ≤ Real.pi / (2 * packet7InitialRadius D))
    (x y z : Field D L) (hx : scalarPart x = 0) (hy : scalarPart y = 0)
    (hz : scalarPart z = 0) :
    scalarPart (complexWardRead D g L true j x y z) = 0 := by
  let c := packet7InitialRadius D
  let Q := nativeReceivingLowModeProjection c L j
  have hmask := receivingModes_empty_below_volume c L (packet7Radius_pos D) hL j hcut
  have hQ (X : Field D L) (hX : scalarPart X = 0) : Q X = Q 0 :=
    receivingProjection_eq_zero_of_empty c L j hmask X hX
  have h := complexWardRead_eq_of_receivingMask D g L true j x y z 0 0 0 (hQ x hx) (hQ y hy) (hQ z hz)
  have hScalar (X : Field D L) : scalarPart (Q X) = scalarPart X := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      scalarPart_torus (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) X
  have hRead : complexWardRead D g L true j 0 0 0 = 0 := by
    simp only [complexWardRead, ite_true, packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog,
      map_zero, mul_zero, add_zero, sub_zero]
  calc
    _ = scalarPart (Q (complexWardRead D g L true j x y z)) := (hScalar _).symm
    _ = scalarPart (Q (complexWardRead D g L true j 0 0 0)) := congrArg scalarPart h
    _ = _ := (hScalar _).trans (by rw [hRead, map_zero])

/-- The dressed split for free choices of the three even incoming marks. -/
theorem complexWardRead_step_of_guards
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (A : Marks G L) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let W := packet7C3WardAbsorbedWeight G g L j A
    let T := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L j) (V j L) A
    let N := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L (j+1))
      (V (j+1) L) W.normalizedMarks
    ‖z‖ < 1 → scalarPart (V j L) = 0 →
    (∀ S : Finset (Fin (4 * irDim c L)), ¬ Even S.card →
      (basis _).repr (V j L - K) S = 0 ∧ (basis _).repr A.1 S = 0 ∧
      (basis _).repr A.2.1 S = 0 ∧ (basis _).repr A.2.2 S = 0) →
    scalarPart W.ordinary ≠ 0 → scalarPart T.ordinary ≠ 0 →
    scalarPart N.ordinary ≠ 0 →
      scalarPart (complexWardRead G g L true j A.1 A.2.1 A.2.2) =
        scalarPart (complexWardRead G g L false j A.1 A.2.1 A.2.2) +
          scalarPart (complexWardRead G g L true (j+1) (nativeReceivingTransfer G g L j A.1)
            (nativeReceivingTransfer G g L j A.2.1) (complexWardAdvance G g L j A.1 A.2.1 A.2.2)) := by
  intro P c V z K W T N hz hV hEven hW hT hT'
  let C := P.shellCovariance c L j z
  let D := packet7C3RetainedCovariance G L (j+1)
  let χ i := (P.irCutoff c j (adaptedMode L ((irEquiv c L).symm i).1.val) : ℂ)
  let δ := ∏ i, (1 + z * χ i)
  have hδ : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => packet7C3_ratioGuard P c j z hz _
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1+z)⁻¹) (n := 2) (by decide)
  let R := torus (fun _ : Fin (4*irDim c L) => a)
  let Y := R (V j L - K)
  let B := (R A.1, R A.2.1, R A.2.2)
  let Q := packet7C3IntegrateMarks (C + D) Y B
  have hRescale (X : Alg (irDim c L))
      (he : ∀ S, ¬ Even S.card → (basis _).repr X S = 0) :
      rescaleEven (1+z)⁻¹ X = R X := by
    rw [← ha]
    exact packet7C3Ward_rescaleEven_eq_substitution a X he
  have hW' : W = packet7C3IntegrateMarks C Y B := by
    change packet7C3IntegrateMarks C (rescaleEven (1+z)⁻¹ (V j L-K))
      (rescaleEven (1+z)⁻¹ A.1, rescaleEven (1+z)⁻¹ A.2.1,
        rescaleEven (1+z)⁻¹ A.2.2) = _
    rw [hRescale _ (fun S h => (hEven S h).1),
      hRescale _ (fun S h => (hEven S h).2.1),
      hRescale _ (fun S h => (hEven S h).2.2.1),
      hRescale _ (fun S h => (hEven S h).2.2.2)]
  have hTNext : N = packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks := by
    change packet7C3IntegrateMarks D (V (j+1) L) W.normalizedMarks =
      packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks
    rw [packet7C3WardAbsorbedWeight_ordinary G g L j A]
  have hMoment (X : Alg (irDim c L)) :
      scalarPart (partialWick (packet7C3RetainedCovariance G L j)
        (expTrunc (substitute (V j L)) * substitute X)) =
        δ * scalarPart (partialWick (C+D) (expTrunc (substitute Y) * substitute (R X))) :=
    packet7C3WardDressedMoment_eq_of_fieldSubstitution G L hL j z a hz ha (V j L) X hV
  have h₀ : scalarPart T.ordinary = δ * scalarPart Q.ordinary := by
    simpa only [T, Q, packet7C3IntegrateMarks, map_one, mul_one] using hMoment 1
  have h₁ : scalarPart T.left = δ * scalarPart Q.left := by
    exact hMoment A.1
  have h₂ : scalarPart T.right = δ * scalarPart Q.right := by
    exact hMoment A.2.1
  have h₁₂ : scalarPart T.mixed = δ * scalarPart Q.mixed := by
    simpa only [T, Q, packet7C3IntegrateMarks, B, map_add, map_mul] using
      hMoment (A.2.2 + A.1 * A.2.1)
  have hQ : scalarPart Q.ordinary ≠ 0 := by
    intro h
    exact hT (h₀.trans (by rw [h, mul_zero]))
  have h₁ := T.scalarPart_mixedLog_eq_of_sharedFactor Q δ hδ hQ h₀ h₁ h₂ h₁₂
  have h₂ := packet7C3WardIntegrateMarks_mixedLog_add_of_guards C D Y B
  have hA : W.normalizedMarks.1 = nativeReceivingTransfer G g L j A.1 ∧
      W.normalizedMarks.2.1 = nativeReceivingTransfer G g L j A.2.1 := by
    constructor <;> simp only [W, packet7C3WardAbsorbedWeight, packet7C3IntegrateMarks,
      Packet7C3MarkedWeight.normalizedMarks, nativeReceivingTransfer, nativeSourceTransfer,
      LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply]
  rw [← hA.1, ← hA.2]
  change scalarPart T.mixedLog = scalarPart W.mixedLog + scalarPart N.mixedLog
  rw [h₁, hTNext, hW'] at ⊢
  rw [hTNext, hW'] at hT'
  rw [hW'] at hW
  exact h₂ hW hT' hQ

/-- The scalar in the signed readout is invariant under a change of
representatives of the three receiving masks. -/
theorem complexWardRead_scalar_eq_of_receivingMask (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (b : Bool) (j : ℕ)
    (x y z x' y' z' : Field D L) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    Q x = Q x' → Q y = Q y' → Q z = Q z' →
    scalarPart (complexWardRead D g L b j x y z) = scalarPart (complexWardRead D g L b j x' y' z') := by
  intro c Q hx hy hz
  have hs (Z : Field D L) : scalarPart (Q Z) = scalarPart Z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      scalarPart_torus (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) Z
  exact (hs _).symm.trans ((congrArg scalarPart
    (complexWardRead_eq_of_receivingMask D g L b j x y z x' y' z' hx hy hz)).trans (hs _))

private theorem complexWard_read_step_of_masked_decomposition
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) (x y z : Field D L) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    (scalarPart (complexWardRead D g L true j (Q x) (Q y) (Q z)) =
      scalarPart (complexWardRead D g L false j (Q x) (Q y) (Q z)) +
      scalarPart (complexWardRead D g L true (j+1) (nativeReceivingTransfer D g L j (Q x))
        (nativeReceivingTransfer D g L j (Q y)) (complexWardAdvance D g L j (Q x) (Q y) (Q z)))) →
    scalarPart (complexWardRead D g L true j x y z) = scalarPart (complexWardRead D g L false j x y z) +
      scalarPart (complexWardRead D g L true (j+1) (nativeReceivingTransfer D g L j x)
        (nativeReceivingTransfer D g L j y) (complexWardAdvance D g L j x y z)) := by
  intro c Q hStep
  let Q' := nativeReceivingLowModeProjection c L (j+1)
  have hQ (w : Field D L) : Q w = Q (Q w) := (receivingMask_idempotent c L j w).symm
  have hPrev (b : Bool) : scalarPart (complexWardRead D g L b j x y z) =
      scalarPart (complexWardRead D g L b j (Q x) (Q y) (Q z)) :=
    complexWardRead_scalar_eq_of_receivingMask D g L b j x y z (Q x) (Q y) (Q z) (hQ _) (hQ _) (hQ _)
  have hAdvance := (complexWardAdvance_eq_of_receivingMask D g L j x y z (Q x) (Q y) (Q z)
    (hQ _) (hQ _) (hQ _)).2
  have hTransfer (w : Field D L) : Q' (nativeReceivingTransfer D g L j w) =
      Q' (nativeReceivingTransfer D g L j (Q w)) := by
    have h := (complexWardAdvance_eq_of_receivingMask D g L j 0 0 w 0 0 (Q w) rfl rfl (hQ _)).2
    simpa only [complexWardAdvance_zero_left_right] using h
  have hNext := complexWardRead_scalar_eq_of_receivingMask D g L true (j+1) _ _ _ _ _ _
    (hTransfer x) (hTransfer y) hAdvance
  exact (hPrev true).trans (hStep.trans (congrArg₂ (· + ·) (hPrev false).symm hNext.symm))

/-- The dressed one-shell decomposition applies to masked rooted
representatives under the ordinary one-step vacuum and parity guards. -/
theorem complexRootedWardRepresented_decompose
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L)
    (hT : 0 < (packet7InitialRadius D / 2)*L) (κ ρ : ℝ) (j : ℕ)
    (x y z : Field D L) (a b e : ℝ≥0∞)
    (hx : RootedWardRepresented D L hT κ ρ j x a)
    (hy : RootedWardRepresented D L hT κ ρ j y b)
    (hz : RootedWardRepresented D L hT κ ρ j z e) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let r := P.scalarRatio (limitLocalValues c (V j))
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (r * Complex.I * P.sqrtDisc, -r * ((w : ℤ) : ℂ) * P.sqrtDisc))
    ‖r‖ < 1 → scalarPart (V j L) = 0 →
    (∀ u : Finset (Fin (4 * irDim c L)), ¬ Even u.card → (basis _).repr (V j L - K) u = 0) →
    nativeReceivingVacuum D g L j ≠ 0 →
    (∀ k ∈ ({j,j+1} : Finset ℕ), scalarPart (packet7C3IntegrateMarks
      (packet7C3RetainedCovariance D L k) (V k L) (0,0,0)).ordinary ≠ 0) →
    scalarPart (complexWardRead D g L true j x y z) = scalarPart (complexWardRead D g L false j x y z) +
      scalarPart (complexWardRead D g L true (j+1) (nativeReceivingTransfer D g L j x)
        (nativeReceivingTransfer D g L j y) (complexWardAdvance D g L j x y z)) := by
  intro P c V r K hr hV hEven hVac hRet
  apply complexWard_read_step_of_masked_decomposition D g L j x y z
  let Q := nativeReceivingLowModeProjection c L j
  have hCore := complexWardRead_step_of_guards D g L hL j (Q x,Q y,Q z)
  dsimp only at hCore
  apply hCore
  · exact hr
  · exact hV
  · intro u hu
    exact ⟨hEven u hu, rootedWardRepresented_repr_odd_zero D L hT κ ρ j x a hx u hu,
      rootedWardRepresented_repr_odd_zero D L hT κ ρ j y b hy u hu,
      rootedWardRepresented_repr_odd_zero D L hT κ ρ j z e hz u hu⟩
  · exact hVac
  · exact hRet j (by simp)
  · have h := hRet (j+1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self (j+1)))
    simpa only [packet7C3IntegrateMarks] using h

end TiltedIsing.Impl.RG.Weak51.WardMerger
