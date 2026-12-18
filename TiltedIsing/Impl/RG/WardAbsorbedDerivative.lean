-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardShellNormalizedDerivative
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import TiltedIsing.Impl.RG.WardShellScalarDerivative
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

/-! # The Ward derivatives in the native absorbed shell -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock Packet7R1 GMT20Parameters Grassmann

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

/-- The two singleton derivatives and mixed derivative of the native absorbed
step, including its vacuum scalar. The kinetic jet is the zero-source jet and
the three source directions pass through the same linear field rescaling. -/
theorem packet8WardAbsorbed_derivatives_of_incoming (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ)
    (V : ℂ → ℂ → Alg (irDim (packet7InitialRadius D) L))
    (A : ℂ → Alg (irDim (packet7InitialRadius D) L))
    (B M : Alg (irDim (packet7InitialRadius D) L))
    (hZero : V 0 0 = gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j L)
    (hEven : ∀ s t, Packet9ReferenceEven (V s t))
    (hScalar : ∀ᶠ t : ℂ in 𝓝 0, ∀ᶠ s : ℂ in 𝓝 0, scalarPart (V s t) = 0)
    (hLeft : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt (fun s => V s t) (A t) 0)
    (hRight : HasDerivAt (V 0) B 0) (hMixed : HasDerivAt A M 0)
    (hVac : nativeReceivingVacuum D g L j ≠ 0) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let z := nativeStepRatio D g j
    let U (s t : ℂ) := gmt20NativeShellInput P c L z (V s t)
    let Y (s t : ℂ) := partialWick (P.shellCovariance c L j z) (expTrunc (substitute (U s t)))
    let W := packet7C3WardAbsorbedWeight D g L j (A 0, B, M)
    HasDerivAt (fun s => logNormalized (Y s 0)) W.normalizedMarks.1 0 ∧
    HasDerivAt (fun t => logNormalized (Y 0 t)) W.normalizedMarks.2.1 0 ∧
    HasDerivAt (fun t => deriv (fun s => logNormalized (Y s t)) 0) W.normalizedMarks.2.2 0 ∧
    deriv (fun t => deriv (fun s =>
      Complex.log (scalarPart (Y s t) / scalarPart (Y 0 0)) - scalarPart (U s t)) 0) 0 =
      scalarPart W.mixedLog := by
  intro P c z U Y W
  let R := (rescaleEven (m := irDim c L) (1 + z)⁻¹).toContinuousLinearMap
  let C := P.shellCovariance c L j z
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  have hU (s t : ℂ) : U s t = R (V s t) - R K := by
    change rescaleEven _ (V s t - K) = _
    exact map_sub (rescaleEven _) _ _
  have hUscalar (s t : ℂ) : scalarPart (U s t) = scalarPart (V s t) := by
    change scalarPart (rescaleEven _ (V s t - K)) = _
    rw [scalarPart_rescaleEven, map_sub, scalarPart_localQuadratic, sub_zero]
  have hUeven (s t : ℂ) : Packet9ReferenceEven (U s t) :=
    packet9ReferenceShellInput_even D L z (hEven s t)
  have hDeriv {f : ℂ → Alg (irDim c L)} {v : Alg (irDim c L)}
      (h : HasDerivAt f v 0) : HasDerivAt (fun s => R (f s) - R K) (R v) 0 :=
    (R.hasFDerivAt.comp_hasDerivAt 0 h).sub_const _
  let E := (scalarPart (m := irDim c L)).toContinuousLinearMap
  have hPrepared : ∀ᶠ t : ℂ in 𝓝 0,
      HasDerivAt (fun s => U s t) (R (A t)) 0 ∧ scalarPart (U 0 t) = 0 ∧
        scalarPart (R (A t)) = 0 ∧ Commute (U 0 t) (R (A t)) := by
    filter_upwards [hLeft, hScalar] with t hL hS
    have h := hDeriv hL
    simp only [← hU] at h
    have hEs := E.hasFDerivAt.comp_hasDerivAt 0 h
    have hS' : (fun s => E (U s t)) =ᶠ[𝓝 0] fun _ => (0 : ℂ) :=
      hS.mono fun s hs => (hUscalar s t).trans hs
    exact ⟨h, hS'.self_of_nhds, hEs.deriv.symm.trans (hS'.deriv_eq.trans (deriv_const _ _)),
      (hUeven 0 t).commute _⟩
  have hR : HasDerivAt (U 0) (R B) 0 := by
    simpa only [← hU] using hDeriv hRight
  have hB : scalarPart (R B) = 0 := by
    have hS : (fun t => E (U 0 t)) =ᶠ[𝓝 0] fun _ => (0 : ℂ) :=
      hPrepared.mono fun _ ht => ht.2.1
    exact (E.hasFDerivAt.comp_hasDerivAt 0 hR).deriv.symm.trans
      (hS.deriv_eq.trans (deriv_const _ _))
  let F := (parityMap (Gen (irDim c L))).toLinearMap.toContinuousLinearMap
  have hAeven : ∀ᶠ t : ℂ in 𝓝 0, Packet9ReferenceEven (R (A t)) := by
    filter_upwards [hPrepared] with t ht
    have h := F.hasFDerivAt.comp_hasDerivAt 0 ht.1
    have heq : (fun s => F (U s t)) = (fun s => U s t) := funext fun s => hUeven s t
    change HasDerivAt (fun s => F (U s t)) (F (R (A t))) 0 at h
    rw [heq] at h
    exact h.deriv.symm.trans ht.1.deriv
  have hWord : packet7C3IntegrateMarks C (U 0 0) (R (A 0), R B, R M) = W := by
    change packet7C3IntegrateMarks C (gmt20NativeShellInput P c L z (V 0 0)) _ = W
    rw [hZero]
    rfl
  have hOrd : scalarPart W.ordinary ≠ 0 := hVac
  have hW : scalarPart (packet7C3IntegrateMarks C (U 0 0) (R (A 0), R B, R M)).ordinary ≠ 0 :=
    hWord ▸ hOrd
  have hMix := R.hasFDerivAt.comp_hasDerivAt 0 hMixed
  have hComm := (hAeven.self_of_nhds).commute (R B)
  have hN := packet8WardShellNormalized_derivatives_of_preparedJets C U (fun t => R (A t))
    (R B) (R M) hPrepared (hAeven.mono fun t ht => ⟨hUeven 0 t, ht⟩)
    hR hB ((hUeven 0 0).commute _) hMix hComm hW
  have hS := packet8WardShellScalar_derivative_of_preparedJets C U (fun t => R (A t))
    (R B) (R M) hPrepared hR hB ((hUeven 0 0).commute _) hMix hComm hW
  rw [hWord] at hN hS
  refine ⟨hN.1, hN.2.1, hN.2.2, ?_⟩
  refine (EventuallyEq.deriv_eq ?_).trans hS
  filter_upwards [hScalar] with t ht
  apply EventuallyEq.deriv_eq
  filter_upwards [ht] with s hs
  change Complex.log (scalarPart (Y s t) / scalarPart (Y 0 0)) - scalarPart (U s t) =
    Complex.log (scalarPart (Y s t) / scalarPart (Y 0 0))
  rw [hUscalar, hs, sub_zero]

end TiltedIsing.Impl.RG.Weak51
