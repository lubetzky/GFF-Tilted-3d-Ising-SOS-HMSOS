-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardShellWeightDerivative
import all TiltedIsing.Impl.RG.WardShellWeightDerivative
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The mixed scalar of a prepared Ward shell -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock Packet7R1

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

/-- The scalar mixed logarithm of the prepared Ward weight equals the
mixed derivative of the centered log partition, with the two prepared
source directions and their inherited mixed derivative. -/
theorem packet8WardShellScalar_derivative_of_preparedJets {m : ℕ}
    (C : Fin m → ℂ) (U : ℂ → ℂ → Alg m) (A : ℂ → Alg m) (B M : Alg m)
    (hLeft : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt (fun s => U s t) (A t) 0 ∧
      scalarPart (U 0 t) = 0 ∧ scalarPart (A t) = 0 ∧ Commute (U 0 t) (A t))
    (hRight : HasDerivAt (U 0) B 0) (hB : scalarPart B = 0)
    (hCommB : Commute (U 0 0) B) (hMixed : HasDerivAt A M 0)
    (hAB : Commute (A 0) B) :
    let W := packet7C3IntegrateMarks C (U 0 0) (A 0, B, M)
    let Z (s t : ℂ) := scalarPart (partialWick C (expTrunc (substitute (U s t))))
    scalarPart W.ordinary ≠ 0 →
      deriv (fun t => deriv (fun s => Complex.log (Z s t / Z 0 0)) 0) 0 =
        scalarPart W.mixedLog := by
  intro W Z hVac
  let Y (s t : ℂ) := partialWick C (expTrunc (substitute (U s t)))
  let Q := (partialWick C).toContinuousLinearMap
  let S := (substitute (m := m)).toLinearMap.toContinuousLinearMap
  let E := (scalarPart (m := m)).toContinuousLinearMap
  let V (t : ℂ) := Q (expTrunc (substitute (U 0 t)) * substitute (A t))
  have hOrd : Z 0 0 = scalarPart W.ordinary := rfl
  have hZ : Z 0 0 ≠ 0 := hOrd.trans_ne hVac
  obtain ⟨_, hYright, hYmix⟩ :=
    packet8WardShellWeight_derivatives_of_preparedJets C U A B M hLeft hRight hB hCommB hMixed hAB
  have hRaw : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun s => Y s t) (V t) 0 := by
    filter_upwards [hLeft] with t ⟨hL, h₀, hA, hCA⟩
    have h := expTrunc_hasDerivAt_of_commute
      (S.hasFDerivAt.comp_hasDerivAt 0 hL)
      ((scalarPart_substitute _).trans h₀) ((scalarPart_substitute _).trans hA)
      (hCA.map substitute)
    exact Q.hasFDerivAt.comp_hasDerivAt 0 h
  have hYeq : V =ᶠ[𝓝 0] fun t => deriv (fun s => Y s t) 0 :=
    hRaw.mono fun _ h => h.deriv.symm
  have hA' : HasDerivAt (Z 0) (scalarPart W.right) 0 :=
    E.hasFDerivAt.comp_hasDerivAt 0 hYright
  have hV' : HasDerivAt (fun t => E (V t)) (scalarPart W.mixed) 0 :=
    E.hasFDerivAt.comp_hasDerivAt 0 (hYmix.congr_of_eventuallyEq hYeq)
  have hV₀ : E (V 0) = scalarPart W.left := rfl
  have hSlit : ∀ᶠ t in 𝓝 0, Z 0 t / Z 0 0 ∈ Complex.slitPlane :=
    (hA'.div_const _).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simpa only [div_self hZ] using Complex.one_mem_slitPlane))
  have hGerm : (fun t => deriv (fun s => Complex.log (Z s t / Z 0 0)) 0) =ᶠ[𝓝 0]
      fun t => E (V t) / Z 0 t := by
    filter_upwards [hRaw, hSlit, hA'.continuousAt.eventually_ne hZ] with t ht hslit hne
    have h := ((E.hasFDerivAt.comp_hasDerivAt 0 ht).div_const (Z 0 0)).clog hslit
    change HasDerivAt (fun s => Complex.log (Z s t / Z 0 0))
      (E (V t) / Z 0 0 / (Z 0 t / Z 0 0)) 0 at h
    rw [h.deriv]
    change E (V t) / Z 0 0 / (Z 0 t / Z 0 0) = _
    field_simp
  have hq := hV'.div hA' hZ
  change HasDerivAt (fun t => E (V t) / Z 0 t)
    ((scalarPart W.mixed * Z 0 0 - E (V 0) * scalarPart W.right) / (Z 0 0) ^ 2) 0 at hq
  rw [hGerm.deriv_eq, hq.deriv, hV₀, hOrd, W.scalarPart_mixedLog hVac]
  field_simp

end TiltedIsing.Impl.RG.Weak51
