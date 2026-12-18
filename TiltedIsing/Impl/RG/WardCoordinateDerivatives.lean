-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardMixedDerivative
public import TiltedIsing.Impl.RG.WardAbsorbedGerm
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

/-! # Coordinate identification of the three Ward derivatives -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock Packet7R1

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

private local instance wardCoordinateComplete (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

private theorem coordinateSourceJets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (V : (Fin 2 → ℂ) → E) (hV : AnalyticAt ℂ V 0) :
    (∃ A, HasDerivAt (fun s => V ![s, 0]) A 0) ∧
    (∃ B, HasDerivAt (fun t => V ![0, t]) B 0) ∧
    (∃ M, HasDerivAt (fun t => deriv (fun s => V ![s, t]) 0) M 0) ∧
    ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt (fun s => V ![s, t]) (deriv (fun s => V ![s, t]) 0) 0 := by
  let e₁ : Fin 2 → ℂ := Pi.single 0 1
  let e₂ : Fin 2 → ℂ := Pi.single 1 1
  have hvec (s t : ℂ) : s • e₁ + t • e₂ = ![s, t] := by
    ext i
    fin_cases i <;> simp [e₁, e₂]
  have hLine (e : Fin 2 → ℂ) : HasDerivAt (fun s : ℂ => s • e) e 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℂ)).smul_const e
  have hLeft : HasDerivAt (fun s => V ![s, 0]) (fderiv ℂ V 0 e₁) 0 := by
    have h := hV.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hLine e₁) (by simp)
    simpa only [Function.comp_def, ← hvec, zero_smul, add_zero] using h
  have hRight : HasDerivAt (fun t => V ![0, t]) (fderiv ℂ V 0 e₂) 0 := by
    have h := hV.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hLine e₂) (by simp)
    simpa only [Function.comp_def, ← hvec, zero_smul, zero_add] using h
  have hVert : Tendsto (fun t : ℂ => t • e₂) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (hLine e₂).continuousAt.tendsto
  have hInner : ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun s => V ![s, t]) (fderiv ℂ V (t • e₂) e₁) 0 := by
    filter_upwards [hVert.eventually hV.eventually_analyticAt] with t ht
    have h := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hLine e₁).add_const (t • e₂)) (by simp)
    simpa only [Function.comp_def, hvec] using h
  have hOuter := hV.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hLine e₂) (by simp)
  have hEval := (ContinuousLinearMap.apply ℂ E e₁).hasFDerivAt.comp_hasDerivAt 0 hOuter
  exact ⟨⟨_, hLeft⟩, ⟨_, hRight⟩, ⟨_, hEval.congr_of_eventuallyEq (hInner.mono fun _ h => h.deriv)⟩,
    hInner.mono fun _ h => h.congr_deriv h.deriv.symm⟩

/-- Identify the two singleton derivatives and the inherited mixed derivative
of an exterior-algebra germ from the derivatives of all its coordinates. -/
theorem packet8Ward_derivatives_of_coordinateValues {m : ℕ}
    (V : (Fin 2 → ℂ) → Alg m) (A B M : Alg m)
    (hV : AnalyticAt ℂ V 0)
    (hCoord : ∀ S : Finset (Fin (4 * m)),
      let E := (basis m).coord S
      deriv (fun s => E (V ![s, 0])) 0 = E A ∧
      deriv (fun t => E (V ![0, t])) 0 = E B ∧
      gmt20MixedDerivative (fun x => E (V x)) = E M) :
    HasDerivAt (fun s => V ![s, 0]) A 0 ∧
    HasDerivAt (fun t => V ![0, t]) B 0 ∧
    HasDerivAt (fun t => deriv (fun s => V ![s, t]) 0) M 0 := by
  obtain ⟨⟨_, hLeft⟩, ⟨_, hRight⟩, ⟨_, hMixed⟩, hInner⟩ := coordinateSourceJets V hV
  refine ⟨hLeft.congr_deriv ?_, hRight.congr_deriv ?_, hMixed.congr_deriv ?_⟩
  · apply (basis m).ext_elem
    intro S
    let E := ((basis m).coord S).toContinuousLinearMap
    symm
    exact (hCoord S).1.symm.trans (E.hasFDerivAt.comp_hasDerivAt 0 hLeft).deriv
  · apply (basis m).ext_elem
    intro S
    let E := ((basis m).coord S).toContinuousLinearMap
    symm
    exact (hCoord S).2.1.symm.trans (E.hasFDerivAt.comp_hasDerivAt 0 hRight).deriv
  · apply (basis m).ext_elem
    intro S
    let E := ((basis m).coord S).toContinuousLinearMap
    have hC : ContDiffAt ℂ 2 (fun x => E (V x)) 0 := ((E.analyticAt _).comp hV).contDiffAt
    have h := (hCoord S).2.2
    change gmt20MixedDerivative (fun x => E (V x)) = E M at h
    rw [packet8WardMixedDerivative_eq_of_contDiffAt hC] at h
    have heq : (fun t => deriv (fun s => E (V ![s, t])) 0) =ᶠ[𝓝 0]
        fun t => E (deriv (fun s => V ![s, t]) 0) :=
      hInner.mono fun _ ht => (E.hasFDerivAt.comp_hasDerivAt 0 ht).deriv
    symm
    exact h.symm.trans (heq.deriv_eq.trans (E.hasFDerivAt.comp_hasDerivAt 0 hMixed).deriv)

end TiltedIsing.Impl.RG.Weak51
