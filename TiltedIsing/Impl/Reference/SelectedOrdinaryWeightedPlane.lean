-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryRestoredPlane
public import TiltedIsing.Impl.Reference.SelectedOrdinaryWeightedCoefficient
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Joint identification of the native history weight and plane limit -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The finite-period family converging in variation to the signed
plane coefficient is the same family that obeys the selected
ordinary Steiner bound. Uniqueness is tested on measurable indicators,
with the common Haar normalization in both formulas. -/
theorem selectedOrdinaryProjectedHistory_weightedPlane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let d := c/2
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r q t m : ℕ} {f : Fin (r+1) → ℕ}
      (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
      (e : Fin t → GeneratorSpace m) (u : Finset (Fin (2*m)))
      (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
      (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
      (hb : A.blackVertex = fun i => (pick (.inl i)).1)
      (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
      (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (_hEven : ∀ i, Even (f i)) (_ht : Even t)
      (root : Fin (r+1))
      (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
      [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
      (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)),
      let Ω := (Fin t ⊕ Fin 0) → ℝ × ℝ
      ∃ (ν : ℝ → VectorMeasure Ω ℂ) (νplane : VectorMeasure Ω ℂ),
        (∀ L, IsFiniteMeasure (ν L).variation) ∧ IsFiniteMeasure νplane.variation ∧
        Tendsto (fun L => VectorMeasure.etvDist (ν L) νplane) atTop (𝓝 0) ∧
        ∀ (L : ℝ) (hL : 0 < L) [Fact (0 < d*L)] [Fact (0 < R*(d*L))],
          ‖adaptedMode L (0,0)‖ ≤ c*R →
          let T := d*L
          let S := H.1.val
          let weight (x : Ω) := referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l)
          let M i := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U L i).variation
          (∀ (F : Ω → ℂ), Measurable F → ∀ K : ℝ, (∀ y, ‖F y‖ ≤ K) →
            (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν L]) =
              ((T : ℂ)^2)⁻¹ * ∫ᵛ y,
                nativeCenteredProjectedRestoredWordTest D g j L A e u S H.2.val pick χ ψ anchor F y
                  ∂[ContinuousLinearMap.mul ℝ ℂ;
                    referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U L i))]) ∧
          (∫⁻ o, weight o ∂(ν L).variation) ≤
            (∏ i, M i) * (‖(monomialBasis m).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ₑ *
              (ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((384/Real.pi^2)*R)^(q-r))) := by
  classical
  obtain ⟨B,κ₀,hB,hκ₀,hWeight⟩ := selectedOrdinaryProjectedHistory_weightedCoefficient P
  refine ⟨B,κ₀,hB,hκ₀,?_⟩
  intro i g j D c d R hz κ hκ hκcap r q t m f A e u pick χ ψ anchor hb hw H he ht root U V _ _ hU Ω
  obtain ⟨ν,νplane,hFinite,hPlane,hLim,hTest⟩ :=
    nativeOrdinaryRestoredHistory_coefficients_tendsto D g j hz he ht A e u pick χ ψ
      hb hw H root anchor U V hU
  have hd : 0 < d := half_pos (packet7Radius_pos D)
  have hR : 0 < R := by dsimp only [R]; positivity
  let OK (L : ℝ) := 0 < L ∧ ‖adaptedMode L (0,0)‖ ≤ c*R
  let get (L : ℝ) (h : OK L) :=
    let : Fact (0 < d*L) := ⟨mul_pos hd h.1⟩
    let : Fact (0 < R*(d*L)) := ⟨mul_pos hR (mul_pos hd h.1)⟩
    hWeight i g j hz h.1 h.2 κ hκ hκcap A e u pick χ ψ anchor hb hw H he ht root (U L)
  let ν' (L : ℝ) := if h : OK L then (get L h).choose else ν L
  have hFin (L : ℝ) : IsFiniteMeasure (ν' L).variation := by
    by_cases h : OK L
    · rw [show ν' L = (get L h).choose from dite_eq_left h]
      exact (get L h).choose_spec.1
    · rw [show ν' L = ν L from dite_eq_right h]
      exact hFinite L
  refine ⟨ν',νplane,hFin,hPlane,hLim.congr' ?_,?_⟩
  · filter_upwards [hTest] with L hTest
    by_cases h : OK L
    · let : Fact (0 < d*L) := ⟨mul_pos hd h.1⟩
      have hEq : ν L = (get L h).choose := by
        apply VectorMeasure.ext
        intro K hK
        let F : Ω → ℂ := K.indicator (fun _ => 1)
        have hF : Measurable F := measurable_const.indicator hK
        have hBound : ∀ y, ‖F y‖ ≤ 1 := fun y => by by_cases h : y ∈ K <;> simp [F, h]
        have : IsFiniteMeasure (get L h).choose.variation := (get L h).choose_spec.1
        have h := (hTest F hF 1 hBound).trans ((get L h).choose_spec.2.2 F hF 1 hBound).symm
        simpa only [F, VectorMeasure.integral_indicator_const _ hK, ContinuousLinearMap.mul_apply',
          one_mul] using h
      rw [show ν' L = (get L h).choose from dite_eq_left h, hEq]
    · rw [show ν' L = ν L from dite_eq_right h]
  · intro L hL hT hRT hMode T S weight M
    have h : OK L := ⟨hL,hMode⟩
    rw [show ν' L = (get L h).choose from dite_eq_left h]
    exact ⟨(get L h).choose_spec.2.2,(get L h).choose_spec.2.1⟩

end TiltedIsing.Impl.Reference.Packet7R1
