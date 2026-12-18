-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryJoinedMass
import TiltedIsing.Impl.RG.ReferencePlanarPhysicalMarkBound

/-! # Joined mass of the actual C.3 ordinary seed -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The physical pullback and label conversion retain finite variation and the first-field pin. -/
theorem routeB_ordinaryPhysicalSupports (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hFin : ∀ f α, IsFiniteMeasure (ν f α).variation)
    (hPin : ∀ f (hf : 2 ≤ f) α, ∀ᵐ x ∂(ν f α).variation, x (.inl ⟨0, by omega⟩) = 0) :
    let μ := referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)
    (∀ n l, IsFiniteMeasure (μ n l).variation) ∧
      (∀ n l, ∀ᵐ x ∂(μ n l).variation, x 0 = 0) := by
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let N := packet7C3OrdinaryPhysicalCoefficients G ν
  let μ := referencePlanar_endpointMarks N
  have hLabel (n : ℕ) (l : Fin (n+2) → Fin 4) :=
    referencePlanar_labelConversion_support (fun f α => ν f (packet7C3SeedLabelEquiv G f α))
      (fun f α => hFin f _) (fun n α _ => hPin (n+2) (by omega) _) n l
  have hFin' (n : ℕ) (l : Fin (n+1) → Fin 4) : IsFiniteMeasure (μ n l).variation := by
    cases n with
    | zero =>
      change IsFiniteMeasure (0 : VectorMeasure (Fin 1 → ℝ × ℝ) ℂ).variation
      rw [VectorMeasure.variation_zero]
      infer_instance
    | succ n =>
      change IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure N n l).variation
      simp only [N, packet7C3OrdinaryPhysicalCoefficients]
      rw [referencePlanar_positionMap_labelConversion]
      have := (hLabel n l).1
      infer_instance
  have hPin' (n : ℕ) (l : Fin (n+1) → Fin 4) : ∀ᵐ x ∂(μ n l).variation, x 0 = 0 := by
    cases n with
    | zero => simp [μ, referencePlanar_endpointMarks]
    | succ n =>
      change ∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure N n l).variation, x 0 = 0
      simp only [N, packet7C3OrdinaryPhysicalCoefficients]
      rw [referencePlanar_positionMap_labelConversion]
      exact referencePlanar_positionMap_pin e 0 _ (hLabel n l).2
  exact ⟨hFin', hPin'⟩

private theorem routeB_ordinaryPhysicalDegreeMass_le (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) {τ η L : ℝ} (hτ : 0 ≤ τ) (hL : 1 ≤ L) (hEta : Real.sqrt L * τ ≤ η)
    (hMap : ‖(nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
      (packet7C3PositionScale_pos G)).symm.toContinuousLinearMap‖ ≤ L) :
    let μ := referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)
    (∑ l : Fin (n+2) → Fin 4, ∫⁻ x, referencePlanar_steinerWeight τ x ∂(μ (n+1) l).variation) ≤
      ENNReal.ofReal (L^2) * ∑ α, ∫⁻ x, referencePlanar_steinerWeight η x ∂(ν (n+2) α).variation := by
  classical
  intro μ
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  let N := packet7C3OrdinaryPhysicalCoefficients G ν
  let E := (Equiv.piCongrRight fun _ : Fin (n+2) => referenceTorus_labelEquiv.symm).trans
    (packet7C3SeedLabelEquiv G (n+2))
  rw [Finset.mul_sum, ← E.sum_comp]
  refine Finset.sum_le_sum fun l _ => ?_
  refine (referencePlanar_labelConversion_weight_le N τ n l).trans ?_
  exact referencePlanar_positionMap_weightedVariation_le e τ η hτ L hL hMap hEta (ν (n+2) (E l))

private theorem routeB_ordinaryJoinedDegreeBudget (B M : ℝ≥0∞) {b s : ℝ}
    (hb : 0 ≤ b) (hs : 0 < s) (left right : ℕ → ℝ≥0∞)
    (hMass : ∀ n, left n ≤ M * right (n+2)) :
    let a := ENNReal.ofReal (2*b*Real.sqrt s) * B
    (∑' n : ℕ, ENNReal.ofReal ((2*b)^(n+2) * s^((n+2 : ℝ)/2-2)) *
      (B^(n+2) * left n)) ≤
      (ENNReal.ofReal (s^(-2 : ℝ)) * M) * ∑' f, a^f * right f := by
  intro a
  let plane (f : ℕ) := a^f * right f
  refine le_trans ?_ (mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ => n+2) (fun _ _ h => Nat.add_right_cancel h) plane))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hw := hMass n
  rw [referenceTorus_rowNorm_prefactor (2*b) s (by positivity) hs]
  calc
    _ = ENNReal.ofReal (s^(-2 : ℝ)) * (a^(n+2) * left n) := by
      simp only [a, mul_pow]
      ac_rfl
    _ ≤ ENNReal.ofReal (s^(-2 : ℝ)) * (a^(n+2) * (M * right (n+2))) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl hw)
    _ = _ := by unfold plane; ac_rfl

/-- The weighted variation of the phase-free sampled seed is priced in
its original planar coordinates, with one geometric factor per field. -/
theorem routeB_ordinaryPhysicalJoinedDegreeBudget_le
    (G : AdaptedInfraredCutoffData)
    (ν : (f : ℕ) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (B : ℝ≥0∞) {b τ η L : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hL : 1 ≤ L)
    (hEta : Real.sqrt L * τ ≤ η)
    (hMap : ‖(nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
      (packet7C3PositionScale_pos G)).symm.toContinuousLinearMap‖ ≤ L) :
    let s := infraredScale G.shell 0
    let μ := referencePlanar_endpointMarks (packet7C3OrdinaryPhysicalCoefficients G ν)
    let a := ENNReal.ofReal (2*b*Real.sqrt s) * B
    (∑' n : ℕ, ENNReal.ofReal ((2*b)^(n+2) * s^((n+2 : ℝ)/2-2)) *
      ∑ l : Fin (n+2) → Fin 4, B^(n+2) *
        ∫⁻ x, referencePlanar_steinerWeight τ x ∂(μ (n+1) l).variation) ≤
      (ENNReal.ofReal (s^(-2 : ℝ)) * ENNReal.ofReal (L^2)) *
        (∑' f, a^f * ∑ α, ∫⁻ x, referencePlanar_steinerWeight η x ∂(ν f α).variation) := by
  intro s μ a
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  let left (n : ℕ) := ∑ l : Fin (n+2) → Fin 4,
    ∫⁻ x, referencePlanar_steinerWeight τ x ∂(μ (n+1) l).variation
  let right (f : ℕ) := ∑ α, ∫⁻ x, referencePlanar_steinerWeight η x ∂(ν f α).variation
  have hMass (n : ℕ) : left n ≤ ENNReal.ofReal (L^2) * right (n+2) :=
    routeB_ordinaryPhysicalDegreeMass_le G ν n hτ hL hEta hMap
  refine le_trans ?_ (routeB_ordinaryJoinedDegreeBudget B (ENNReal.ofReal (L^2)) hb hs left right hMass)
  apply le_of_eq
  apply tsum_congr
  intro n
  simp only [left, Finset.mul_sum]

end TiltedIsing.Impl.RG.Packet3
