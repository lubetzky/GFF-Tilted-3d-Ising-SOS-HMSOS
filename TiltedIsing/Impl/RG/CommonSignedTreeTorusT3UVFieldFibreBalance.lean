-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldReceivingCharge
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVNativeFieldCharge
import Mathlib.Tactic

/-! # Balance of signed native UV receiving fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Grassmann Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvFieldHistoryImageCoefficient_eq_zero_of_unbalanced
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (b : ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} {k m : ℕ} (h : PhysicalTorusOuterHistory J k m)
    (α : Fin (physicalT3OuterEmittedDegree h) → Fin 4)
    (x : Fin (physicalT3OuterEmittedDegree h) → Q[T])
    (ha : ¬ InfraredBalancedLabels α) :
    physicalT3UVFieldHistoryImageCoefficient G S O cut r o b
      (physicalT3OuterEmittingLabel h) α x = 0 := by
  let d := physicalT3OuterEmittedDegree h
  let c (i : Fin d) := (physicalT3OuterEmittingLabel h i).2
  have hWrong : ∃ i : Fin d, ((α i).val % 2 = 0 ↔ c i = 0) := by
    by_contra! hWrong
    apply ha
    have he (i : Fin d) : (α i).val % 2 = 0 ↔ c i ≠ 0 := by
      have hh := hWrong i
      tauto
    have ho (i : Fin d) : (α i).val % 2 = 1 ↔ c i = 0 := by
      have hi := he i
      by_cases hc : c i = 0 <;> simp only [hc, iff_false, iff_true] at hi ⊢ <;> omega
    unfold InfraredBalancedLabels
    simp only [he, ho]
    exact (physicalT3_outerEmittedColour_balanced h).symm
  obtain ⟨i, hi⟩ := hWrong
  unfold physicalT3UVFieldHistoryImageCoefficient
  apply Finset.sum_eq_zero
  intro q _
  trans ∑' _ : Fin d → Γ[T], (0 : ℂ)
  · apply tsum_congr
    intro γ
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (physicalT3_uvReceivingImage_eq_zero_of_wrong_charge G S O cut r o
        (physicalT3OuterEmittingLabel h i) (α i) (x i) (q i) (γ i) hi), mul_zero]
  · simp

/-- Signed native image fibres vanish at every unbalanced receiving word
before the chart readout. The charge test already vanishes at one
original outgoing slot of each such history. -/
theorem physicalT3_uvFieldImageFibre_eq_zero_of_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) (o : X[T] → HexCoord)
    (d : ℕ) (α : Fin d → Fin 4) (x : Fin d → Q[T]) (ha : ¬ InfraredBalancedLabels α) :
    physicalT3UVFieldImageFibre F β ξ hT G S O cut r k o d α x = 0 := by
  unfold physicalT3UVFieldImageFibre
  dsimp only
  apply Finset.sum_eq_zero
  intro h _
  split
  · next e =>
      have hb : ¬ InfraredBalancedLabels (fun i => α (Fin.cast e.symm i)) := by
        subst d
        exact ha
      exact uvFieldHistoryImageCoefficient_eq_zero_of_unbalanced G S O cut r o _ h.val _ _ hb
  · rfl

end TiltedIsing.Impl.RG.Packet3
