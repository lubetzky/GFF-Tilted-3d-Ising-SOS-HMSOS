-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowCommonKineticRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedContactRawPrice
import TiltedIsing.Impl.Reference.PositionQuarticSignReadout
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit

/-! # Signed quartic contacts on the common grouped cuts -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- A grouped cut contributes its signed Taylor contact before the
kinetic subtraction, with the supplied outgoing divisor. -/
@[expose] noncomputable def finiteWindowGroupedPlaneOrdinaryContact
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (lab : NativePositionLocalLabel 0) (p : Σ r, FiniteWindowGroupedCutIndex r) : ℂ :=
  let K := finiteWindowGroupedCut p.2.1 p.2.2
  let dirs (k : Fin (p.1+1)) := selectedPlaneDirections ∘ (p.2.1 k).2
  let ν := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
  nativePositionContactAmplitude
    (K.trim dirs (nativePositionSourceDegree_le 0)) nativePositionTrimGeometryP K.colors ζ ν lab

private theorem rawQuarticContact_eq_zero_of_ne
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 dirs)
    (G : NativePositionTrimGeometry) (colors : Fin f → Bool × Bool) (ζ : ℂ)
    (ν : VM f 0) (β : Fin 4 → Bool × Bool) (hβ : β ≠ nativePositionLocalQuarticColors) :
    nativePositionContactAmplitude (m := 0) trim G colors ζ ν (.inr β) = 0 := by
  classical
  unfold nativePositionContactAmplitude
  dsimp only
  split_ifs with h h₂ h₄
  · have hf : f = 4 := h
    omega
  · have hf : f = 4 := h
    subst f
    rw [List.sum_eq_zero, mul_zero]
    intro x hx
    obtain ⟨⟨d,a⟩, -, rfl⟩ := List.mem_map.mp hx
    rw [nativePositionQuarticContactSign]
    split_ifs with hCanon
    · exact (hβ hCanon).elim
    all_goals exact zero_mul _
  · exact (h₄ h).elim
  · rfl

/-- Only the canonical quartic colour word can receive a grouped local
quartic term. This vanishing is cutwise and holds before summation. -/
theorem finiteWindowGroupedPlaneOrdinaryContact_quartic_eq_zero_of_ne
    (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (p : Σ r, FiniteWindowGroupedCutIndex r) (β : Fin 4 → Bool × Bool)
    (hβ : β ≠ nativePositionLocalQuarticColors) :
    finiteWindowGroupedPlaneOrdinaryContact D z ζ j U (.inr β) p = 0 := by
  exact rawQuarticContact_eq_zero_of_ne _ _ _ ζ _ β hβ

/-- A signed undivided mesh limit on the common grouped plane cuts
identifies every quartic label after the outgoing field division. -/
theorem finiteWindowGroupedPlaneQuartic_eq_prescribed_of_rawLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords) :
    let z := nativeStepRatio D g j
    let ζ := nativeDivisor D g (j+1)
    let canon : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    let a := ∑' p, finiteWindowGroupedPlaneOrdinaryContact D z 1 j U canon p
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    Tendsto (fun L : ℝ => (finiteLocalValues c L
      (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g (j+1) L)).quartic)
      atTop (𝓝 (Q.sqrtDisc ^ 2 * a)) →
    ∀ β : Fin 4 → Bool × Bool,
      (∑' p, finiteWindowGroupedPlaneOrdinaryContact D z ζ j U (.inr β) p) -
        nativePositionKineticContacts D g (j+1) 0 (.inr β) =
        nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr β) := by
  intro z ζ canon a Q c h β
  have hZero : nativePositionKineticContacts D g (j+1) 0 (.inr β) = 0 := rfl
  rw [hZero, sub_zero]
  by_cases hβ : β = nativePositionLocalQuarticColors
  · subst β
    rw [nativePositionPrescribedOrdinaryContacts_quartic_eq_of_raw_limit D g (j+1) a h, ← tsum_mul_left]
    apply tsum_congr
    intro p
    unfold finiteWindowGroupedPlaneOrdinaryContact
    dsimp only
    have hdeg : nativePositionLocalWordLabels.degree 0 (.inr nativePositionLocalQuarticColors) = 4 := rfl
    simpa only [canon, hdeg] using nativePositionContactAmplitude_eq_rescale
      ((finiteWindowGroupedCut p.2.1 p.2.2).trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
        (nativePositionSourceDegree_le 0)) nativePositionTrimGeometryP
      (finiteWindowGroupedCut p.2.1 p.2.2).colors ζ
      (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2) canon
  · simp only [finiteWindowGroupedPlaneOrdinaryContact_quartic_eq_zero_of_ne D z ζ j U _ β hβ,
      tsum_zero, nativePositionPrescribedOrdinaryContacts, ite_eq_right hβ]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
