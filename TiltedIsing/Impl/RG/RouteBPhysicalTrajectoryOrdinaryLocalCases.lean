-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryContacts
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryQuarticMatch
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The restored Dirac rows against the prepared local read, by receiving degree -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The restored seed of the ordinary step: the summed contacts at the outgoing divisor, less
the kinetic subtraction. -/
@[expose] noncomputable def ordSeed (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) (l : NativePositionLocalLabel 0) : ℂ :=
  (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D (g : ℂ) j)
    (1 + nativeStepRatio D (g : ℂ) (j+1)) j U l p) -
    finiteWindowKineticContacts (nativeStepRatio D (g : ℂ) (j+1)) 0 l

theorem ordSeed_scale (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (l : NativePositionLocalLabel 0) (C : ℂ)
    (hC : HasSum (fun p => finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D (g : ℂ) j)
      1 j U l p) C) :
    ordSeed D g j U l = (1 + nativeStepRatio D (g : ℂ) (j+1))⁻¹ ^
      (nativePositionLocalWordLabels.degree 0 l / 2) * C -
        nativePositionKineticContacts D g (j+1) 0 l := by
  unfold ordSeed
  rw [ordX_kinetic, tsum_congr (fun p => ordContact_scale D _ _ j U l p), tsum_mul_left,
    hC.tsum_eq]

theorem ordSeed_quartic_ne (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (β : Fin 4 → Bool × Bool) (hβ : β ≠ nativePositionLocalQuarticColors) :
    ordSeed D g j U (.inr β : NativePositionLocalLabel 0) = 0 := by
  have h : ∀ p, finiteWindowGroupedPlaneOrdinaryContact D (nativeStepRatio D (g : ℂ) j)
      (1 + nativeStepRatio D (g : ℂ) (j+1)) j U (.inr β : NativePositionLocalLabel 0) p = 0 :=
    fun p => ordContact_quartic_ne D _ _ j U β hβ p
  have hk : finiteWindowKineticContacts (nativeStepRatio D (g : ℂ) (j+1)) 0
      (.inr β : NativePositionLocalLabel 0) = 0 := rfl
  unfold ordSeed
  rw [hk, tsum_congr h]
  simp

/-- Degree two. -/
theorem ordLocal_two (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U V : SelectedPlaneWords)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 0 → Plane)
    (C : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2) → ℂ)
    (hC : ∀ l, HasSum (fun p => finiteWindowGroupedPlaneOrdinaryContact D
      (nativeStepRatio D (g : ℂ) j) 1 j U (.inl l) p) (C l))
    (hm : ∀ (β : ReceiverLegs 2) a b, Integrable (fun x => ‖x a - x b‖)
      (V 2 0 β Fin.elim0).variation)
    (hRaw : receiverLocalAction D V Fin.elim0 α μ =
      ∑ l, C l * packet9RouteB_quadraticContactTest D α μ l) :
    ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = 2},
      ordRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D (g : ℂ) j))
        (1 + nativeStepRatio D (g : ℂ) (j+1)) U (ordSeed D g j U) 2 α μ ⟨.inr l.1, l.2⟩ =
    receiverLocalAction D (prepared D g (j+1) V) Fin.elim0 α μ := by
  rw [ordRows_local_two, ordPrepared_localTwo D g (j+1) V α μ C hm hRaw]
  have hseed (q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) :
      ordSeed D g j U (.inl q) = (nativeDivisor D g (j+1))⁻¹ * C q -
        nativePositionKineticContacts D g (j+1) 0 (.inl q) := by
    rw [ordSeed_scale D g j U (.inl q) (C q) (hC q)]
    have hd : nativePositionLocalWordLabels.degree 0 (.inl q : NativePositionLocalLabel 0) = 2 := rfl
    rw [hd, show (2 : ℕ) / 2 = 1 by norm_num, pow_one]
    rfl
  simp only [hseed, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

/-- Degree four. -/
theorem ordLocal_four (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U V : SelectedPlaneWords)
    (α : Fin 4 → Bool × Bool) (μ : Slots 4 0 → Plane) (C4 : ℂ)
    (hC : HasSum (fun p => finiteWindowGroupedPlaneOrdinaryContact D
      (nativeStepRatio D (g : ℂ) j) 1 j U (.inr nativePositionLocalQuarticColors) p) C4)
    (hm : ∀ (β : ReceiverLegs 4) a b, Integrable (fun x => ‖x a - x b‖)
      (V 4 0 β Fin.elim0).variation)
    (hRaw : receiverLocalAction D V Fin.elim0 α μ =
      nativePositionQuarticContactSign α nativePositionLocalQuarticColors * C4) :
    ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = 4},
      ordRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D (g : ℂ) j))
        (1 + nativeStepRatio D (g : ℂ) (j+1)) U (ordSeed D g j U) 4 α μ ⟨.inr l.1, l.2⟩ =
    receiverLocalAction D (prepared D g (j+1) V) Fin.elim0 α μ := by
  rw [ordRows_local_four, ordPrepared_localFour D g (j+1) V α μ hm, hRaw]
  exact ordLocalRows_four_eq D α μ (fun β => ordSeed D g j U (.inr β))
    ((nativeDivisor D g (j+1))⁻¹ ^ 2) C4 (by
      intro β
      by_cases hβ : β = nativePositionLocalQuarticColors
      · subst hβ
        rw [if_pos rfl, ordSeed_scale D g j U _ C4 hC]
        change _ * C4 - 0 = _
        rw [sub_zero]
        rfl
      · rw [if_neg hβ]
        exact ordSeed_quartic_ne D g j U β hβ)

/-- Other degrees carry no restored rows and no local read. -/
theorem ordLocal_other (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U V : SelectedPlaneWords)
    {f : ℕ} (hf2 : f ≠ 2) (hf4 : f ≠ 4) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) :
    ∑' l : {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = f},
      ordRowRead D (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D (g : ℂ) j))
        (1 + nativeStepRatio D (g : ℂ) (j+1)) U (ordSeed D g j U) f α μ ⟨.inr l.1, l.2⟩ =
    receiverLocalAction D (prepared D g (j+1) V) Fin.elim0 α μ := by
  have : IsEmpty {l : NativePositionLocalLabel 0 // nativePositionLocalWordLabels.degree 0 l = f} :=
    ⟨fun l => by
      rcases l with ⟨l | l, h⟩
      · exact hf2 h.symm
      · exact hf4 h.symm⟩
  rw [tsum_empty]
  symm
  have : ∀ (β : ReceiverLegs f) (q : Slots f 0 → Plane),
      receiverLocal D (selectedPlaneDirections ∘ β) (prepared D g (j+1) V f 0 β Fin.elim0) q = 0 := by
    intro β q
    simp [receiverLocal, planeTrimLocal, hf2, hf4]
  simp [receiverLocalAction, receiverAlt, this]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
