-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4ActualMarkedSeed
public import TiltedIsing.Impl.Reference.W1SelectedPhysical
import TiltedIsing.Impl.Reference.NativeCoefficientLift
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import Mathlib.Tactic

/-! # Incoming ordinary and actual marked rows at depth zero -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Join the chosen ordinary torus row family to the period-dependent
calibrated marked UV rows. -/
@[expose] noncomputable def nativeW4CombinedActualUVSeed
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (ordinary : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    NativePositionWords (Packet7W1SelectedCombinedBase D 1).2 :=
  Fin.cases (motive := fun m =>
    (l : (Packet7W1SelectedCombinedBase D 1).1 m) →
      VectorMeasure ((Fin ((Packet7W1SelectedCombinedBase D 1).2.degree m l) ⊕ Fin m.val) →
        ℝ × ℝ) ℂ) (ordinary 0) (fun i l => by
          have hi : i = 0 := Fin.eq_zero i
          subst i
          exact nativeW4ActualMarkedSeed D g 1 μ l)

/-- Exact signed reads of the ordinary seed and of the actual marked UV
rows give the two coefficient reads used by the depth-one corner bound. -/
theorem nativeW4CombinedActualUVSeed_hasSum_maskedCoord
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ ρ C : ℝ)
    (seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (μ : ℝ → ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hOrd : Packet7W1SelectedOrdinarySeedData P i κ ρ C g seedT seedP) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T L := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let mark := markedUVPositionLabels D 1
    let labels := (Packet7W1SelectedCombinedBase D 1).2
    let x L := nativeCalibratedInsertion D g 1 L 0
    let X L := nativePositionTorusTrackTarget D g 1 0 0 L 0
    (∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < T L)], ∃ H,
      NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
        g c L 1 H ∧
      ∀ u, HasSum (fun l => (basis _).coord u
        (nativeSuccessorPairedJetWord c L (T L) a (mark.colors 1 l)
          (mark.directions 1 l) (nativeW4ActualMarkedSeed D g 1 (μ L) l)))
        ((basis _).coord u (x L))) →
    ∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < T L)], ∃ H,
      NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
        g c L 1 H ∧
      let Q := nativeReceivingLowModeProjection c L 0
      ∀ (m : Fin 2) v, HasSum (fun l => (basis _).coord v (Q (nativeSuccessorPairedJetWord c L (T L) a
        (labels.colors m l) (labels.directions m l)
        (nativeW4CombinedActualUVSeed D g (seedT L) (μ L) m l))))
        ((basis _).coord v (Q (if m = 0 then X L else x L))) := by
  intro D c T a mark labels x X hMark
  have ho := hOrd.1
  filter_upwards [ho, hMark] with L hOrdL hMarkL
  intro hT
  obtain ⟨H, hLimit, hReads⟩ := hMarkL
  refine ⟨H, hLimit, ?_⟩
  intro Q m v
  let read := (basis _).coord v ∘ₗ Q.toLinearMap
  have hInv : ∀ z, read (Q z) = read z := by
    intro z
    change (basis _).coord v (Q (Q z)) = (basis _).coord v (Q z)
    congr 1
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro k
    split_ifs <;> norm_num
  by_cases hm : m = 0
  · subst m
    rw [if_pos rfl]
    let Y l := nativePositionTorusTrackRow nativePositionOrdinaryTrackSeedLabels D 0 L hT.out 0 (seedT L) l
    have h := hOrdL hT.out 0 read hInv
    change HasSum (fun l => read (Y l)) (read (Q (if (0 : Fin 2) = 0 then X L else 0))) at h
    rw [if_pos rfl, hInv] at h
    simp only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
    refine h.congr_fun ?_
    intro l
    simp only [Y, nativePositionTorusTrackRow, nativePositionTrackLabels,
      nativeW4CombinedActualUVSeed, Packet7W1SelectedCombinedBase, Fin.cases_zero]
    rfl
  · have hm' : m = 1 := by omega
    subst m
    rw [if_neg hm]
    let Y l := nativeSuccessorPairedJetWord c L (T L) a (mark.colors 1 l) (mark.directions 1 l)
      (nativeW4ActualMarkedSeed D g 1 (μ L) l)
    have h := nativeReceiving_hasSum_of_coordinateReconstruction c L 0 (x L) (x L)
      Y Y rfl (fun _ => rfl) hReads read hInv
    change HasSum (fun l => read (Y l)) (read (Q (x L))) at h
    rw [hInv] at h
    simp only [read, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
    refine h.congr_fun ?_
    intro l
    simp only [Y, nativeW4CombinedActualUVSeed, Packet7W1SelectedCombinedBase, Fin.cases_succ]
    rfl

end TiltedIsing.Impl.Reference.Packet7R1
