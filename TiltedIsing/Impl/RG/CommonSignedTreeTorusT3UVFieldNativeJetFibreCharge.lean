-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetFibre
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVNativeFieldCharge
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterOutgoingImages

/-! # Charge support of the signed derivative-labelled native histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvFieldNativeSection_receive_eq_zero_of_charge
    {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (P : PhysicalDispersionSetup) (C : Matrix (Fin m) (Fin m) ℂ)
    (hA : (1 + (uvFieldNativeSectionCompensator P ix).transpose * C).det ≠ 0)
    (u v : JetLeg × Q[T])
    (h : ¬ (u.1.1.val % 2 = 0 ↔ v.1.1.val % 2 = 0)) :
    uvFieldNativeSection_receive ix C (uvFieldNativeSectionCompensator P ix) u v = 0 := by
  have hi := uvFieldNativeSection_inverse_charge P ix C hA (ix.symm u) (ix.symm v)
  simp only [Equiv.apply_symm_apply] at hi
  by_cases hu : u.1.1.val % 2 = 0
  · have hv : v.1.1.val % 2 ≠ 0 := fun hv => h (iff_of_true hu hv)
    simpa only [uvFieldNativeSection_receive, hu, ite_true] using hi.1 hu hv
  · have hv : v.1.1.val % 2 = 0 := by
      by_contra hn
      exact h (iff_of_false hu hn)
    simpa only [uvFieldNativeSection_receive, hu, ite_false] using hi.2 hu hv

/-- A derivative-labelled receiving entry is supported on the charge of
the original outgoing physical slot. -/
theorem uvFieldNativeSection_outerReceive_eq_zero_of_wrong_charge
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (P : PhysicalDispersionSetup) (C : Matrix (Fin m) (Fin m) ℂ)
    (hA : (1 + (uvFieldNativeSectionCompensator P ix).transpose * C).det ≠ 0)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (p : Fin (Fintype.card X[T]) × Fin 2) (l : JetLeg × Q[T])
    (h : (l.1.1.val % 2 = 0) ↔ p.2 = 0) :
    uvFieldNativeSection_outerReceive G ix C (uvFieldNativeSectionCompensator P ix)
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
      (physicalTorusUVSiteLift cut G.twist r G.sites (physicalTorusOuterWordVector p)) l = 0 := by
  rw [outerSiteLift_wordVector]
  unfold uvFieldNativeSection_outerReceive
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  by_cases hb : (G.sites j).2 = true
  · by_cases hp : p.2 = 0
    · have hl := h.mpr hp
      rw [show (∑ w : Fin 2, uvFieldNativeSection_receive ix C
          (uvFieldNativeSectionCompensator P ix)
          ((if (G.sites j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (G.sites j).1) l) = 0 by
        apply Finset.sum_eq_zero
        intro w _
        apply uvFieldNativeSection_receive_eq_zero_of_charge ix P C hA
        simp [hb, hl, jetWhiteLabel]]
      exact mul_zero _
    · simp [torusFirstTreesPhysicalSiteVector, hp, hb]
  · have hb' : (G.sites j).2 = false := Bool.eq_false_of_not_eq_true hb
    by_cases hp : p.2 = 0
    · simp [torusFirstTreesPhysicalSiteVector, hp, hb']
    · have hl : l.1.1.val % 2 ≠ 0 := fun he => hp (h.mp he)
      rw [show (∑ w : Fin 2, uvFieldNativeSection_receive ix C
          (uvFieldNativeSectionCompensator P ix)
          ((if (G.sites j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (G.sites j).1) l) = 0 by
        apply Finset.sum_eq_zero
        intro w _
        apply uvFieldNativeSection_receive_eq_zero_of_charge ix P C hA
        simp [hb', hl, jetBlackLabel]]
      exact mul_zero _

private theorem uvFieldNativeHistory_prod_eq_zero_of_unbalanced
    {T : RGTorusShape} {edges : Finset (RGTorusEdgeOrbit T)} {k m : ℕ}
    (h : PhysicalTorusOuterHistory edges k m)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × Q[T] → ℂ)
    (hReceive : ∀ p l, ((l.1.1.val % 2 = 0) ↔ p.2 = 0) → receive p l = 0)
    (α : Fin (physicalT3OuterEmittedDegree h) → JetLeg)
    (x : Fin (physicalT3OuterEmittedDegree h) → Q[T])
    (hα : ¬ InfraredBalancedLabels (fun i => (α i).1)) :
    (∏ i, receive (physicalT3OuterEmittingLabel h i) (α i, x i)) = 0 := by
  let c (i : Fin (physicalT3OuterEmittedDegree h)) := (physicalT3OuterEmittingLabel h i).2
  have hWrong : ∃ i, ((α i).1.val % 2 = 0 ↔ c i = 0) := by
    by_contra! hWrong
    apply hα
    have he (i : Fin (physicalT3OuterEmittedDegree h)) :
        (α i).1.val % 2 = 0 ↔ c i ≠ 0 := by
      have hh := hWrong i
      tauto
    have ho (i : Fin (physicalT3OuterEmittedDegree h)) :
        (α i).1.val % 2 = 1 ↔ c i = 0 := by
      have hi := he i
      by_cases hc : c i = 0 <;> simp only [hc, iff_false, iff_true] at hi ⊢ <;> omega
    unfold InfraredBalancedLabels
    simp only [he, ho]
    exact (physicalT3_outerEmittedColour_balanced h).symm
  obtain ⟨i, hi⟩ := hWrong
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (hReceive (physicalT3OuterEmittingLabel h i) (α i, x i) hi)

/-- The original emitted occurrences are balanced. Any unbalanced
derivative-labelled receiving word therefore has at least one zero
receiving entry in each of its original native histories. -/
theorem physicalT3_uvNativeJetHistoryFibre_eq_zero_of_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member))
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k d : ℕ)
    (α : Fin d → JetLeg) (x : Fin d → Q[T])
    (hα : ¬ InfraredBalancedLabels (fun i => (α i).1)) :
    physicalT3UVNativeJetHistoryFibre F β ξ hT G frame O ix cut r k d α x = 0 := by
  let τ := G.flavorTwist O
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) τ ∘ G.grid
  let I := coefficientRgRetainedCutoffModes O 0 q
  let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
  let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
    finiteVolumeBBFGridBlack _ τ (finiteVolumeBBFSiteLeg _ (ix l)) (G.grid i)
  let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
    finiteVolumeBBFGridWhite _ τ (finiteVolumeBBFSiteLeg _ (ix l)) (G.grid i)
  let B := B₀ * M
  let W := W₀ * M
  let C := B * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * W.transpose
  let P := sourceFastSetup frame.family frame.member
  let J := uvFieldNativeSectionCompensator P ix
  let receive (p : Fin (Fintype.card X[T]) × Fin 2) (l : JetLeg × Q[T]) :=
    uvFieldNativeSection_outerReceive G ix C J (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) G.sites
      (physicalTorusUVSiteLift cut G.twist r G.sites (physicalTorusOuterWordVector p)) l
  have hA : (1 + J.transpose * C).det ≠ 0 :=
    (uvFieldNativeSection_inverse_eq_physicalGrid G frame O hp hχ ix hden).1
  have hReceive (p : Fin (Fintype.card X[T]) × Fin 2) (l : JetLeg × Q[T])
      (hl : (l.1.1.val % 2 = 0) ↔ p.2 = 0) : receive p l = 0 :=
    uvFieldNativeSection_outerReceive_eq_zero_of_wrong_charge G ix P C hA cut r p l hl
  unfold physicalT3UVNativeJetHistoryFibre
  dsimp only
  apply Finset.sum_eq_zero
  intro h _
  split
  · next e =>
    have ha : ¬ InfraredBalancedLabels (fun i => (α (Fin.cast e.symm i)).1) := by
      cases e
      exact hα
    have hz := uvFieldNativeHistory_prod_eq_zero_of_unbalanced h.val receive hReceive
      (fun i => α (Fin.cast e.symm i)) (fun i => x (Fin.cast e.symm i)) ha
    exact congrArg (_ * ·) hz |>.trans (mul_zero _)
  · rfl

end TiltedIsing.Impl.RG.Packet3
