-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionSectorEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumTupleProjection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordFieldMass

import Mathlib.Tactic

/-! # Joint correction-root mass over the planar source images -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51

private theorem correctionRootImages_fixedDegree_of_relativeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    (κ : ℝ) {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) {m : ℕ}
    (e : Fin (m+1) → CoefficientRgEdge) (k : ℕ)
    (hRelative : Summable (fun u : (Σ n, CorrectionPositiveWord n (m+1)) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g B (Prod.snd ∘ e) κ ρ s u.1 u.2)) :
    Summable (fun z : CorrectionPositiveWord k (m+1) × OrderedFieldRoot =>
      correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
        (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j), (e j).2)) (k+2)
        (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2) := by
  let Z := CorrectionPositiveWord k (m+1) × OrderedFieldRoot
  let F (u : Z) : (Σ n, CorrectionPositiveWord n (m+1)) × OrderedFieldRoot :=
    (⟨k, u.1⟩, u.2)
  have hF : Function.Injective F := by
    intro u v h
    have hfst : (F u).1 = (F v).1 := congrArg Prod.fst h
    change (⟨k, u.1⟩ : Σ n, CorrectionPositiveWord n (m+1)) = ⟨k, v.1⟩ at hfst
    have hsecond : (F u).2 = (F v).2 := congrArg Prod.snd h
    exact Prod.ext (eq_of_heq (Sigma.mk.inj hfst).2) hsecond
  let weight := ρ^(k+2) * s^(((k+2 : ℕ) : ℝ)/2-2)
  have hw : 0 < weight := by unfold weight; positivity
  let weighted (z : Z) :=
    correctionRetainedWordWeight κ s z.1 * vacuumPlanarCorrectionRootEnvelope g B
      (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j), (e j).2)) (k+2)
      (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2
  change Summable weighted
  apply (summable_mul_left_iff hw.ne').mp
  refine (hRelative.comp_injective hF).congr ?_
  intro z
  unfold F vacuumPlanarCorrectionSectorRoot weighted weight
  simp only [Function.comp_apply, mul_assoc]

/-- The relative all-degree correction mass controls the joint sum over
the original field positions, period images and correction roots. The
first physical source is pinned. Its relative position determines the
absolute translation, even when other labelled edges coincide. -/
theorem allWord_correctionRootImages_summable_of_relativeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t, f.2))) n a (fun j => x j+t)‖ =
        ‖B w n a x‖)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (T : RGTorusShape) {m k : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (a : Fin (k+2) → JetLeg) :
    Summable (fun u : (Σ n, CorrectionPositiveWord n (m+1)) × OrderedFieldRoot =>
      vacuumPlanarCorrectionSectorRoot g B (Prod.snd ∘ e) κ ρ s u.1 u.2) →
    Summable (fun u : ((Fin m → rgPeriodLattice T.basis) × (Fin (k+2) → Pt)) × OrderedFieldRoot =>
      vacuumPlanarCorrectionRootEnvelope g B (List.ofFn (vacuumLiftedSourceEdge T e u.1.1))
        (k+2) a u.1.2 u.2) := by
  intro hRelative
  let Γ := Fin m → rgPeriodLattice T.basis
  have hrow := correctionRootImages_fixedDegree_of_relativeMass g B κ hρ hs e k hRelative
  have hMass := (allWord_emittedFieldMass_le_of_relativeMass g B hB hκ hs T e k hrow).1
  let place (u : (Γ × (Fin (k+2) → Pt)) × OrderedFieldRoot) :
      (Γ × OrderedFieldRoot) × (Fin (k+2) → JetLeg × Pt) :=
    ((u.1.1, u.2), fun j => (a j, u.1.2 j))
  have hPlace : Function.Injective place := by
    intro u v h
    refine Prod.ext (Prod.ext (congrArg (fun z => z.1.1) h) ?_)
      (congrArg (fun z => z.1.2) h)
    exact funext fun j => congrArg (fun z => (z.2 j).2) h
  have hDegree : 0 < s ^ jetWordOrder a / ((k+2).factorial : ℝ) := by positivity
  apply (summable_mul_left_iff hDegree.ne').mp
  apply (hMass.comp_injective hPlace).congr
  intro u
  rfl

end TiltedIsing.Impl.RG.Packet3
