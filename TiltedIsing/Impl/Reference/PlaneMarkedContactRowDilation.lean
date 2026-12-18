-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactRows
public import TiltedIsing.Impl.Reference.PlanePrescribedShellDilation
import Mathlib.Tactic

/-! # Dyadic alignment of each signed terminal row -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Halving positions and moving the terminal shell one step earlier preserves
each signed contact coefficient, including the separate carry and unary rows. -/
theorem selectedPositionPlaneMarkedContactRow_half_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g z : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^(j+1))⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/4 →
      ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (incoming : ℂ) (l : NativePositionLocalLabel 1),
        (∀ m k q, (labels.directions m k q).length ≤ 2) →
        (∀ m k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U m k).variation) < ⊤) →
        nativePositionPlaneMarkedContactRow labels
          (nativePositionShellGeometryPAtRatio D j z) incoming (nativePositionPlaneWords_half labels U) l =
        nativePositionPlaneMarkedContactRow labels
          (nativePositionShellGeometryPAtRatio D (j+1) z) incoming U l := by
  obtain ⟨κ₀, hκ₀, hSubset⟩ := selectedPositionPlaneTrimmedSubsetAtRatio_half_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g z j D R hg hg' hz κ hκ hcap I labels U incoming l hDirs hMass
  let G := nativePositionShellGeometryPAtRatio D j z
  let G' := nativePositionShellGeometryPAtRatio D (j+1) z
  let V := nativePositionPlaneWords_half labels U
  funext τ
  rcases τ with ((k | ⟨k,K⟩) | ⟨n,p,K⟩)
  · let f := labels.degree 1 k
    let a := (Real.sqrt (1/2))^f * (1/2 : ℝ)^(ordinaryJetOrder (labels.directions 1 k) + 1) /
      (1/2 : ℝ)^2
    let half (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) := (1/2 : ℝ) • x
    let d := incoming⁻¹^(f/2)
    change nativePositionContactAmplitude (nativePositionCarryTrim labels k)
        nativePositionTrimGeometryP (labels.colors 1 k) 1 (d • (a • (U 1 k).map half)) l =
      nativePositionContactAmplitude (nativePositionCarryTrim labels k)
        nativePositionTrimGeometryP (labels.colors 1 k) 1 (d • U 1 k) l
    rw [smul_comm d, ← VectorMeasure.map_smul]
    exact nativePositionPlaneMarkedContactAmplitude_half_engineering _ _ 1 (d • U 1 k) l
  · let dirs : Fin 1 → Fin (labels.degree 1 k) → List (Fin 2) := fun _ => labels.directions 1 k
    let read (H : NativePositionShellGeometry) (Q : NativePositionWords labels) :=
      K.val.coefficient H 0 dirs (fun a => ⟨0,a⟩) (fun _ => Q 1 k) (fun _ => incoming⁻¹) 1
    let trim := K.val.trim dirs (nativePositionSourceDegree_le 1)
    change nativePositionContactAmplitude trim nativePositionTrimGeometryP K.val.colors 1 (read G V) l =
      nativePositionContactAmplitude trim nativePositionTrimGeometryP K.val.colors 1 (read G' U) l
    have h := (hSubset i g z j hg hg' hz κ hκ hcap K.val 0 dirs
      (fun _ => hDirs 1 k) (fun _ => ⟨.inl ⟨0, labels.positive 1 k⟩⟩)
      (fun q => ⟨0,q⟩) (by simp) (by decide)
      (fun _ => U 1 k) (fun _ => incoming⁻¹) 1 1 (fun _ => hMass 1 k)).1
    change _ • (read G' U).map (fun x => (1/2 : ℝ) • x) = read G V at h
    rw [← h]
    exact nativePositionPlaneMarkedContactAmplitude_half_engineering trim K.val.colors 1 (read G' U) l
  · let dirs := fun k => labels.directions _ (p k)
    let d (m : Fin 2) := if m = 0 then (1 : ℂ) else incoming⁻¹
    let read (H : NativePositionShellGeometry) (Q : NativePositionWords labels) :=
      K.val.coefficient H 0 dirs nativePositionTupleSource
        (fun k => Q _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1
    let trim := K.val.trim dirs (nativePositionSourceDegree_le 1)
    change nativePositionContactAmplitude trim nativePositionTrimGeometryP K.val.colors 1 (read G V) l =
      nativePositionContactAmplitude trim nativePositionTrimGeometryP K.val.colors 1 (read G' U) l
    have hsrc : ∑ k : Fin (n+1+1), (nativePositionTupleSector 1 k).val = 1 := by
      rw [Fin.sum_univ_succ]
      simp [nativePositionTupleSector]
    have h := (hSubset i g z j hg hg' hz κ hκ hcap K.val 0 dirs
      (fun k => hDirs _ (p k)) (fun k => ⟨.inl ⟨0, labels.positive _ (p k)⟩⟩)
      nativePositionTupleSource hsrc (by decide)
      (fun k => U _ (p k)) (fun k => d (nativePositionTupleSector 1 k)) 1 1
      (fun k => hMass _ (p k))).1
    change _ • (read G' U).map (fun x => (1/2 : ℝ) • x) = read G V at h
    rw [← h]
    exact nativePositionPlaneMarkedContactAmplitude_half_engineering trim K.val.colors 1 (read G' U) l

end TiltedIsing.Impl.Reference.Packet7R1
