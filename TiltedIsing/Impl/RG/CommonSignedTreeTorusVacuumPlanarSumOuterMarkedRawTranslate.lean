-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterWindowInputs
public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionChildMass
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import Mathlib.Tactic

/-! # Translation of the absolute ordered marked input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Filter
open scoped ENNReal NNReal Topology

private theorem vacuumPlanar_unsignedSourceShift_part
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (d : HexCoord) (S : Finset FieldOccurrence)
    (hw : ∀ m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    {E E' : Finset CoefficientRgEdge}
    (h : E' = E.map (movingSourceEdgeShift d).toEmbedding)
    (A : CoefficientRgFiniteSource E) :
    coefficientRgFirstStepSourcePart w (initialSourceShiftField (initialSourceShift d h) A)
      (S.image (firstBulkFieldTranslation d)) =
      coefficientRgFirstStepSourcePart w A S := by
  unfold coefficientRgFirstStepSourcePart
  rw [← (movingMultiIndexShift d).tsum_eq]
  apply tsum_congr
  intro m
  simp only [movingMultiIndexShift_eq_zero, hw, initialSourceShift_monomial d h]

private theorem vacuumPlanar_unsignedSourceShift_field
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (d : HexCoord)
    (hw : ∀ S m,
      w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) =
        w S m)
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → ℤ × ℤ)
    {E E' : Finset CoefficientRgEdge}
    (h : E' = E.map (movingSourceEdgeShift d).toEmbedding)
    (A : CoefficientRgFiniteSource E) :
    let t := selectedPatchFourierCoord d
    let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    let S := Finset.univ.image v
    let sign := initialEndpoint_transportSign (firstBulkFieldTranslation d) S
    coefficientRgFirstStepSourceField w p (initialSourceShiftField (initialSourceShift d h) A)
        k α (fun i => x i + t) =
      ((sign * infraredFermiPhase p (fun i => (α i).1) (fun _ => t)) *
        coefficientRgFirstStepSourceField w p A k α x) := by
  classical
  intro t v S sign
  simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw]
  split_ifs
  · let b := firstBulkFieldTranslation d
    have hv : initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -(x i + t)) = b ∘ v := by
      funext i
      rcases x i with ⟨u₁,u₂⟩
      rcases d with ⟨d₁,d₂⟩
      simp [b, v, t, initialEndpoint_originalTuple, firstBulkFieldTranslation,
        firstBulkFourierShift, selectedPatchFourierCoord, add_comm]
    have hp : infraredFermiPhase p (fun i => (α i).1) (fun i => x i + t) =
        infraredFermiPhase p (fun i => (α i).1) x *
          infraredFermiPhase p (fun i => (α i).1) (fun _ => t) := by
      rw [infraredFermiPhase_translate,
        show (fun _ : Fin k => t) = (fun i => (0 : Fin k → ℤ × ℤ) i + t) by simp,
        infraredFermiPhase_translate]
      simp [infraredFermiPhase, rgIntegerDisplacement, sourceMomentumDot]
    simp only [coefficientRgTorusFirstStepOrderedBulkKernel, hv, hp]
    by_cases hi : Function.Injective v
    · have hdec (u : Fin k → FieldOccurrence) : @Finset.image (Fin k) FieldOccurrence
          (fun a b => LinearOrder.toDecidableEq a b) u Finset.univ = Finset.univ.image u := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have him : Finset.univ.image (b ∘ v) = S.image b := (Finset.image_image).symm
      unfold initialEndpoint_orderedSupport
      rw [initialEndpoint_orderingSign_transport b v hi, hdec, hdec, him,
        vacuumPlanar_unsignedSourceShift_part w d S (hw S) h]
      change _ = (initialEndpoint_transportSign b S * _) * _
      ring
    · rw [initialEndpoint_orderedSupport_repeated _ v hi,
        initialEndpoint_orderedSupport_repeated _ _ (fun hf => hi (Function.Injective.of_comp hf))]
      ring
  · ring

/-- An unsigned support envelope still has translation-invariant
absolute ordered source coefficients. The exterior support transport
contributes only a unit sign at a fixed outgoing word. -/
theorem vacuumPlanar_sourceTupleReadout_norm_translate_of_unsignedSupport
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hnorm : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → ℤ × ℤ)
    {n : ℕ} (e : Fin n → CoefficientRgEdge) (d : HexCoord) :
    ‖coefficientRgSourceTupleReadout
      (fun E A => coefficientRgFirstStepSourceField w p (F := E) A k α
        (fun i => x i + selectedPatchFourierCoord d))
      (fun i => ((e i).1 + d, (e i).2))‖ =
    ‖coefficientRgSourceTupleReadout
      (fun E A => coefficientRgFirstStepSourceField w p (F := E) A k α x) e‖ := by
  classical
  let t := selectedPatchFourierCoord d
  let e' := movingSourceEdgeShift d ∘ e
  let E := coefficientRgSourceTupleSupport e
  let E' := coefficientRgSourceTupleSupport e'
  have hE : E' = E.map (movingSourceEdgeShift d).toEmbedding := by
    dsimp only [E, E', e', coefficientRgSourceTupleSupport]
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  let b := initialSourceShift d hE
  let A := initialSourceShiftField b
  let G (B : CoefficientRgFiniteSource E) := coefficientRgFirstStepSourceField w p B k α x
  let G' (B : CoefficientRgFiniteSource E') :=
    coefficientRgFirstStepSourceField w p B k α (fun i => x i + t)
  let S := Finset.univ.image (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i))
  let sign := initialEndpoint_transportSign (firstBulkFieldTranslation d) S
  let phase := sign * infraredFermiPhase p (fun i => (α i).1) (fun _ : Fin k => t)
  let f (i : Fin n) : E := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg : G' ∘ A = fun B => phase • G B := by
    funext B
    exact vacuumPlanar_unsignedSourceShift_field w d (hw d) p k α x hE B
  obtain ⟨P, r, hP⟩ := coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
    w a c ρ hρ hnorm p E' k α (fun i => x i + t)
  obtain ⟨P₀, r₀, hP₀⟩ :=
    coefficientRgFirstStepSourceField_analyticAt_of_markedNorm w a c ρ hρ hnorm p E k α x
  have hA (i : Fin n) : A (Pi.single (f i) 1) = Pi.single (b (f i)) 1 := by
    funext j
    change (Pi.single (f i) 1 : CoefficientRgFiniteSource E) (b.symm j) = _
    by_cases hj : j = b (f i)
    · subst j
      simp
    · have hnj : b.symm j ≠ f i := fun h => hj (b.symm_apply_eq.mp h)
      simp [Pi.single_eq_of_ne, hnj, hj]
  have ht := coefficientRgSourceTaylorReadout_eq_of_extension A Metric.isOpen_eball
    (Metric.mem_eball_self hP.r_pos) hP.analyticOnNhd.contDiffOn_of_completeSpace
    (Eventually.of_forall (fun B => congrFun hg.symm B)) f (fun i => b (f i)) hA
  change ‖coefficientRgSourceTaylorReadout G' (fun i => b (f i))‖ =
    ‖coefficientRgSourceTaylorReadout G f‖
  rw [← ht]
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_const_smul_apply' hP₀.analyticAt.contDiffAt]
  have hsign : ‖sign‖ = 1 := by
    have hh := congrArg norm (initialEndpoint_transportSign_sq (firstBulkFieldTranslation d) S)
    simp only [norm_mul, norm_one] at hh
    change ‖sign‖ * ‖sign‖ = 1 at hh
    nlinarith [norm_nonneg sign]
  have hphase : ‖phase‖ = 1 := by
    unfold phase
    rw [norm_mul, hsign, infraredFermiPhase_norm, one_mul]
  simp only [smul_apply, smul_eq_mul, norm_mul, hphase, one_mul]
  rfl

/-- The actual masked child of the correction preserves its norm for
the unsigned marked envelope and any ordinary jet carrier. -/
theorem vacuumPlanar_mixedInitialChild_norm_translate_of_unsignedSupport
    [LinearOrder FieldOccurrence] (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ) (hnorm : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    {n m : ℕ} (mask : (Fin n → JetLeg) → Prop) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (v : Fin m → CoefficientRgEdge) (t : Pt) :
    ‖sourceRGMixedInitialChild w V mask α (fun j => x j+t)
      (fun j => ((v j).1 + selectedPatchFourierCoord t,(v j).2))‖ =
      ‖sourceRGMixedInitialChild w V mask α x v‖ := by
  unfold sourceRGMixedInitialChild
  split_ifs
  · rw [V.translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  · have ht : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
      ext <;> simp [selectedPatchFourierCoord]
    simpa only [ht] using vacuumPlanar_sourceTupleReadout_norm_translate_of_unsignedSupport w hw a c ρ hρ
      hnorm O.shell.p n α x v (selectedPatchFourierCoord t)
  · rfl

end TiltedIsing.Impl.RG.Packet3

