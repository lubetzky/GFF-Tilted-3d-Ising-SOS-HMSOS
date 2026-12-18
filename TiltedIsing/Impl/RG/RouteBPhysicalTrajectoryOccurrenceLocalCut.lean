-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOccurrenceLocal
public import TiltedIsing.Impl.RG.RouteBSelectedMarkedCutPermutation
import TiltedIsing.Impl.Reference.PlaneTransfer
import TiltedIsing.Impl.Reference.PlaneMassMoments
import TiltedIsing.Impl.Reference.PlaneUntrimmedWick
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Set PlaneContract

/-- At positive source degree, the local part of the exterior sum over a cut's
ordered occurrence fibre agrees with the local part of the cut. -/
theorem routeB_markedOccurrence_local_eq_cut_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (he : ∀ i, Even (f i)) (hf : ∀ i, 0 < f i)
        (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
        (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
        (keep : Fin (m + 1) ≃ Σ i, Fin (src i))
        (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
        (U : SelectedPlaneWords) (col : Fin (m + 1) → Fin 3)
        (α : Fin K.degree → Bool × Bool) (μ : Slots K.degree (m + 1) → Plane),
      let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ legs i
      let V (i : Fin (r+1)) := U (f i) (src i) (legs i) (fun l => col (keep.symm ⟨i,l⟩))
      let pin : Slots K.degree (m + 1) := .inl ⟨0,K.degree_pos⟩
      let β (l : Fin K.degree) := let a := K.pick (.inr (.inr l)); legs a.1 a.2
      let d := finiteWindowRetainedShape he hf legs K keep hkeep
      let A := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep V
        (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹
      (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V k).variation) < ⊤) →
      (∑ π : Equiv.Perm (Fin K.degree), receiverAlt α μ
        (fun γ q => if γ = β ∘ π then receiverLocal D (selectedPlaneDirections ∘ γ)
          (selectedPlaneOccurrenceRow (d π) D g j U col pin) q else 0)) =
      receiverAlt α μ (fun γ q => if γ = β then
        receiverLocal D (selectedPlaneDirections ∘ β) A q else 0) := by
  obtain ⟨_,κ₀,_,hκ₀,hInt⟩ := selectedPositionPlaneHistory_integrable P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ hκ hCap D R hz r m f src he hf legs K keep hkeep U col α μ
    dirs V pin β d A hV
  let hSlots (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin (src k)) := ⟨.inl ⟨0,hf k⟩⟩
  let hFin (k : Fin (r+1)) : IsFiniteMeasure (V k).variation := by
    let := hSlots k
    exact ⟨variation_univ_lt_top_of_scaledSteinerMass κ R hκ (V k) (hV k)⟩
  let : ∀ k, IsFiniteMeasure (V k).variation := hFin
  let χ (i : Fin K.pairs) := (legs (K.pick (.inl i)).1 (K.pick (.inl i)).2).1.1
  let ψ (i : Fin K.pairs) := (legs (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1.1
  have hDirs k l : (dirs k l).length ≤ 2 := selectedPlaneDirections_length_le_two _
  have hRead (π : Equiv.Perm (Fin K.degree)) :=
    routeB_markedOccurrence_eq_reanchored_cut D g j hz he hf legs K keep hkeep U col π hFin
  have hEq (π : Equiv.Perm (Fin K.degree)) : selectedPlaneOccurrenceRow (d π) D g j U col pin =
      (((K.degree.factorial : ℝ)⁻¹) * (Equiv.Perm.sign π : ℝ)) •
        A.map (fun x => referenceUV_reanchor pin (x ∘ Equiv.sumCongr π (Equiv.refl (Fin (m + 1))))) := by
    apply hRead π
    · intro H
      simpa only [one_mul] using hInt i g j hz κ hκ hCap K.occurrences K.pick
        (funext K.pick_black_vertex).symm (funext K.pick_white_vertex).symm
        H 0 χ ψ dirs hDirs hSlots keep pin V 1 hV
    · intro H
      let G := selectedPlaneOccurrenceFamily (d π)
      have hG : G = relabelledFamily K.occurrences (finiteWindowRetainedCutPerms K).1
          (finiteWindowRetainedCutPerms K).2 π := finiteWindowRetainedShape_family_eq ..
      have hb : G.blackVertex = fun k => ((d π).pick (.inl k)).1 := by
        funext k
        rw [hG]
        exact (relabelledFamily_blackVertex K.occurrences _ _ π k).trans
          (K.pick_black_vertex _).symm
      have hw : G.whiteVertex = fun k => ((d π).pick (.inr (.inl k))).1 := by
        funext k
        rw [hG]
        exact (relabelledFamily_whiteVertex K.occurrences _ _ π k).trans
          (K.pick_white_vertex _).symm
      have hSorted := hInt i g j hz κ hκ hCap
        (r := r) (q := K.pairs) (t := K.degree) (m := m + 1) (f := f) (src := src)
        G (d π).pick hb hw H 0
        (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π))
        dirs hDirs hSlots keep pin V 1 hV
      simp only [one_mul] at hSorted
      exact hSorted
  let : IsFiniteMeasure A.variation := complexMeasure_isFiniteMeasure_variation A
  rw [← routeB_markedCutLocal_signedOccurrenceAverage D pin α β μ A]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hEq π]
  congr 1
  funext γ q
  by_cases hγ : γ = β ∘ π
  · subst γ
    rfl
  · simp only [ite_eq_right hγ]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
