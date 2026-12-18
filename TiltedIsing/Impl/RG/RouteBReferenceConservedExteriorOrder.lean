-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
public import TiltedIsing.Impl.Reference.PlaneDerivativeFactor
public import TiltedIsing.Impl.Reference.PlaneFourierReadout
public import TiltedIsing.Impl.Reference.PlaneRelabel
import Mathlib.Tactic.Ring

/-! # Exterior order of the sourced plane Fourier read -/

public section

open scoped BigOperators
open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem routedReadout_relabelExterior
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {r q f m : ℕ} {d src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+f))
    (pick : Fin q ⊕ (Fin q ⊕ Fin f) ≃ Σ v, Fin (d v))
    (χ ψ : Fin q → Bool) (dirs : ∀ v, Fin (d v) → List (Fin 2))
    (slot : Fin m → Σ v, Fin (src v))
    (U : ∀ v, VectorMeasure ((Fin (d v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    (μ : Fin f ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (p : Equiv.Perm (Fin f)) :
    planeRoutedReadoutTerm D g j (relabelledFamily A (Equiv.refl _) (Equiv.refl _) p)
      (relabelPick pick (Equiv.refl _) (Equiv.refl _) p) 0 χ ψ dirs slot U
      (μ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))) σ =
    planeRoutedReadoutTerm D g j A pick 0 χ ψ dirs slot U μ σ := by
  let A' := relabelledFamily A (Equiv.refl _) (Equiv.refl _) p
  let P := relabelPick pick (Equiv.refl _) (Equiv.refl _) p
  let e := Equiv.sumCongr p (Equiv.refl (Fin m))
  have hB : A'.blackVertex = A.blackVertex := funext (relabelledFamily_blackVertex A _ _ p)
  have hW : A'.whiteVertex = A.whiteVertex := funext (relabelledFamily_whiteVertex A _ _ p)
  have hC : retainedCharge (retainedVertex P slot) (μ ∘ e) =
      retainedCharge (retainedVertex pick slot) μ := by
    funext v
    unfold retainedCharge
    refine Fintype.sum_equiv e _ _ fun k => ?_
    rcases k with k | k <;> rfl
  have hM (mm : Fin q → ReferenceSamplingPlane) (v : Fin (r+1)) :
      planeLegMomentum P slot σ mm (μ ∘ e) v = planeLegMomentum pick slot σ mm μ v := by
    funext l
    rcases l with l | l
    · have hPick : P.symm ⟨v,l⟩ =
          (blockPerm (Equiv.refl _) (Equiv.refl _) p).symm (pick.symm ⟨v,l⟩) := rfl
      simp only [planeLegMomentum, hPick]
      rcases pick.symm ⟨v,l⟩ with k | k | k
      · rfl
      · rfl
      · change μ (.inl (p (p.symm k))) = μ (.inl k)
        rw [Equiv.apply_symm_apply]
    · rfl
  change planeRoutedReadoutTerm D g j A' P 0 χ ψ dirs slot U (μ ∘ e) σ = _
  unfold planeRoutedReadoutTerm
  simp only [hC, hM]
  generalize A'.blackVertex = b at hB ⊢
  generalize A'.whiteVertex = w at hW ⊢
  subst b w
  rfl

/-- Change only the exterior order of the selected occurrence. The incoming words,
fast orders, and inside-owner source orders are preserved. -/
@[expose] def routeB_relabelPlaneExterior
    {f m : ℕ} {β : Fin f → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) β)
    (p : Equiv.Perm (Fin f)) : SelectedPlaneShape (m := m) (β ∘ p) :=
  { s with
    pick := relabelPick s.pick (Equiv.refl _) (Equiv.refl _) p
    black := s.black
    white := s.white
    black_ordered := s.black_ordered
    white_ordered := s.white_ordered
    output := fun l => s.output (p l) }

private theorem family_relabelExterior
    {f m : ℕ} {β : Fin f → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) β)
    (p : Equiv.Perm (Fin f)) :
    selectedPlaneOccurrenceFamily (routeB_relabelPlaneExterior s p) =
      relabelledFamily (selectedPlaneOccurrenceFamily s) (Equiv.refl _) (Equiv.refl _) p := by
  let e := (slotEnum s.q f).symm.trans (s.pick.trans (jetKernelOneStepInputEnum s.fields))
  let p' := slotPerm (Equiv.refl (Fin s.q)) (Equiv.refl (Fin s.q)) p
  have h : p'.trans e =
      (slotEnum s.q f).symm.trans
        ((relabelPick s.pick (Equiv.refl _) (Equiv.refl _) p).trans
          (jetKernelOneStepInputEnum s.fields)) := by
    apply Equiv.ext
    intro i
    obtain ⟨k,rfl⟩ := (slotEnum s.q f).surjective i
    simp only [e, p', Equiv.trans_apply, slotPerm_slotEnum, Equiv.symm_apply_apply]
    rfl
  change firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily s.fields)
      ((slotEnum s.q f).symm.trans
        ((relabelPick s.pick (Equiv.refl _) (Equiv.refl _) p).trans
          (jetKernelOneStepInputEnum s.fields))) =
    firstTreeOccurrenceRelabel (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily s.fields) e) p'
  rw [← h]
  simp only [firstTreeOccurrenceRelabel, List.map_map, Equiv.trans_apply, Function.comp_def]
  rfl

/-- The tested Fourier read of one ordered plane occurrence, including its factorial. -/
@[expose] noncomputable def routeB_retainedExteriorRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {β : Fin f → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) β)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (k : Fin f ⊕ Fin m → ReferenceSamplingPlane) : ℂ :=
  (∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
    (k (.inl l)) (selectedPlaneDirections (β l))) *
  (selectedPlaneOccurrenceFactor s * ((selectedPlaneOccurrenceFamily s).wickSign *
    ∑ σ, planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily s) s.pick 0
      (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
      (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots
      (selectedPlaneVertexInput s B col) k σ))

/-- Simultaneous exterior permutation of the row and the tested tuple gives exactly the
retained permutation sign on the Fourier read, with all source slots fixed. -/
theorem routeB_retainedExterior_read_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f m : ℕ}
    {β : Fin f → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) β)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3) (μ : Fin f ⊕ Fin m → ReferenceSamplingPlane)
    (p : Equiv.Perm (Fin f)) :
    routeB_retainedExteriorRead D g j (routeB_relabelPlaneExterior s p) B col
      (μ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))) =
      (p.sign : ℂ) * routeB_retainedExteriorRead D g j s B col μ := by
  have hDeriv :
      (∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (μ (.inl (p l))) (selectedPlaneDirections (β (p l)))) =
      ∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
        (μ (.inl l)) (selectedPlaneDirections (β l)) :=
    Equiv.prod_comp p fun l => planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (μ (.inl l)) (selectedPlaneDirections (β l))
  change _ * (selectedPlaneOccurrenceFactor s *
    ((selectedPlaneOccurrenceFamily (routeB_relabelPlaneExterior s p)).wickSign * _)) = _
  simp only [routeB_retainedExteriorRead, family_relabelExterior]
  have hSign : (relabelledFamily (selectedPlaneOccurrenceFamily s) (Equiv.refl _) (Equiv.refl _) p).wickSign =
      (p.sign : ℂ) * (selectedPlaneOccurrenceFamily s).wickSign := by
    rw [relabelledFamily_wickSign]
    simp
  change (∏ l, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (μ (.inl (p l))) (selectedPlaneDirections (β (p l)))) * (selectedPlaneOccurrenceFactor s *
    ((relabelledFamily (selectedPlaneOccurrenceFamily s) (Equiv.refl _) (Equiv.refl _) p).wickSign *
      ∑ σ, planeRoutedReadoutTerm D g j
        (relabelledFamily (selectedPlaneOccurrenceFamily s) (Equiv.refl _) (Equiv.refl _) p)
        (relabelPick s.pick (Equiv.refl _) (Equiv.refl _) p) 0
        (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
        (fun v l => selectedPlaneDirections (s.legs v l)) s.sourceSlots
        (selectedPlaneVertexInput s B col) (μ ∘ Equiv.sumCongr p (Equiv.refl (Fin m))) σ)) = _
  simp_rw [routedReadout_relabelExterior]
  rw [hSign, hDeriv]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
