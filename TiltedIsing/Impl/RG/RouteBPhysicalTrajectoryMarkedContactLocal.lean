-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOccurrenceLocalCut

/-! # The restored contact of a marked cut is its signed local colour sum -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Signed local colour sum of the quadratic contact sign. -/
theorem nativePositionQuadraticContactSign_sum (raw α : Fin 2 → Bool × Bool) :
  ∑ lab : Fin 2 → Bool × Bool, nativePositionQuadraticContactSign raw lab (fun _ => []) (fun _ => []) *
    (∑ σ : Equiv.Perm (Fin 2), if lab = α ∘ σ then (Equiv.Perm.sign σ : ℂ) else 0) =
  ∑ σ : Equiv.Perm (Fin 2), if raw = α ∘ σ then (Equiv.Perm.sign σ : ℂ) else 0 := by
  classical
  have hP : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hS (c : Fin 2 → Bool × Bool) : ∑ σ : Equiv.Perm (Fin 2),
      (if c = α ∘ σ then (Equiv.Perm.sign σ : ℂ) else 0) =
      (if c = α then 1 else 0) - (if c = α ∘ Equiv.swap 0 1 then 1 else 0) := by
    rw [hP, Finset.sum_pair (by decide)]
    simp [sub_eq_add_neg]
    split_ifs <;> simp
  simp only [hS]
  set sw : (Fin 2 → Bool × Bool) → (Fin 2 → Bool × Bool) := fun c => c ∘ Equiv.swap 0 1 with hsw
  set S : (Fin 2 → Bool × Bool) → ℂ := fun c => (if c = α then 1 else 0) - (if c = α ∘ Equiv.swap 0 1 then 1 else 0) with hSdef
  have key (lab : Fin 2 → Bool × Bool) : nativePositionQuadraticContactSign raw lab (fun _ => []) (fun _ => []) =
      if (nativePositionLocalColorIndex (lab 1) < nativePositionLocalColorIndex (lab 0) ∨ lab 0 = lab 1) then 0
      else if raw = lab then 1 else if sw raw = lab then -1 else 0 := by
    unfold nativePositionQuadraticContactSign
    simp only [hsw, ne_eq, not_true_eq_false, and_true, true_and, and_self, List.nil_eq, ite_true]
    simp only [false_or]
    rfl
  simp only [key, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hr : raw = ![raw 0, raw 1] := by funext i; fin_cases i <;> rfl
  have ha : α = ![α 0, α 1] := by funext i; fin_cases i <;> rfl
  generalize raw 0 = r0 at hr
  generalize raw 1 = r1 at hr
  generalize α 0 = a0 at ha
  generalize α 1 = a1 at ha
  subst hr ha
  rcases r0 with ⟨_|_, _|_⟩ <;> rcases r1 with ⟨_|_, _|_⟩ <;> rcases a0 with ⟨_|_, _|_⟩ <;>
    rcases a1 with ⟨_|_, _|_⟩ <;> simp [hsw, nativePositionLocalColorIndex, funext_iff, Fin.forall_fin_two, Equiv.swap_apply_def]

/-- The one-mark contact amplitude on the plane geometry. -/
theorem nativePositionContactAmplitude_marked_plane {dirs : Fin 2 → List (Fin 2)} (t : NativePositionTrim 2 1 dirs)
    (β : Fin 2 → Bool × Bool) (ζ : ℂ) (U : MeasureTheory.VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (lab : NativePositionLocalLabel 1) :
    nativePositionContactAmplitude t nativePositionTrimGeometryP β ζ U lab =
      if ordinaryJetOrder dirs = 0 then
        ζ⁻¹ * (nativePositionQuadraticContactSign β lab (fun _ => []) (fun _ => []) * U Set.univ)
      else 0 := by
  classical
  cases t with
  | keep hk => 
    have : ordinaryJetOrder dirs ≠ 0 := by omega
    simp [nativePositionContactAmplitude, NativePositionTrim.contactAmplitudes, this]
  | quadratic _ hm _ => omega
  | slope _ hm _ => omega
  | quartic _ hm _ => omega
  | marked hf hm ho =>
    simp [nativePositionContactAmplitude, NativePositionTrim.contactAmplitudes, ho, nativePositionTrimFirstContact, nativePositionTrimGeometryP]
    have hdeg : nativePositionLocalWordLabels.degree 1 lab = 2 := rfl
    rw [dif_pos hdeg.symm]
    rfl

/-- The restored contact amplitudes of a one-mark cut, summed against the
colour alternation of every ordered local label, equal the divisor times the
signed local colour sum of the cut. -/
theorem marked_contactAmplitude_sum_eq_local
    (β : ReceiverLegs 2) (t : NativePositionTrim 2 1 (selectedPlaneDirections ∘ β))
    (ζ : ℂ) (U : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) (α : Fin 2 → Bool × Bool) :
    ∑ lab : Fin 2 → Bool × Bool,
      nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP (fun k => (β k).1) ζ U
        lab *
        (∑ σ : Equiv.Perm (Fin 2), if lab = α ∘ σ then (Equiv.Perm.sign σ : ℂ) else 0) =
      ζ⁻¹ * ((if ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 then U Set.univ else 0) *
        ∑ σ : Equiv.Perm (Fin 2), if (fun k => (β k).1) = α ∘ σ
          then (Equiv.Perm.sign σ : ℂ) else 0) := by
  classical
  have hamp (lab : Fin 2 → Bool × Bool) :
      nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP (fun k => (β k).1) ζ U lab =
        if ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 then
          ζ⁻¹ * (nativePositionQuadraticContactSign (fun k => (β k).1) lab (fun _ => []) (fun _ => []) *
            U Set.univ) else 0 :=
    nativePositionContactAmplitude_marked_plane t _ ζ U lab
  simp only [hamp]
  by_cases ho : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0
  · simp only [ho, if_true]
    have h := nativePositionQuadraticContactSign_sum (fun k => (β k).1) α
    calc _ = ζ⁻¹ * U Set.univ * ∑ lab : Fin 2 → Bool × Bool,
          nativePositionQuadraticContactSign (fun k => (β k).1) lab (fun _ => []) (fun _ => []) *
            (∑ σ : Equiv.Perm (Fin 2), if lab = α ∘ σ then (Equiv.Perm.sign σ : ℂ) else 0) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun lab _ => by ring
      _ = _ := by rw [h]; ring
  · simp [ho]

/-- Local part of the exterior sum for one source at a degree-two cut. -/
theorem receiverAlt_localMarked
    (D : AdaptedInfraredCutoffData) (β : ReceiverLegs 2) (U : VM 2 1)
    (α : Fin 2 → Bool × Bool) (μ : Slots 2 1 → Plane) :
    receiverAlt α μ (fun γ q => if γ = β then
      receiverLocal D (selectedPlaneDirections ∘ β) U q else 0) =
      (if ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 then U Set.univ else 0) *
        ∑ σ : Equiv.Perm (Fin 2), if (fun k => (β k).1) = α ∘ σ
          then (Equiv.Perm.sign σ : ℂ) else 0 := by
  classical
  unfold receiverAlt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single β]
  · simp only [ite_true, receiverLocal, true_and]
    by_cases he : (fun k => (β k).1) = α ∘ σ <;> simp [he, mul_comm]
  · intro γ _ hγ
    simp [hγ]
  · simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
