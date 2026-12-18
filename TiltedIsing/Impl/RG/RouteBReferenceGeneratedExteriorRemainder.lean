-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceTaylorRead
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Exterior Taylor remainder of the actual generated ordinary table -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Sum the signed Fourier remainder over the actual generated ordinary
rows at one field degree. The receiving exterior permutation and leg
test are finite and preserve the signed countable sum. -/
theorem packet9RouteB_generatedOrdinary_hasSum_exteriorRemainder
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : SelectedPlaneWords)
    (κ a : ℝ) (hκ : 0 < κ) (ha : 0 < a)
    (v : ∀ q : SectorWord 0, VM q.1 0) {f : ℕ} (hf : 0 < f)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane) :
    let I := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
    let p (x : I) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
    let row (x : I) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
    let R := ((2 : ℝ)^j)⁻¹
    let word (β : ReceiverLegs f) : SectorWord 0 := ⟨f,β,Fin.elim0⟩
    let idx := Σ β : ReceiverLegs f, p ⁻¹' {word β}
    let coeff (x : idx) : VM f 0 :=
      cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.2.property) (row x.2.val)
    let read (β : ReceiverLegs f) (A : VM f 0) (q : Slots f 0 → Plane) :=
      receiverLeaf D A (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) A q
    nativeJetPlaneFamilyMass (fun x => (p x).1) κ a R R
      (fun x => selectedPlaneDirections ∘ (p x).2.1) row < ⊤ →
    (∀ q E, MeasurableSet E → HasSum (fun x : p ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (row x.val)) E) (v q E)) →
    HasSum (fun x : idx => receiverAlt α μ (fun β q => if β = x.1 then read β (coeff x) q else 0))
      (receiverAlt α μ (fun β => read β (v (word β)))) := by
  classical
  intro I p row R word idx coeff read hMass hSet
  let e (π : Equiv.Perm (Fin f)) := Equiv.sumCongr π (Equiv.refl (Fin 0))
  let test (π : Equiv.Perm (Fin f)) (β : ReceiverLegs f) :=
    (if (fun k => (β k).1) = α ∘ π then (1 : ℂ) else 0)
  have hRead (π : Equiv.Perm (Fin f)) (β : ReceiverLegs f) :
      HasSum (fun x : p ⁻¹' {word β} => test π β * read β (coeff ⟨β,x⟩) (μ ∘ e π))
        (test π β * read β (v (word β)) (μ ∘ e π)) :=
    (packet9RouteB_generatedOrdinaryFibre_hasSum_remainder D g j U κ a hκ ha
      v (word β) hf (μ ∘ e π) hMass (hSet (word β))).mul_left _
  have hXi (π : Equiv.Perm (Fin f)) :
      HasSum (fun x : idx => test π x.1 * read x.1 (coeff x) (μ ∘ e π))
        (∑ β : ReceiverLegs f, test π β * read β (v (word β)) (μ ∘ e π)) := by
    let value (x : idx) := test π x.1 * read x.1 (coeff x) (μ ∘ e π)
    have hNorm : Summable (fun x : idx => ‖value x‖) :=
      (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun β => (hRead π β).summable.norm, (hasSum_fintype _).summable⟩
    have hSum := hNorm.of_norm.hasSum
    have hValue := (hSum.sigma (hRead π)).tsum_eq
    rw [tsum_fintype] at hValue
    rw [hValue]
    exact hSum
  have hFinal := hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin f))))
    (fun π _ => (hXi π).mul_left (π.sign : ℂ))
  refine hFinal.congr_fun ?_
  intro x
  unfold receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  rw [Finset.sum_eq_single x.1]
  · simp [test, e]
  · intro β _ h
    simp [h]
  · simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
