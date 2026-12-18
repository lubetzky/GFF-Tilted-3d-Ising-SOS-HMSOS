-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryMarkedContactLocal
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorRows
import TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts

/-! # The Dirac rows of the one-mark successor in the alternated action

The restored contact of `MarkedSuccessor.row` is a Dirac mass at each ordered local label with
zero derivatives.  Its contribution to `receiverAlt` is the signed sum of its weights at the
permuted colours; this is the analogue of `q9MarkedLoc`. -/

public section

open MeasureTheory Set
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The receiving label of a Dirac row at the ordered colours `l`, with zero jets. -/
@[expose] def diracRowTag (l : Fin 2 → Bool × Bool) : ReceiverLegs 2 :=
  fun k => (l k, JetMultiIndex.zero)

/-- The Dirac rows with weights `c` contribute the signed sum of the weights at the permuted
colours. -/
theorem diracRows_receiverAlt (D : AdaptedInfraredCutoffData)
    (c : (Fin 2 → Bool × Bool) → ℂ) (α : Fin 2 → Bool × Bool) (μ : Slots 2 1 → Plane) :
    ∑ l : Fin 2 → Bool × Bool, receiverAlt α μ (fun γ q =>
      if γ = diracRowTag l then
        receiverLeaf D (VectorMeasure.dirac 0 (c l)) (selectedPlaneDirections ∘ γ) q else 0) =
      ∑ π : Equiv.Perm (Fin 2), (π.sign : ℂ) * c (α ∘ π) := by
  classical
  unfold receiverAlt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← Finset.mul_sum]
  refine congrArg ((π.sign : ℂ) * ·) ?_
  have hsw : ∀ l : Fin 2 → Bool × Bool, ∑ γ : ReceiverLegs 2,
      (if (fun k => (γ k).1) = α ∘ π then (1 : ℂ) else 0) *
        (if γ = diracRowTag l then
          receiverLeaf D (VectorMeasure.dirac 0 (c l)) (selectedPlaneDirections ∘ γ)
            (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin 1))) else 0) =
      if l = α ∘ π then c l else 0 := by
    intro l
    rw [Finset.sum_eq_single (diracRowTag l)]
    · by_cases hl : l = α ∘ π
      · have h : (fun k => (diracRowTag l k).1) = α ∘ π := hl
        rw [if_pos h, if_pos rfl, if_pos hl, one_mul]
        exact receiverLeaf_dirac_of_zeroDirections D _ _ (fun k => by
          simp [diracRowTag, selectedPlaneDirections, JetMultiIndex.zero]) _
      · have h : ¬ (fun k => (diracRowTag l k).1) = α ∘ π := hl
        simp [h, hl]
    · intro γ _ hγ
      simp [hγ]
    · simp
  simp only [hsw, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The restored contact amplitudes of a one-mark plane cut with arbitrary Taylor directions,
summed against the colour alternation, depend on the directions only through their total order. -/
theorem marked_contactAmplitude_alternation_eq_local
    {dirs : Fin 2 → List (Fin 2)} (t : NativePositionTrim 2 1 dirs) (c : Fin 2 → Bool × Bool)
    (ζ : ℂ) (U : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) (α : Fin 2 → Bool × Bool) :
    ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
      nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP c ζ U (α ∘ σ) =
      ζ⁻¹ * ((if ordinaryJetOrder dirs = 0 then U Set.univ else 0) *
        ∑ σ : Equiv.Perm (Fin 2), if c = α ∘ σ then (σ.sign : ℂ) else 0) := by
  classical
  have hamp (lab : Fin 2 → Bool × Bool) :
      nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP c ζ U lab =
        if ordinaryJetOrder dirs = 0 then
          ζ⁻¹ * (nativePositionQuadraticContactSign c lab (fun _ => []) (fun _ => []) *
            U Set.univ) else 0 :=
    nativePositionContactAmplitude_marked_plane t _ ζ U lab
  by_cases ho : ordinaryJetOrder dirs = 0
  · simp only [hamp, ho, if_true]
    have h := nativePositionQuadraticContactSign_sum c α
    have e : ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) * (ζ⁻¹ * (nativePositionQuadraticContactSign c
        (α ∘ σ) (fun _ => []) (fun _ => []) * U Set.univ)) =
        ζ⁻¹ * U Set.univ * ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
          nativePositionQuadraticContactSign c (α ∘ σ) (fun _ => []) (fun _ => []) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e]
    have h2 : ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
        nativePositionQuadraticContactSign c (α ∘ σ) (fun _ => []) (fun _ => []) =
        ∑ σ : Equiv.Perm (Fin 2), if c = α ∘ σ then (σ.sign : ℂ) else 0 := by
      rw [← h]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_eq_single (α ∘ σ)]
      · simp [mul_comm]
      · intro lab _ hl
        simp [Ne.symm hl, hl]
      · simp
    rw [h2]
    ring
  · simp [hamp, ho]

/-- The contact amplitudes at a cut of arbitrary field degree: non-zero only at degree two. -/
theorem marked_contactAmplitude_alternation_degree
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (t : NativePositionTrim f 1 dirs) (c : Fin f → Bool × Bool)
    (ζ : ℂ) (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) (α : Fin 2 → Bool × Bool) :
    ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) *
      nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP c ζ U (α ∘ σ) =
      if h : f = 2 then ζ⁻¹ * ((if ordinaryJetOrder dirs = 0 then U Set.univ else 0) *
        ∑ σ : Equiv.Perm (Fin 2), if (c ∘ Fin.cast h.symm) = α ∘ σ then (σ.sign : ℂ) else 0)
      else 0 := by
  classical
  by_cases h : f = 2
  · subst h
    rw [dif_pos rfl]
    exact marked_contactAmplitude_alternation_eq_local t c ζ U α
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have : nativePositionContactAmplitude (m := 1) t nativePositionTrimGeometryP c ζ U (α ∘ σ) = 0 := by
      unfold nativePositionContactAmplitude
      have hd : ¬ f = nativePositionLocalWordLabels.degree 1 (α ∘ σ) := fun e => h (e.trans rfl)
      simp only [dif_neg hd]
    rw [this, mul_zero]

/-- The Dirac weight `∑' p, a p l` of each label, read through the alternation, is the sum over
cuts of the cut's alternated contact, as soon as each label's contacts are summable over the cuts. -/
theorem diracWeights_alternated_eq_of_hasSum {ι : Type*}
    (a : ι → (Fin 2 → Bool × Bool) → ℂ) (hs : ∀ l, Summable fun p => a p l)
    (α : Fin 2 → Bool × Bool) {v : ℂ}
    (hv : HasSum (fun p => ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) * a p (α ∘ σ)) v) :
    ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) * ∑' p, a p (α ∘ σ) = v := by
  have h : HasSum (fun p => ∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) * a p (α ∘ σ))
      (∑ σ : Equiv.Perm (Fin 2), (σ.sign : ℂ) * ∑' p, a p (α ∘ σ)) :=
    hasSum_sum fun σ _ => (hs (α ∘ σ)).hasSum.mul_left _
  exact h.unique hv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
