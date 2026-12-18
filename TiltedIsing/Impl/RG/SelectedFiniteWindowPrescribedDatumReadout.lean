-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryFourier
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPlaneRouting
public import TiltedIsing.Impl.Reference.PlaneDatumReadout
import Mathlib.Tactic

/-! # Signed datum readout at the prescribed shell ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

variable {r q n : ℕ} {f : Fin (r + 1) → ℕ}

/-- The lattice routed integral, summed over the flavours of the lines, with the leaves restricted to
the plane colours of the blocks, is up to the explicit constants the plane routed readout term of the
matching, with the derivative factors of the retained legs. -/
theorem latticeRoutedSum_eq_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2) (hd : ∀ v, (A.words v).length = d v + 2)
    (σ : Equiv.Perm (Fin q)) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hblk : ∀ i : Fin q, (col (pick (.inl i)).1 (pick (.inl i)).2).2 = false)
    (hwht : ∀ i : Fin q, (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).2 = true)
    (hretc : ∀ a, col (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, (col (pick (.inl (σ e))).1 (pick (.inl (σ e))).2).1 =
      (col (pick (.inr (.inl e))).1 (pick (.inr (.inl e))).2).1)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hneutral : ∀ w : Fin q → Fin 2,
      (∀ v x, planeColourOfLabel D
        (routedSlotLabels σ w α (slotEnum q (n + 1) (pick.symm ⟨v, x⟩))) = col v x) →
      ∀ v, ∑ i, referenceFlavorCharge (routedSlotLabels σ w α ((A.words v).get i)) = 0) :
    ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
          Fintype.card {v : Fin (r + 1) // v ≠ A.owner (Fin.natAdd (q + q) 0)}) *
        ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q)) *
      ∑ w : Fin q → Fin 2, packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v) (fun x => β (Fin.cast (hf v) x))
          (fun x => ℓ (Fin.cast (hf v) x))) (fun _ _ => True)) =
      jetKernelOneStepDatumNormalization A *
        ((∏ a : Fin (n + 1), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
          planeRoutedReadoutTermAtRatio (src := fun _ => 0) D (z j) j A pick (A.owner (Fin.natAdd (q + q) 0))
            (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
            (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs (noSource r) U
            (planeRetainedMomenta α u) σ) := by
  set w0 : Fin q → Fin 2 :=
    fun e => flavourOfChirality D (col (pick (.inl (σ e))).1 (pick (.inl (σ e))).2).1 with hw0
  have hind := colourMatch_iff D pick σ α col hblk hwht hretc hm
  rw [Finset.mul_sum, Finset.sum_eq_single w0]
  · have hI := (hind w0).2 rfl
    have hcongr : packet7C3NativeWickRoutedIntegral D z j A σ w0 α u d hd
        (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v) (fun x => β (Fin.cast (hf v) x))
          (fun x => ℓ (Fin.cast (hf v) x))) (fun _ _ => True) =
        packet7C3NativeWickRoutedIntegral D z j A σ w0 α u d hd
        (fun v β ℓ => planeLatticeLeaf D (U v) (dirs v) (fun x => β (Fin.cast (hf v) x))
          (fun x => ℓ (Fin.cast (hf v) x))) (fun _ _ => True) := by
      refine nativeWickRoutedIntegral_congr D z j A σ w0 α u d hd _ _ _ fun v ℓ => ?_
      unfold planeColourLeaf
      rw [if_pos]
      intro x
      beta_reduce
      rw [slotLabels_eq A pick hwords d hf hd σ w0 α v x]
      exact hI v x
    rw [hcongr]
    exact latticeRouted_mul_eq_atRatio D z j A pick hwords hret d hf hd σ w0 α u
      (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
      (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) hc hm
      (fun e => (decide_chirality_flavourOfChirality D _).symm) hcons (hneutral w0 hI) U dirs
  · intro w _ hw
    have hnot : ¬ (∀ v x, planeColourOfLabel D
        (routedSlotLabels σ w α (slotEnum q (n + 1) (pick.symm ⟨v, x⟩))) = col v x) :=
      fun h => hw ((hind w).1 h)
    push Not at hnot
    obtain ⟨v₀, x₀, hx₀⟩ := hnot
    rw [nativeWickRoutedIntegral_eq_zero D z j A σ w α u d hd _ v₀, mul_zero]
    intro ℓ
    unfold planeColourLeaf
    rw [if_neg]
    intro h
    apply hx₀
    have := h x₀
    beta_reduce at this
    rwa [slotLabels_eq A pick hwords d hf hd σ w α v₀ x₀] at this
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The routed plane readout is the sum over matchings and line flavours
of the lattice integrals at the same prescribed ratio. -/
theorem planeRoutedReadout_eq_latticeRouted_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2)
    (hd : ∀ v, ((exchangedFamily A).words v).length = d v + 2)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hblk : ∀ i : Fin q, (col (pick (.inl i)).1 (pick (.inl i)).2).2 = true)
    (hwht : ∀ i : Fin q, (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).2 = false)
    (hretc : ∀ a, col (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a))
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hflav : ∀ v, PlaneFlavourNeutral D (col v)) (factor R : ℂ)
    (hread : R = factor * ((exchangedFamily A).wickSign *
      ∑ σ, planeRoutedReadoutTermAtRatio (src := fun _ => 0) D (z j) j (exchangedFamily A)
        (exchangedPick pick) (A.owner (Fin.natAdd (q + q) 0))
        (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1)
        (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1) dirs (noSource r) U
        (planeRetainedMomenta α u) σ)) :
    jetKernelOneStepDatumNormalization (exchangedFamily A) *
        ((∏ a : Fin (n + 1), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) * R) =
      factor * (exchangedFamily A).wickSign *
        (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
            Fintype.card {v : Fin (r + 1) // v ≠ A.owner (Fin.natAdd (q + q) 0)}) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
        ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
          packet7C3NativeWickRoutedIntegral D z j (exchangedFamily A) σ w α u d hd
            (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v)
              (fun x => β (Fin.cast (hf v) x)) (fun x => ℓ (Fin.cast (hf v) x)))
            (fun _ _ => True)) := by
  have hs := planeHalf_pos D
  have hwords' := exchanged_words A pick hwords
  have hret' : ∀ a, ((exchangedPick pick) (.inr (.inr a))).1 =
      (exchangedFamily A).owner (Fin.natAdd (q + q) a) := by
    intro a
    rw [exchangedPick_inr_inr, exchangedFamily_owner_retained]
    exact hret a
  have hroot : (exchangedFamily A).owner (Fin.natAdd (q + q) 0) =
      A.owner (Fin.natAdd (q + q) 0) := exchangedFamily_owner_retained A 0
  rw [hread]
  have hper : ∀ σ : Equiv.Perm (Fin q),
      ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
            Fintype.card {v : Fin (r + 1) // v ≠ A.owner (Fin.natAdd (q + q) 0)}) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q)) *
        ∑ w : Fin q → Fin 2, packet7C3NativeWickRoutedIntegral D z j (exchangedFamily A) σ w α u d hd
          (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v)
            (fun x => β (Fin.cast (hf v) x)) (fun x => ℓ (Fin.cast (hf v) x)))
          (fun _ _ => True)) =
      jetKernelOneStepDatumNormalization (exchangedFamily A) *
        ((∏ a : Fin (n + 1), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
          planeRoutedReadoutTermAtRatio D (z j) j (exchangedFamily A) (exchangedPick pick)
            (A.owner (Fin.natAdd (q + q) 0))
            (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1)
            (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1) dirs (noSource r) U
            (planeRetainedMomenta α u) σ) := by
    intro σ
    by_cases hc : (diracWickContractionGraph (exchangedFamily A).blackVertex
        (exchangedFamily A).whiteVertex σ).reachableSetoid = ⊤
    · by_cases hm : ∀ e, (col (pick (.inr (.inl (σ e)))).1 (pick (.inr (.inl (σ e)))).2).1 =
          (col (pick (.inl e)).1 (pick (.inl e)).2).1
      · have h := latticeRoutedSum_eq_atRatio D z j (exchangedFamily A) (exchangedPick pick)
          hwords' hret' d hf hd σ α u U dirs col (fun i => hwht i) (fun i => hblk i)
          (fun a => hretc a) hc hm hcons
          (fun w hmatch v => hneutral_of_planeFlavourNeutral D (exchangedFamily A)
            (exchangedPick pick) hwords' σ w α col hflav hmatch v)
        rw [hroot] at h
        exact h
      · have h0 := latticeRoutedSum_eq_zero_of_unmatched D z j (exchangedFamily A)
          (exchangedPick pick) hwords' d hf hd σ α u U dirs col hm
        have h1 : planeRoutedReadoutTermAtRatio D (z j) j (exchangedFamily A) (exchangedPick pick)
            (A.owner (Fin.natAdd (q + q) 0))
            (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1)
            (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1) dirs (noSource r) U
            (planeRetainedMomenta α u) σ = 0 := by
          unfold planeRoutedReadoutTermAtRatio
          rw [dite_eq_left hc, dite_eq_right]
          exact hm
        rw [h0, h1]
        simp
    · have h0 : ∀ w : Fin q → Fin 2, packet7C3NativeWickRoutedIntegral D z j (exchangedFamily A) σ w
          α u d hd (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v)
            (fun x => β (Fin.cast (hf v) x)) (fun x => ℓ (Fin.cast (hf v) x)))
          (fun _ _ => True) = 0 := by
        intro w
        unfold packet7C3NativeWickRoutedIntegral
        rw [dite_eq_right hc]
      have h1 : planeRoutedReadoutTermAtRatio D (z j) j (exchangedFamily A) (exchangedPick pick)
          (A.owner (Fin.natAdd (q + q) 0))
          (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1)
          (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1) dirs (noSource r) U
          (planeRetainedMomenta α u) σ = 0 := by
        unfold planeRoutedReadoutTermAtRatio
        rw [dite_eq_right hc]
      simp only [h0, h1, Finset.sum_const_zero, mul_zero]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Equiv.Perm (Fin q))) = Finset.univ)
    fun σ _ => hper σ
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linear_combination (-(factor * (exchangedFamily A).wickSign)) * hsum

end TiltedIsing.Impl.Reference.Packet7R1
