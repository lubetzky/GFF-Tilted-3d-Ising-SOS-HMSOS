-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRoutedLattice
import Mathlib.Tactic

/-! # The sum over the line flavours collapses on the colours of the plane blocks

Step (b4-leaf) of the plane readout.  The lattice routed integral sums over the flavours `w` of
the lines.  If the leaf of a vertex vanishes unless the jet labels of its slots have the plane
colours of the incoming plane block, then exactly one flavour assignment `w` contributes, and it
is the one determined by the chiralities of the plane block.  The collapsed sum is the plane routed
readout term of the matching. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The lattice routed integral depends on its leaves only through their values on the labels of
the slots. -/
theorem nativeWickRoutedIntegral_congr (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n+1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin (n+1) → Fin 4) (u : Fin (n+1) → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (F₁ F₂ : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (h : ∀ v ℓ, F₁ v (Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α ∘
        fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) ℓ =
      F₂ v (Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α ∘
        fun i => A.routedSlotsEquiv d hd ⟨v, i⟩) ℓ) :
    packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F₁ mask =
      packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F₂ mask := by
  unfold packet7C3NativeWickRoutedIntegral
  simp only [h]

/-- The lattice routed integral vanishes if the leaf of one vertex vanishes on the labels of the
slots. -/
theorem nativeWickRoutedIntegral_eq_zero (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n+1)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin (n+1) → Fin 4) (u : Fin (n+1) → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (F : (v : Fin r) → (Fin (d v + 2) → Fin 4) → (Fin (d v + 2) → ℝ × ℝ) → ℂ)
    (v₀ : Fin r)
    (h : ∀ ℓ, F v₀ (Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α ∘
        fun i => A.routedSlotsEquiv d hd ⟨v₀, i⟩) ℓ = 0) :
    packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd F (fun _ _ => True) = 0 := by
  unfold packet7C3NativeWickRoutedIntegral
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · rw [dite_eq_left hc]
    dsimp only
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine integral_eq_zero_of_ae (ae_of_all _ fun k => ?_)
    dsimp only [Pi.zero_apply]
    split_ifs with hcons
    · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v₀) (by simpa using h _))
    · rfl
  · rw [dite_eq_right hc]

theorem decide_chirality_oriented (D : AdaptedInfraredCutoffData) (ω : Fin 2) :
    decide (packet7C3Chirality (referenceLatticeOrientedFlavor D ω) = 1) =
      decide (referenceLatticeOrientedFlavor D ω = 0) := by
  unfold packet7C3Chirality
  by_cases h : referenceLatticeOrientedFlavor D ω = 0 <;> simp [h]

/-- The flavour of the line whose chirality is `b`. -/
@[expose] noncomputable def flavourOfChirality (D : AdaptedInfraredCutoffData) (b : Bool) : Fin 2 :=
  referenceLatticeOrientedFlavor D (if b then 0 else 1)

theorem decide_chirality_flavourOfChirality (D : AdaptedInfraredCutoffData) (b : Bool) :
    decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (flavourOfChirality D b)) = 1) =
      b := by
  rw [decide_chirality_oriented, flavourOfChirality, referenceLatticeOrientedFlavor_involutive]
  cases b <;> simp

theorem flavour_eq_of_chirality (D : AdaptedInfraredCutoffData) {ω ω' : Fin 2}
    (h : decide (packet7C3Chirality (referenceLatticeOrientedFlavor D ω) = 1) =
      decide (packet7C3Chirality (referenceLatticeOrientedFlavor D ω') = 1)) : ω = ω' := by
  rw [decide_chirality_oriented, decide_chirality_oriented] at h
  have h2 : referenceLatticeOrientedFlavor D ω = referenceLatticeOrientedFlavor D ω' := by
    by_cases h0 : referenceLatticeOrientedFlavor D ω = 0
    · have : referenceLatticeOrientedFlavor D ω' = 0 := by simpa [h0] using h.symm
      rw [h0, this]
    · have h1 : referenceLatticeOrientedFlavor D ω' ≠ 0 := by
        intro h0'
        apply h0
        simpa [h0'] using h
      omega
  have := congrArg (referenceLatticeOrientedFlavor D) h2
  rwa [referenceLatticeOrientedFlavor_involutive, referenceLatticeOrientedFlavor_involutive] at this

section

variable {r q n : ℕ} {f : Fin (r + 1) → ℕ}

/-- The plane leaf symbol of a block, restricted to the lattice labels whose plane colours are
those of the block. -/
@[expose] noncomputable def planeColourLeaf (D : AdaptedInfraredCutoffData) {v : Fin (r + 1)}
    (col : Fin (f v) → Bool × Bool)
    (U : VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ) (dirs : Fin (f v) → List (Fin 2))
    (β : Fin (f v) → Fin 4) (ℓ : Fin (f v) → ℝ × ℝ) : ℂ :=
  if ∀ x, planeColourOfLabel D (β x) = col x then planeLatticeLeaf D U dirs β ℓ else 0

/-- The labels of the slots of the lattice routed integral, at the position `x` of the block `v`. -/
theorem slotLabels_eq
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2) (hd : ∀ v, (A.words v).length = d v + 2)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (v : Fin (r + 1)) (x : Fin (f v)) :
    (Fin.append (Fin.append (jetBlackLabel ∘ w ∘ ⇑(Equiv.symm σ)) (jetWhiteLabel ∘ w)) α ∘
        fun i => (A.routedSlotsEquiv d hd) ⟨v, i⟩) (Fin.cast (hf v) x) =
      routedSlotLabels σ w α (slotEnum q (n + 1) (pick.symm ⟨v, x⟩)) := by
  simp only [Function.comp_apply, routedSlotsEquiv_eq A pick hwords d hf hd v]
  have hx : Fin.cast (hf v).symm (Fin.cast (hf v) x) = x := Fin.ext rfl
  rw [hx]
  rfl

/-- The flavours of the lines for which the labels of all slots have the plane colours of the
blocks are unique: they are determined by the chiralities of the lattice black occurrences. -/
theorem colourMatch_iff
    (D : AdaptedInfraredCutoffData)
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (σ : Equiv.Perm (Fin q)) (α : Fin (n + 1) → Fin 4) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hblk : ∀ i : Fin q, (col (pick (.inl i)).1 (pick (.inl i)).2).2 = false)
    (hwht : ∀ i : Fin q, (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).2 = true)
    (hretc : ∀ a, col (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a))
    (hm : ∀ e, (col (pick (.inl (σ e))).1 (pick (.inl (σ e))).2).1 =
      (col (pick (.inr (.inl e))).1 (pick (.inr (.inl e))).2).1)
    (w : Fin q → Fin 2) :
    (∀ v x, planeColourOfLabel D
        (routedSlotLabels σ w α (slotEnum q (n + 1) (pick.symm ⟨v, x⟩))) = col v x) ↔
      w = fun e => flavourOfChirality D (col (pick (.inl (σ e))).1 (pick (.inl (σ e))).2).1 := by
  have hreidx : (∀ v x, planeColourOfLabel D
        (routedSlotLabels σ w α (slotEnum q (n + 1) (pick.symm ⟨v, x⟩))) = col v x) ↔
      ∀ y : Fin q ⊕ (Fin q ⊕ Fin (n + 1)), planeColourOfLabel D
        (routedSlotLabels σ w α (slotEnum q (n + 1) y)) = col (pick y).1 (pick y).2 := by
    constructor
    · intro h y
      have := h (pick y).1 (pick y).2
      simpa using this
    · intro h v x
      have := h (pick.symm ⟨v, x⟩)
      rwa [Equiv.apply_symm_apply] at this
  rw [hreidx]
  constructor
  · intro h
    funext e
    have h1 := h (.inl (σ e))
    simp only [routedSlotLabels, slotEnum_inl, Fin.append_left, Equiv.symm_apply_apply,
      Function.comp_apply] at h1
    have h2 := congrArg Prod.fst h1
    rw [planeColourOfLabel_black] at h2
    exact flavour_eq_of_chirality D (h2.trans (decide_chirality_flavourOfChirality D _).symm)
  · intro hw y
    subst hw
    rcases y with i | e | a
    · simp only [routedSlotLabels, slotEnum_inl, Fin.append_left, Function.comp_apply]
      rw [planeColourOfLabel_black]
      refine Prod.ext ?_ (hblk i).symm
      rw [decide_chirality_flavourOfChirality, Equiv.apply_symm_apply]
    · simp only [routedSlotLabels, slotEnum_inr_inl, Fin.append_left, Fin.append_right]
      rw [planeColourOfLabel_white]
      refine Prod.ext ?_ (hwht e).symm
      simp only [decide_chirality_flavourOfChirality]
      exact hm e
    · simp only [routedSlotLabels, slotEnum_inr_inr, Fin.append_right]
      exact (hretc a).symm

/-- The lattice routed integral, summed over the flavours of the lines, with the leaves restricted to
the plane colours of the blocks, is up to the explicit constants the plane routed readout term of the
matching, with the derivative factors of the retained legs. -/
theorem latticeRoutedSum_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j)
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
          planeRoutedReadoutTerm (src := fun _ => 0) D g j A pick (A.owner (Fin.natAdd (q + q) 0))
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
    exact latticeRouted_mul_eq D g z j hzj A pick hwords hret d hf hd σ w0 α u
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

end

end TiltedIsing.Impl.Reference.Packet7R1
