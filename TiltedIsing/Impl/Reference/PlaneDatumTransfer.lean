-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTransfer
public import TiltedIsing.Impl.Reference.PlaneDatumReadout
public import TiltedIsing.Impl.Reference.PlaneRootShift
import Mathlib.Tactic

/-! # The plane rows of one datum, for an arbitrary enumeration of the retained and integrated slots

Step (b4-datum). The datum identity `planeRows_readout_eq_latticeRouted` reads the plane
rows of the pair `(A, pick)` as lattice routed integrals of `exchangedFamily A`. The lattice
family of an actual lattice datum enumerates its black, white and retained slots in an order of its
own, so that it is `exchangedFamily` of a block-relabelling of the plane family. We prove the
identity with the relabelling `(κb, κw, κt)` free: the plane rows of `(A, pick)` read out as the
lattice routed integrals of `exchangedFamily (relabelledFamily A κb κw κt)` with the retained labels
and momenta composed with `κt`, up to the retained sign `sign κt`. CONDITIONAL on the finite-mass
input `hint` for `(A, pick)` only. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q n : ℕ} {f : Fin (r + 1) → ℕ}

/-- The tail of the datum identity: a value `R` equal to the routed readout of the exchanged family
is, up to the explicit constants, the sum over the matchings and the line flavours of the lattice
routed integrals of the exchanged family with the plane leaf symbols as leaves.  This is
`planeRows_readout_eq_latticeRouted` with the readout abstracted. -/
theorem planeRoutedReadout_eq_latticeRouted
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j)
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
      ∑ σ, planeRoutedReadoutTerm (src := fun _ => 0) D g j (exchangedFamily A)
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
          planeRoutedReadoutTerm D g j (exchangedFamily A) (exchangedPick pick)
            (A.owner (Fin.natAdd (q + q) 0))
            (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1)
            (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1) dirs (noSource r) U
            (planeRetainedMomenta α u) σ) := by
    intro σ
    by_cases hc : (diracWickContractionGraph (exchangedFamily A).blackVertex
        (exchangedFamily A).whiteVertex σ).reachableSetoid = ⊤
    · by_cases hm : ∀ e, (col (pick (.inr (.inl (σ e)))).1 (pick (.inr (.inl (σ e)))).2).1 =
          (col (pick (.inl e)).1 (pick (.inl e)).2).1
      · have h := latticeRoutedSum_eq D g z j hzj (exchangedFamily A) (exchangedPick pick)
          hwords' hret' d hf hd σ α u U dirs col (fun i => hwht i) (fun i => hblk i)
          (fun a => hretc a) hc hm hcons
          (fun w hmatch v => hneutral_of_planeFlavourNeutral D (exchangedFamily A)
            (exchangedPick pick) hwords' σ w α col hflav hmatch v)
        rw [hroot] at h
        exact h
      · have h0 := latticeRoutedSum_eq_zero_of_unmatched D z j (exchangedFamily A)
          (exchangedPick pick) hwords' d hf hd σ α u U dirs col hm
        have h1 : planeRoutedReadoutTerm D g j (exchangedFamily A) (exchangedPick pick)
            (A.owner (Fin.natAdd (q + q) 0))
            (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1)
            (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1) dirs (noSource r) U
            (planeRetainedMomenta α u) σ = 0 := by
          unfold planeRoutedReadoutTerm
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
      have h1 : planeRoutedReadoutTerm D g j (exchangedFamily A) (exchangedPick pick)
          (A.owner (Fin.natAdd (q + q) 0))
          (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1)
          (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1) dirs (noSource r) U
          (planeRetainedMomenta α u) σ = 0 := by
        unfold planeRoutedReadoutTerm
        rw [dite_eq_right hc]
      simp only [h0, h1, Finset.sum_const_zero, mul_zero]
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Equiv.Perm (Fin q))) = Finset.univ)
    fun σ _ => hper σ
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linear_combination (-(factor * (exchangedFamily A).wickSign)) * hsum

theorem slotPerm_symm_slotEnum {q t : ℕ} (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (x : Fin q ⊕ (Fin q ⊕ Fin t)) :
    (slotPerm κb κw κt).symm (slotEnum q t x) = slotEnum q t ((blockPerm κb κw κt).symm x) := by
  rw [Equiv.symm_apply_eq]
  have := slotPerm_slotEnum κb κw κt ((blockPerm κb κw κt).symm x)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- The words of the relabelled family are those of the relabelled enumeration. -/
theorem relabelledFamily_words {q t : ℕ}
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q t (pick.symm ⟨v, x⟩)))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) (v : Fin (r + 1)) :
    (relabelledFamily A κb κw κt).words v =
      List.ofFn (fun x : Fin (f v) =>
        slotEnum q t ((relabelPick pick κb κw κt).symm ⟨v, x⟩)) := by
  change (A.words v).map (slotPerm κb κw κt).symm = _
  rw [hwords v, List.map_ofFn]
  refine congrArg List.ofFn (funext fun x => ?_)
  change (slotPerm κb κw κt).symm (slotEnum q t (pick.symm ⟨v, x⟩)) =
    slotEnum q t ((relabelPick pick κb κw κt).symm ⟨v, x⟩)
  rw [slotPerm_symm_slotEnum]
  rfl

theorem planeRetainedMomenta_comp (κt : Equiv.Perm (Fin n)) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) :
    planeRetainedMomenta (α ∘ κt) (u ∘ κt) = planeRetainedMomenta α u ∘ Sum.map κt id := by
  funext k
  cases k with
  | inl a => rfl
  | inr l => exact l.elim0

/-- The plane rows of one datum, for an arbitrary relabelling `(κb, κw, κt)` of the slots inside
the three blocks: the readout of the summed plane history rows of `(A, pick)` rooted at the owner of
the first retained slot of the relabelled family is, up to the explicit constants and the retained
sign, the sum over the matchings and the line flavours of the lattice routed integrals of
`exchangedFamily (relabelledFamily A κb κw κt)` at the retained labels and momenta composed with `κt`.
CONDITIONAL on the finite-mass input `hint` for `(A, pick)`. -/
theorem planeRows_readout_eq_latticeRouted_of_relabel
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin (n + 1)))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2)
    (hd : ∀ v, ((exchangedFamily (relabelledFamily A κb κw κt)).words v).length = d v + 2)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hblk : ∀ i : Fin q, (col (pick (.inl i)).1 (pick (.inl i)).2).2 = true)
    (hwht : ∀ i : Fin q, (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).2 = false)
    (hretc : ∀ a, col (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a))
    (anchor : Fin (n + 1) ⊕ Fin 0) (factor : ℂ)
    (root : Fin (r + 1))
    (hroot : root = (relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) 0))
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick
          (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
          (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hκ : ∑ k, planeRetainedMomenta α u k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hflav : ∀ v, PlaneFlavourNeutral D (col v)) :
    jetKernelOneStepDatumNormalization (exchangedFamily (relabelledFamily A κb κw κt)) *
        ((∏ a : Fin (n + 1), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
          ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u) x
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              planeHistoryRowSum D g j A pick root
                (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
                (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs
                (noSource r) anchor U factor]) =
      (factor * (Equiv.Perm.sign κt : ℂ)) * (exchangedFamily (relabelledFamily A κb κw κt)).wickSign *
        (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
            Fintype.card {v : Fin (r + 1) //
              v ≠ (relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) 0)}) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
        ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
          packet7C3NativeWickRoutedIntegral D z j
            (exchangedFamily (relabelledFamily A κb κw κt)) σ w (α ∘ κt) (u ∘ κt) d hd
            (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v)
              (fun x => β (Fin.cast (hf v) x)) (fun x => ℓ (Fin.cast (hf v) x)))
            (fun _ _ => True)) := by
  subst hroot
  have hwordsB := relabelledFamily_words A pick hwords κb κw κt
  have hretB : ∀ a, (relabelPick pick κb κw κt (.inr (.inr a))).1 =
      (relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) a) := by
    intro a
    rw [relabelPick_inr_inr, hret, relabelledFamily_owner_retained]
  have hread := planeHistoryRowSum_fourier_readout_relabelled_exchanged D g j hz A pick
    ((relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) 0)) hb hw
    (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
    (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs (noSource r) anchor U
    factor hint (planeRetainedMomenta α u) hκ κb κw κt
  have hcons' : ∑ i, infraredPhysicalMomenta D.shell.p (α ∘ κt) (u ∘ κt) i = 0 := by
    rw [← hcons]
    exact Equiv.sum_comp κt (fun i => infraredPhysicalMomenta D.shell.p α u i)
  have h := planeRoutedReadout_eq_latticeRouted D g z j hzj (relabelledFamily A κb κw κt)
    (relabelPick pick κb κw κt) hwordsB hretB d hf hd (α ∘ κt) (u ∘ κt) U dirs col
    (fun i => hblk (κb i)) (fun i => hwht (κw i)) (fun a => hretc (κt a)) hcons' hflav
    (factor * (Equiv.Perm.sign κt : ℂ))
    (∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u) x
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              planeHistoryRowSum D g j A pick
                ((relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) 0))
                (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
                (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs
                (noSource r) anchor U factor])
    (by rw [hread, planeRetainedMomenta_comp]; rfl)
  rw [← h]
  congr 2
  rw [planeRetainedMomenta_comp] at *
  exact (Equiv.prod_comp κt (fun a => planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
    (planeRetainedMomenta α u (.inl a))
    (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2))).symm

/-- The plane rows of one datum, for an arbitrary relabelling of the slots inside the blocks and an
arbitrary root of the placement (the plane history rows do not depend on the root).  CONDITIONAL on
the finite-mass input `hint` for `(A, pick)` at the root of the relabelled family. -/
theorem planeRows_readout_eq_latticeRouted_of_relabel_anyRoot
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin (n + 1)))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2)
    (hd : ∀ v, ((exchangedFamily (relabelledFamily A κb κw κt)).words v).length = d v + 2)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hblk : ∀ i : Fin q, (col (pick (.inl i)).1 (pick (.inl i)).2).2 = true)
    (hwht : ∀ i : Fin q, (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).2 = false)
    (hretc : ∀ a, col (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a))
    (anchor : Fin (n + 1) ⊕ Fin 0) (factor : ℂ) (root : Fin (r + 1))
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick
          (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
          (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H
            ((relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) 0)) p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hκ : ∑ k, planeRetainedMomenta α u k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hflav : ∀ v, PlaneFlavourNeutral D (col v)) :
    jetKernelOneStepDatumNormalization (exchangedFamily (relabelledFamily A κb κw κt)) *
        ((∏ a : Fin (n + 1), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
          ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u) x
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              planeHistoryRowSum D g j A pick root
                (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
                (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs
                (noSource r) anchor U factor]) =
      (factor * (Equiv.Perm.sign κt : ℂ)) * (exchangedFamily (relabelledFamily A κb κw κt)).wickSign *
        (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
            Fintype.card {v : Fin (r + 1) //
              v ≠ (relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) 0)}) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
        ∑ σ : Equiv.Perm (Fin q), ∑ w : Fin q → Fin 2,
          packet7C3NativeWickRoutedIntegral D z j
            (exchangedFamily (relabelledFamily A κb κw κt)) σ w (α ∘ κt) (u ∘ κt) d hd
            (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v)
              (fun x => β (Fin.cast (hf v) x)) (fun x => ℓ (Fin.cast (hf v) x)))
            (fun _ _ => True)) := by
  rw [planeHistoryRowSum_root_independent D g j A pick hb hw root
    ((relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) 0))]
  exact planeRows_readout_eq_latticeRouted_of_relabel D g z j hzj hz A pick hb hw hwords hret κb κw
    κt d hf hd α u U dirs col hblk hwht hretc anchor factor _ rfl hint hκ hcons hflav

end

end TiltedIsing.Impl.Reference.Packet7R1
