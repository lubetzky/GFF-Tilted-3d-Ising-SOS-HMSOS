-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLeafCollapse
public import TiltedIsing.Impl.Reference.PlaneLatticeReadout
public import TiltedIsing.Impl.Reference.PlaneSubsetWords
public import TiltedIsing.Impl.Reference.PlaneFlavourNeutral
import Mathlib.Tactic

/-! # The plane rows of one datum read out as the lattice routed integrals of the same datum

Step (b4-datum). Fix an occurrence family `A` of the plane, a slot enumeration `pick`
with its compatibility, plane colours `col` of the incoming blocks with the roles forced by the
colours, retained labels `α` whose plane colours are the retained colours and momenta `u`. The
Fourier readout of the summed plane history rows against the retained test is, up to explicit
constants, `factor` times the sign of the exchanged family times the sum over all matchings `σ` and
all line flavours `w` of the lattice routed integrals of the exchanged family `exchangedFamily A`,
the leaf of every vertex being the plane leaf symbol of its block, supported on the jet labels with
the plane colours of the block. This is the datum-by-datum form of the identification of the plane
rows with the one-step lattice contraction. It is conditional on the finite-mass input `hint` of the
readout and on the explicit conservation and flavour neutrality hypotheses. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q n : ℕ} {f : Fin (r + 1) → ℕ}

/-- For a colour assignment that is not matched along the lines of `σ` the sum over the line
flavours of the lattice routed integrals with colour-restricted leaves vanishes. -/
theorem latticeRoutedSum_eq_zero_of_unmatched
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2) (hd : ∀ v, (A.words v).length = d v + 2)
    (σ : Equiv.Perm (Fin q)) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hm : ¬ ∀ e, (col (pick (.inl (σ e))).1 (pick (.inl (σ e))).2).1 =
      (col (pick (.inr (.inl e))).1 (pick (.inr (.inl e))).2).1) :
    ∑ w : Fin q → Fin 2, packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v) (fun x => β (Fin.cast (hf v) x))
          (fun x => ℓ (Fin.cast (hf v) x))) (fun _ _ => True) = 0 := by
  refine Finset.sum_eq_zero fun w _ => ?_
  push Not at hm
  obtain ⟨e, he⟩ := hm
  -- the colour of the black slot of the line `e` and of its white slot cannot both match
  by_cases hblack : planeColourOfLabel D (jetBlackLabel (w e)) =
      col (pick (.inl (σ e))).1 (pick (.inl (σ e))).2
  · have hwhite : ¬ planeColourOfLabel D (jetWhiteLabel (w e)) =
        col (pick (.inr (.inl e))).1 (pick (.inr (.inl e))).2 := by
      intro hw
      apply he
      have h1 := congrArg Prod.fst hblack
      have h2 := congrArg Prod.fst hw
      rw [planeColourOfLabel_black] at h1
      rw [planeColourOfLabel_white] at h2
      exact h1.symm.trans h2
    refine nativeWickRoutedIntegral_eq_zero D z j A σ w α u d hd _
      (pick (.inr (.inl e))).1 fun ℓ => ?_
    unfold planeColourLeaf
    rw [if_neg]
    intro h
    apply hwhite
    have := h (pick (.inr (.inl e))).2
    beta_reduce at this
    rw [slotLabels_eq A pick hwords d hf hd σ w α _ _] at this
    simp only [Sigma.eta, Equiv.symm_apply_apply, routedSlotLabels, slotEnum_inr_inl,
      Fin.append_left, Fin.append_right] at this
    exact this
  · refine nativeWickRoutedIntegral_eq_zero D z j A σ w α u d hd _
      (pick (.inl (σ e))).1 fun ℓ => ?_
    unfold planeColourLeaf
    rw [if_neg]
    intro h
    apply hblack
    have := h (pick (.inl (σ e))).2
    beta_reduce at this
    rw [slotLabels_eq A pick hwords d hf hd σ w α _ _] at this
    simp only [Sigma.eta, Equiv.symm_apply_apply, routedSlotLabels, slotEnum_inl,
      Fin.append_left, Function.comp_apply] at this
    simpa using this

/-- The plane rows of one datum: the readout of the summed plane history rows against the retained
Fourier test is, up to the explicit constants, the sum over the matchings and the line flavours of
the lattice routed integrals of the exchanged family with the plane leaf symbols as leaves.  Here
`A` is the occurrence family of the plane, with black occurrences of colour `true`; the lattice
family is its exchange. -/
theorem planeRows_readout_eq_latticeRouted
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2)
    (hd : ∀ v, ((exchangedFamily A).words v).length = d v + 2)
    (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hblk : ∀ i : Fin q, (col (pick (.inl i)).1 (pick (.inl i)).2).2 = true)
    (hwht : ∀ i : Fin q, (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).2 = false)
    (hretc : ∀ a, col (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a))
    (anchor : Fin (n + 1) ⊕ Fin 0) (factor : ℂ)
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick
          (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
          (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H (A.owner (Fin.natAdd (q + q) 0)) p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hκ : ∑ k, planeRetainedMomenta α u k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hflav : ∀ v, PlaneFlavourNeutral D (col v)) :
    jetKernelOneStepDatumNormalization (exchangedFamily A) *
        ((∏ a : Fin (n + 1), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
          ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u) x
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              planeHistoryRowSum D g j A pick (A.owner (Fin.natAdd (q + q) 0))
                (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
                (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs
                (noSource r) anchor U factor]) =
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
  obtain ⟨hb', hw'⟩ := exchanged_compat A pick hb hw
  have hwords' := exchanged_words A pick hwords
  have hret' : ∀ a, ((exchangedPick pick) (.inr (.inr a))).1 =
      (exchangedFamily A).owner (Fin.natAdd (q + q) a) := by
    intro a
    rw [exchangedPick_inr_inr, exchangedFamily_owner_retained]
    exact hret a
  have hroot : (exchangedFamily A).owner (Fin.natAdd (q + q) 0) =
      A.owner (Fin.natAdd (q + q) 0) := exchangedFamily_owner_retained A 0
  rw [planeHistoryRowSum_fourier_readout_exchanged D g j hz A pick
    (A.owner (Fin.natAdd (q + q) 0)) hb hw
    (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
    (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs (noSource r) anchor U
    factor hint (planeRetainedMomenta α u) hκ]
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

end

end TiltedIsing.Impl.Reference.Packet7R1
