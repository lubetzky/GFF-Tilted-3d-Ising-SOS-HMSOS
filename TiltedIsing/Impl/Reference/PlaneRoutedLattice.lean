-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
public import TiltedIsing.Impl.Reference.C3NativeRoutedShell
public import TiltedIsing.Impl.Reference.PlaneLeafSymbol
import Mathlib.Tactic

/-! # The lattice routed integral of a plane datum is its plane routed readout term

Step (b4-routed) of the plane readout.  For a lattice occurrence family `A` with the slot
enumeration `pick` of the plane blocks, a connected matching `σ` and a colour-matched line
flavour `w`, the lattice routed integral `packet7C3NativeWickRoutedIntegral`, with the plane leaf
symbol as the incoming leaf, is the plane routed readout term of `planeRoutedReadoutTerm`, up to
the explicit constants. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q n : ℕ} {f : Fin (r + 1) → ℕ}

/-- The plane leaf symbol of a block at the lattice labels `β` and lattice momenta `ℓ`: the plane
momentum of an occurrence is that of its signed lattice momentum. -/
@[expose] noncomputable def planeLatticeLeaf (D : AdaptedInfraredCutoffData) {v : Fin (r + 1)}
    (U : VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ) (dirs : Fin (f v) → List (Fin 2))
    (β : Fin (f v) → Fin 4) (ℓ : Fin (f v) → ℝ × ℝ) : ℂ :=
  planeLeafSymbolTerm (src := fun _ => 0) (packet7C3Parameters D) (planeHalf_pos D) U dirs
    (Sum.elim (fun x => referenceWickCenterMomentum (jetLabelSign (β x) • ℓ x)) finZeroElim)

/-- The empty family of retained sources. -/
@[expose] def noSource (r : ℕ) : Fin 0 → Σ i : Fin (r + 1), Fin ((fun _ : Fin (r + 1) => 0) i) :=
  fun l => l.elim0

/-- The slot of the lattice routed integral of an occurrence is its three-block index. -/
theorem routedSlotsEquiv_eq
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2) (hd : ∀ v, (A.words v).length = d v + 2)
    (v : Fin (r + 1)) (i : Fin (d v + 2)) :
    A.routedSlotsEquiv d hd ⟨v, i⟩ = slotEnum q (n + 1) (pick.symm ⟨v, Fin.cast (hf v).symm i⟩) := by
  unfold GaussianOccurrenceFamily.routedSlotsEquiv GaussianOccurrenceFamily.wordSlotsEquiv
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.ofBijective_apply]
  simp only [finCongr_apply]
  have key : ∀ (L : List (Fin (q + q + (n + 1))))
      (hL : L = List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
      (k : Fin L.length) (x : Fin (f v)) (hk : k.val = x.val),
      L.get k = slotEnum q (n + 1) (pick.symm ⟨v, x⟩) := by
    intro L hL k x hk
    subst hL
    rw [List.get_ofFn]
    congr 3
    exact Fin.ext hk
  exact key _ (hwords v) _ _ rfl

/-- The leaf of every vertex of the lattice routed integral is its plane leaf symbol, and the
lattice routed integral of the plane datum is, up to the explicit constants, the plane routed
readout term of the matching, with the derivative factors of the retained legs. -/
theorem latticeRouted_mul_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2) (hd : ∀ v, (A.words v).length = d v + 2)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (χ ψ : Fin q → Bool)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e)
    (hchir : ∀ e, χ (σ e) =
      decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (w e)) = 1))
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hneutral : ∀ v, ∑ i, referenceFlavorCharge (routedSlotLabels σ w α ((A.words v).get i)) = 0)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) :
    ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
          Fintype.card {v : Fin (r + 1) // v ≠ A.owner (Fin.natAdd (q + q) 0)}) *
        ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q)) *
      packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β ℓ => planeLatticeLeaf D (U v) (dirs v) (fun x => β (Fin.cast (hf v) x))
          (fun x => ℓ (Fin.cast (hf v) x))) (fun _ _ => True)) =
      jetKernelOneStepDatumNormalization A *
        ((∏ a : Fin (n + 1), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
          planeRoutedReadoutTerm (src := fun _ => 0) D g j A pick (A.owner (Fin.natAdd (q + q) 0))
            χ ψ dirs (noSource r) U (planeRetainedMomenta α u) σ) := by
  have hs := planeHalf_pos D
  rw [planeRoutedReadoutTerm_mul_retained_eq (src := fun _ => 0) D g j A pick
    (A.owner (Fin.natAdd (q + q) 0)) χ ψ dirs (noSource r) U
    (planeRetainedMomenta α u) σ hc hm]
  unfold packet7C3NativeWickRoutedIntegral
  rw [dite_eq_left hc]
  dsimp only
  have hcharge : A.wickCenterCharges σ D.shell.p w α u =
      retainedCharge (retainedVertex pick (noSource r)) (planeRetainedMomenta α u) := by
    funext v
    have h1 := wickCenterCharges_eq_retainedCharge A σ D.shell.p w α u v (hneutral v)
    rw [h1]
    have h2 : (fun k : Fin (n + 1) ⊕ Fin 0 =>
        Sum.elim (fun i => A.owner (Fin.natAdd (q + q) i)) finZeroElim k) =
        retainedVertex pick (noSource r) := by
      funext k
      rcases k with i | l
      · simp [retainedVertex, hret]
      · exact l.elim0
    rw [h2]
  rw [hcharge]
  set G := diracWickConnectedIncidence (A.owner (Fin.natAdd (q + q) 0)) A.blackVertex
    A.whiteVertex σ hc with hG
  set a := retainedCharge (retainedVertex pick (noSource r)) (planeRetainedMomenta α u)
    with ha
  have hint : ∀ (F : ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) → ℂ),
      (∀ k, F k =
        (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
          (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
          ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (G.routeMomenta a k e)))) *
        ∏ v, planeLeafSymbolTerm (src := fun _ => 0) (packet7C3Parameters D) (planeHalf_pos D)
          (U v) (dirs v) (planeLegMomentum pick (noSource r) σ (G.routeMomenta a k)
            (planeRetainedMomenta α u) v)) →
      (∫ k, F k) = ∫ k, (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier
          (packet7InitialRadius D) j (nativeStepRatio D g j) (if χ (σ e) then 1 else -1)
          ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (G.routeMomenta a k e)))) *
        ∏ v, planeLeafSymbolTerm (src := fun _ => 0) (packet7C3Parameters D) (planeHalf_pos D)
          (U v) (dirs v) (planeLegMomentum pick (noSource r) σ (G.routeMomenta a k)
            (planeRetainedMomenta α u) v)
        ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) :=
    fun F hF => integral_congr_ae (ae_of_all _ hF)
  rw [hint]
  · ring
  · intro k
    rw [if_pos hcons]
    have hmm : ∀ e, G.routeMomenta a k e =
        referenceWickCenterMomentum ((referenceWickAngularMomentum ∘ G.routeMomenta a k) e) := by
      intro e
      exact (referenceWickCenterMomentum_angular _).symm
    congr 1
    · refine Finset.prod_congr rfl fun e _ => ?_
      rw [hzj, ← chirality_of_orientedFlavor D (w e), hchir e]
      rfl
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [if_pos trivial]
      unfold planeLatticeLeaf
      congr 1
      funext x
      rcases x with x | l
      · simp only [Sum.elim_inl]
        rw [planeLegMomentum_inl_eq pick (noSource r) σ w α u (G.routeMomenta a k)
          (referenceWickAngularMomentum ∘ G.routeMomenta a k) hmm (planeRetainedMomenta α u)
          (fun a => rfl) v x]
        simp only [Function.comp_apply, routedSlotsEquiv_eq A pick hwords d hf hd v]
        have hx : Fin.cast (hf v).symm (Fin.cast (hf v) x) = x := Fin.ext rfl
        rw [hx]
        rfl
      · exact l.elim0

end

end TiltedIsing.Impl.Reference.Packet7R1
