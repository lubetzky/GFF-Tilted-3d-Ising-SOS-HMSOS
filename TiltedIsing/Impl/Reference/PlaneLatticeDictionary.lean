-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneFourierReadout
public import TiltedIsing.Impl.Reference.PlaneSubsetCompat
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterCharge
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
public import TiltedIsing.Impl.Reference.C3NativeRun
import Mathlib.Tactic

/-! # Dictionary between the plane readout and the lattice routed integral

Step (b4) of the plane readout, piece 2.  Three identifications used to compare the plane routed
readout with the lattice routed integral `packet7C3NativeWickRoutedIntegral`:

* the retained legs: the plane momentum of a retained leg of label `α` and physical momentum `u`
  is `referenceWickCenterMomentum (jetLabelSign α • u)`, whose phase is the lattice character of the
  signed physical momentum; the retained charge of a vertex is then the sum of these plane momenta,
  and it is the lattice center charge `wickCenterCharges` as soon as the label word of every vertex
  is flavour-neutral (the Fermi momenta of the word then cancel);
* the occurrence of a retained leg in the slot enumeration `pick` of a retained subset is the owner
  vertex of the retained occurrence of the occurrence family;
* the chirality of a plane line is the oriented lattice flavour of its line. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

theorem NativePositionRetainedSubset.pick_retained_vertex {r : ℕ} {f : Fin (r + 1) → ℕ}
    {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β) (i : Fin K.degree) :
    (K.pick (.inr (.inr i))).1 = K.occurrences.owner (Fin.natAdd (K.pairs + K.pairs) i) := rfl

/-- The conversion of a physical angular momentum to plane momentum is additive. -/
theorem referenceWickCenterMomentum_add (x y : ℝ × ℝ) :
    referenceWickCenterMomentum (x + y) = referenceWickCenterMomentum x +
      referenceWickCenterMomentum y := by
  unfold referenceWickCenterMomentum
  rw [map_add, smul_add]

theorem referenceWickCenterMomentum_zero : referenceWickCenterMomentum 0 = 0 := by
  unfold referenceWickCenterMomentum
  rw [map_zero, smul_zero]

theorem referenceWickCenterMomentum_sum {ι : Type*} (s : Finset ι) (x : ι → ℝ × ℝ) :
    referenceWickCenterMomentum (∑ i ∈ s, x i) = ∑ i ∈ s, referenceWickCenterMomentum (x i) := by
  induction s using Finset.induction_on with
  | empty => simp [referenceWickCenterMomentum_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      referenceWickCenterMomentum_add, ih]

section

variable {r q n : ℕ}

/-- The plane momenta of the retained legs of a lattice datum: leg `i` of label `α i` and physical
momentum `u i` has the plane momentum whose phase is the lattice character of
`jetLabelSign (α i) • u i`. -/
@[expose] noncomputable def planeRetainedMomenta (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) :
    Fin n ⊕ Fin 0 → ReferenceSamplingPlane :=
  Sum.elim (fun i => referenceWickCenterMomentum (jetLabelSign (α i) • u i)) finZeroElim

/-- The lattice center charge of a vertex is the retained charge of the plane momenta of the retained
legs, as soon as the label word of the vertex is flavour-neutral. -/
theorem wickCenterCharges_eq_retainedCharge
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (σ : Equiv.Perm (Fin q))
    (p : Fin 2 → ℝ × ℝ) (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (v : Fin (r + 1))
    (hneutral : ∑ j, referenceFlavorCharge
      ((Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
        (fun e => jetWhiteLabel (w e))) α) ((A.words v).get j)) = 0) :
    A.wickCenterCharges σ p w α u v =
      retainedCharge (fun k : Fin n ⊕ Fin 0 =>
        Sum.elim (fun i => A.owner (Fin.natAdd (q + q) i)) finZeroElim k)
        (planeRetainedMomenta α u) v := by
  unfold GaussianOccurrenceFamily.wickCenterCharges retainedCharge planeRetainedMomenta
  have h0 := referenceWordMomentum_eq_zero_of_flavorNeutral p
    (fun j => ((Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
        (fun e => jetWhiteLabel (w e))) α) ((A.words v).get j), JetMultiIndex.zero)) hneutral
  simp only [h0, zero_add]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  rw [referenceWickCenterMomentum_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hc : A.owner (Fin.natAdd (q + q) i) = v
  · simp [hc]
  · simp [hc, referenceWickCenterMomentum_zero]

end

/-- The chirality of a plane line is the oriented lattice flavour of the line. -/
theorem chirality_of_orientedFlavor (D : AdaptedInfraredCutoffData) (ω : Fin 2) :
    (if decide (packet7C3Chirality (referenceLatticeOrientedFlavor D ω) = 1) then (1 : ℤˣ) else -1) =
      packet7C3Chirality (referenceLatticeOrientedFlavor D ω) := by
  unfold packet7C3Chirality
  split_ifs with h1 h2 <;> simp_all

end TiltedIsing.Impl.Reference.Packet7R1
