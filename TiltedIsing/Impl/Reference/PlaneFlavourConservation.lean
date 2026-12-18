-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRowsVanishing
import Mathlib.Tactic

/-! # Flavour charge conservation of the plane rows

Step (b4-leaf), flavour charge conservation. A contracted pair of the plane Wick graph
joins a black and a white endpoint of the same chirality, hence of opposite charge of the same
flavour. The charge of the retained word of a retained subset is therefore the total charge of the
incoming blocks. Consequently, for flavour neutral incoming blocks, the plane rows of a retained
subset whose colours are not flavour neutral vanish
(`NativePositionRetainedSubset.coefficient_eq_zero_of_not_neutral`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The flavour charge vector of a plane colour. -/
@[expose] noncomputable def planeColourCharge (D : AdaptedInfraredCutoffData) (c : Bool × Bool) :
    Fin 2 → ℤ :=
  referenceFlavorCharge (labelOfColour D c)

theorem referenceFlavorCharge_black_add_white (ω : Fin 2) :
    referenceFlavorCharge (jetBlackLabel ω) + referenceFlavorCharge (jetWhiteLabel ω) = 0 := by
  funext f
  fin_cases ω <;> fin_cases f <;>
    simp [referenceFlavorCharge, jetKernelOneStepFlavorCharge, infraredLabelFlavor, jetBlackLabel,
      jetWhiteLabel]

/-- Two plane colours of the same chirality and opposite Boolean colour have opposite charges. -/
theorem planeColourCharge_true_add_false (D : AdaptedInfraredCutoffData) (c : Bool) :
    planeColourCharge D (c, true) + planeColourCharge D (c, false) = 0 := by
  unfold planeColourCharge labelOfColour
  simp only [packet7C3SeedJetLabel, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
    ite_true]
  rw [add_comm]
  exact referenceFlavorCharge_black_add_white _

section

variable {r : ℕ} {f : Fin (r + 1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}

/-- The total charge of the slots of the blocks splits along the enumeration of a retained subset
into the black, white and retained endpoints. -/
theorem NativePositionRetainedSubset.sum_planeColourCharge (D : AdaptedInfraredCutoffData)
    (K : NativePositionRetainedSubset f β) :
    ∑ v, ∑ x, planeColourCharge D (β v x) =
      ∑ i : Fin K.pairs, planeColourCharge D (β (K.pick (.inl i)).1 (K.pick (.inl i)).2) +
        ∑ i : Fin K.pairs,
          planeColourCharge D (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2) +
        ∑ l, planeColourCharge D (K.colors l) := by
  have h1 : ∑ v, ∑ x, planeColourCharge D (β v x) =
      ∑ s : Σ i, Fin (f i), planeColourCharge D (β s.1 s.2) := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [h1, ← Equiv.sum_comp K.pick (fun s : Σ i, Fin (f i) => planeColourCharge D (β s.1 s.2)),
    Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
  rfl

/-- For flavour neutral incoming blocks, a retained subset whose colours are not flavour neutral
admits no chirality matching of its contracted pairs. -/
theorem NativePositionRetainedSubset.mismatch_of_not_neutral (D : AdaptedInfraredCutoffData)
    (K : NativePositionRetainedSubset f β) (hblocks : ∀ v, PlaneFlavourNeutral D (β v))
    (hK : ¬ PlaneFlavourNeutral D K.colors) (σ : Equiv.Perm (Fin K.pairs)) :
    ∃ i, (β (K.pick (.inl (σ i))).1 (K.pick (.inl (σ i))).2).1 ≠
      (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1 := by
  by_contra hno
  push_neg at hno
  apply hK
  have htot : ∑ v, ∑ x, planeColourCharge D (β v x) = 0 :=
    Finset.sum_eq_zero fun v _ => hblocks v
  have hb (i : Fin K.pairs) : β (K.pick (.inl i)).1 (K.pick (.inl i)).2 =
      ((β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1, true) :=
    Prod.ext rfl (K.colour_black i)
  have hw (i : Fin K.pairs) : β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2 =
      ((β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1, false) :=
    Prod.ext rfl (K.colour_white i)
  have hpair : ∑ i : Fin K.pairs, planeColourCharge D (β (K.pick (.inl i)).1 (K.pick (.inl i)).2) +
      ∑ i : Fin K.pairs,
        planeColourCharge D (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2) = 0 := by
    rw [← Equiv.sum_comp σ (fun i : Fin K.pairs =>
      planeColourCharge D (β (K.pick (.inl i)).1 (K.pick (.inl i)).2)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hb (σ i), hw i, hno i]
    exact planeColourCharge_true_add_false D _
  have hsum := K.sum_planeColourCharge D
  rw [htot, hpair, zero_add] at hsum
  exact hsum.symm

/-- For flavour neutral incoming blocks, the plane rows of a retained subset whose colours are not
flavour neutral vanish (given the finite mass of the placed history densities). -/
theorem NativePositionRetainedSubset.planeHistoryRowSum_eq_zero_of_not_neutral
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {src : Fin (r + 1) → ℕ} {m : ℕ} (K : NativePositionRetainedSubset f β)
    (hblocks : ∀ v, PlaneFlavourNeutral D (β v)) (hK : ¬ PlaneFlavourNeutral D K.colors)
    (root : Fin (r + 1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin K.degree ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
          H.1.val H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) :
    planeHistoryRowSum D g j K.occurrences K.pick root
      (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
      (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs keepSource
      anchor U factor = 0 :=
  planeHistoryRowSum_eq_zero_of_mismatch D g j hz K.occurrences K.pick root _ _ dirs keepSource
    anchor U factor hint (K.mismatch_of_not_neutral D hblocks hK)

end

end TiltedIsing.Impl.Reference.Packet7R1
