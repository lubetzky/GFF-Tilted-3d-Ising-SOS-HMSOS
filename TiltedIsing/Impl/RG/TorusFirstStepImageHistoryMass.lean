-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageEntryMass

/-! # Permutation-free summation of the lifted marked majorant -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped Classical ENNReal BigOperators

/-- The choice, tree and history of a BBF entry, omitting its output permutation. -/
abbrev TorusFirstStepBBFHistoryIndex
    {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool) :=
  Σ P : {P : Finset (Fin N) //
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack},
    Σ S : {S // S ∈ wickSpanningTrees (V := V)},
      let role := firstTreeChoiceRole colour P.val
      let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role P.property)
      {k // k ∈ compatibleContractionHistories S.val.toList f.blackVertex f.whiteVertex}

/-- The residual, diameter, and lifted fast-line factors of a history.
These weights are independent of the output ordering and support. -/
@[expose] noncomputable def torusFirstStepImageHistoryMass
    (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (Cg u CgP uP c Wn : ℝ)
    (ι : TorusFirstStepBBFHistoryIndex
      (firstTreeInputWordFamily (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1))
      (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2)) : ℝ≥0∞ :=
  if h0 : firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length = 0 then 0 else
  have hk : (firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length - 1) + 1 =
      firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
  let k := firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length - 1
  let P := ι.1.val
  let hbal := ι.1.property
  let S := ι.2.1.val
  let h := ι.2.2.val
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let label := firstTreeInputSlotLabel (firstTreePatchWord n)
  let idx := firstTreePatchSlotIndex n
  let role := firstTreeChoiceRole (fun j => (label j).2) P
  let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleBlackSlot role hbal i)
  let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleWhiteSlot role hbal j)
  let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
  let K v := rgTorusPatchMatrix (ST v)
    (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
  let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
    (Fin.cast (contractionHistoryBlack_length h).symm l))
  let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
    (Fin.cast (contractionHistoryWhite_length h).symm l))
  let Rc := max (Real.sqrt (1 + u ^ 2)) (Real.sqrt (1 + uP ^ 2))
  let Scn (j : Fin (k + 1)) :=
    let b := firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))
    torusFirstStepPatchColumnGramCost (firstTreeCanonicalInputData L M (p b.1)).2.2
      b.2 Cg u CgP uP
  let ρc (b' : Fin (Fintype.card (Σ v, Fin (n v)))) : ℝ :=
    ∑ l, ‖K (firstTreePatchEnum n b').1 l (firstTreePatchEnum n b').2‖ * Wn
  let ρ (_i j : Fin (k + 1)) : ℝ := ρc (colIx (contractionResidualWhite h (finCongr hk j)))
  let Rres := Rc ^ (k + 1) * (∏ j, Scn j) +
    ∑ i, ∑ j, (Rc ^ k * ∏ l : Fin k, Scn (j.succAbove l)) * ρ i j
  let d := ∏ w, Real.exp (2 * c * Real.sqrt (torusFirstStepPatternDiam L M p w))
  let w (l : Fin S.toList.length) (γ : torusFirstStepModePeriodLattice T) := Real.exp
    (2 * c * Real.sqrt (torusFirstStepPatternDist L M p
      (firstTreePatchEnum n (rowL l)).1 (firstTreePatchEnum n (colL l)).1 γ.val))
  ENNReal.ofReal Rres * ENNReal.ofReal d *
    ∏ l, ∑' γ : torusFirstStepModePeriodLattice T, ENNReal.ofReal
      (w l γ * ‖torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ‖)

/-- Isolate the part of an entry that is common to all its output permutations. -/
private theorem torusFirstStep_permEntry_le_historyMass
    (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (Cg u CgP uP c Wn : ℝ) (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (ι : TorusFirstStepBBFHistoryIndex
      (firstTreeInputWordFamily (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1))
      (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2))
    (σ :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let role := firstTreeChoiceRole (fun j => (label j).2) ι.1.val
    Fin (firstTreeRoleCount role .external) ≃ Fin (m + 2)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let role := firstTreeChoiceRole (fun j => (label j).2) ι.1.val
    let slot (j : Fin (firstTreeRoleCount role .external)) :=
      label (firstTreeRoleExternalSlot role ι.1.property j)
    let v := torusFirstStepImageRowGenerator T m q
    let mass (j : Fin (firstTreeRoleCount role .external))
        (o : Fin (2 * torusFirstStepSiteCount T)) :=
      torusFirstStepExternalImageMassAt T L M D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) p hi (slot j) (torusFirstStepImageSiteEquiv T o)
    ENNReal.ofReal (torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi
      Cg u CgP uP c Wn m q ⟨ι.1, ι.2.1, ι.2.2, σ⟩) ≤
      torusFirstStepImageHistoryMass T L M D y p hi Cg u CgP uP c Wn ι *
        ∏ j, mass j (v (σ j)) := by
  intro n label role slot v mass
  let entry : TorusFirstStepBBFPermIndex (firstTreeInputWordFamily (firstTreePatchWord n))
      (fun j => (label j).2) (m + 2) := ⟨ι.1, ι.2.1, ι.2.2, σ⟩
  have h := torusFirstStep_permEntry_liftedSlotMass_le T L M D y p hi Cg u CgP uP c Wn m q entry
  by_cases h0 : firstTreeRoleCount role .fastBlack - ι.2.1.val.toList.length = 0
  · have hz : torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi
        Cg u CgP uP c Wn m q entry = 0 := by
      unfold torusFirstStepPermEntryBoundLiftedSlots
      rw [dite_eq_left (show firstTreeRoleCount role .fastBlack -
        ι.2.1.val.toList.length = 0 from h0)]
    change ENNReal.ofReal (torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi
      Cg u CgP uP c Wn m q entry) ≤ _
    rw [hz, ENNReal.ofReal_zero]
    exact zero_le
  · unfold torusFirstStepImageHistoryMass
    rw [dite_eq_right h0]
    rw [dite_eq_right h0] at h
    simpa only [mul_assoc] using h

private theorem history_output_tsum_le {I J O : Type*} [Fintype I] [Fintype J]
    [DecidableEq O] (U : Finset O) (v : J → O) (hv : Function.Injective v)
    (hU : Finset.univ.image v = U) (cst : ℝ≥0∞) (mass : I → O → ℝ≥0∞)
    (weight : (I ≃ J) → ℝ≥0∞)
    (h : ∀ σ, weight σ ≤ cst * ∏ j, mass j (v (σ j))) :
    (∑' σ, weight σ) ≤ cst * ∑' τ : I ≃ ↥U, ∏ j, mass j (τ j) := by
  simp only [tsum_fintype]
  calc
    _ ≤ ∑ σ : I ≃ J, cst * ∏ j, mass j (v (σ j)) := Finset.sum_le_sum fun σ _ => h σ
    _ = _ := by rw [← Finset.mul_sum, torusFirstStep_outputOrdering_sum_eq U v hv hU mass]

/-- The permutation sum depends on the output class of each retained leg
through its positive external image mass. -/
theorem torusFirstStep_permEntry_ordering_sum_le
    (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (Cg u CgP uP c Wn : ℝ) (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (U : Finset (Fin (2 * torusFirstStepSiteCount T)))
    (hq : Function.Injective (torusFirstStepImageRowGenerator T m q))
    (hU : Finset.univ.image (torusFirstStepImageRowGenerator T m q) = U)
    (ι : TorusFirstStepBBFHistoryIndex
      (firstTreeInputWordFamily (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1))
      (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2)) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let role := firstTreeChoiceRole (fun j => (label j).2) ι.1.val
    let slot (j : Fin (firstTreeRoleCount role .external)) :=
      label (firstTreeRoleExternalSlot role ι.1.property j)
    let v := torusFirstStepImageRowGenerator T m q
    let mass (j : Fin (firstTreeRoleCount role .external))
        (o : Fin (2 * torusFirstStepSiteCount T)) :=
      torusFirstStepExternalImageMassAt T L M D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) p hi (slot j) (torusFirstStepImageSiteEquiv T o)
    (∑' σ : Fin (firstTreeRoleCount role .external) ≃ Fin (m + 2),
      ENNReal.ofReal (torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi
        Cg u CgP uP c Wn m q ⟨ι.1, ι.2.1, ι.2.2, σ⟩)) ≤
      torusFirstStepImageHistoryMass T L M D y p hi Cg u CgP uP c Wn ι *
        ∑' τ : Fin (firstTreeRoleCount role .external) ≃ ↥U, ∏ j, mass j (τ j) := by
  intro n label role slot v mass
  let cst := torusFirstStepImageHistoryMass T L M D y p hi Cg u CgP uP c Wn ι
  let weight (σ : Fin (firstTreeRoleCount role .external) ≃ Fin (m + 2)) :=
    ENNReal.ofReal (torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi
      Cg u CgP uP c Wn m q ⟨ι.1, ι.2.1, ι.2.2, σ⟩)
  have hbound (σ : Fin (firstTreeRoleCount role .external) ≃ Fin (m + 2)) :
      weight σ ≤ cst * ∏ j, mass j (v (σ j)) :=
    torusFirstStep_permEntry_le_historyMass T L M D y p hi Cg u CgP uP c Wn m q ι σ
  exact history_output_tsum_le (I := Fin (firstTreeRoleCount role .external))
    (J := Fin (m + 2)) U v hq hU cst mass weight hbound

end TiltedIsing.Impl.RG
