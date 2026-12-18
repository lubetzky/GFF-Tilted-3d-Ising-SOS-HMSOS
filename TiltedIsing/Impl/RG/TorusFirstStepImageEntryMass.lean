-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotWeightedMajorant
public import TiltedIsing.Impl.RG.TorusFirstStepImageOutputBudget
public import TiltedIsing.Impl.RG.TorusFirstStepImageExternalBudget

/-! # Positive image mass of a marked entry

Separate the independent lifts of contraction lines and external legs.
Evaluate each external leg on the quotient generator of its output.
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped BigOperators Classical ENNReal

/-- The real absolute image sum is bounded by the product of the
individual positive line and leg masses. -/
theorem torusFirstStep_weightedImageProduct_le {A : Type*} {s t : ℕ}
    (d : ℝ) (hd : 0 ≤ d) (w : Fin s → A → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (f : Fin s → A → ℂ) (e : Fin t → A → ℂ) :
    ENNReal.ofReal (∑' x : (Fin s → A) × (Fin t → A),
      (d * ∏ i, w i (x.1 i)) * ‖(∏ i, f i (x.1 i)) * ∏ j, e j (x.2 j)‖) ≤
      ENNReal.ofReal d * (∏ i, ∑' a, ENNReal.ofReal (w i a * ‖f i a‖)) *
        ∏ j, ∑' a, ENNReal.ofReal ‖e j a‖ := by
  let a (i : Fin s) (x : A) := w i x * ‖f i x‖
  let b (j : Fin t) (x : A) := ‖e j x‖
  let g (x : (Fin s → A) × (Fin t → A)) :=
    d * ((∏ i, a i (x.1 i)) * ∏ j, b j (x.2 j))
  have he (x : (Fin s → A) × (Fin t → A)) :
      (d * ∏ i, w i (x.1 i)) * ‖(∏ i, f i (x.1 i)) * ∏ j, e j (x.2 j)‖ = g x := by
    simp only [g, a, b, norm_mul, norm_prod, Finset.prod_mul_distrib]
    ac_rfl
  have ha (i : Fin s) (x : A) : 0 ≤ a i x := mul_nonneg (hw i x) (norm_nonneg _)
  have hb (j : Fin t) (x : A) : 0 ≤ b j x := norm_nonneg _
  simp only [he]
  by_cases hg : Summable g
  · rw [ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg hd
        (mul_nonneg (Finset.prod_nonneg fun i _ => ha i (x.1 i))
          (Finset.prod_nonneg fun j _ => hb j (x.2 j)))) hg]
    have hc (x : (Fin s → A) × (Fin t → A)) :
        ENNReal.ofReal (g x) = ENNReal.ofReal d *
          ((∏ i, ENNReal.ofReal (a i (x.1 i))) * ∏ j, ENNReal.ofReal (b j (x.2 j))) := by
      dsimp only [g]
      rw [ENNReal.ofReal_mul hd, ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => ha i _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => ha i _),
        ENNReal.ofReal_prod_of_nonneg (fun j _ => hb j _)]
    change (∑' x, ENNReal.ofReal (g x)) ≤ _
    rw [tsum_congr hc]
    rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right,
      torusFirstStep_imageProduct_tsum (fun i x => ENNReal.ofReal (a i x)),
      torusFirstStep_imageProduct_tsum (fun j x => ENNReal.ofReal (b j x)), mul_assoc]
  · change ENNReal.ofReal (∑' x, g x) ≤ _
    rw [tsum_eq_zero_of_not_summable hg, ENNReal.ofReal_zero]
    exact zero_le

/-- The positive bound of one BBF term, with each external image sum
evaluated on the actual output generator. The remaining coefficient
depends only on the choice, tree and history. -/
theorem torusFirstStep_permEntry_liftedSlotMass_le
    (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (Cg u CgP uP c Wn : ℝ) (m : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) m)
    (ι : TorusFirstStepBBFPermIndex
      (firstTreeInputWordFamily (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1))
      (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) (m + 2)) :
  if h0 : firstTreeRoleCount (firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel
        (firstTreePatchWord fun v => (firstTreeCanonicalInputData L M (p v)).1) j).2) ι.1.val)
        .fastBlack - ι.2.1.val.toList.length = 0 then ENNReal.ofReal (torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi
      Cg u CgP uP c Wn m q ι) ≤ 0 else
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
  let h := ι.2.2.1.val
  let σ := ι.2.2.2
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let label := firstTreeInputSlotLabel (firstTreePatchWord n)
  let idx := firstTreePatchSlotIndex n
  let role := firstTreeChoiceRole (fun j => (label j).2) P
  let _a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (firstTreePatchWord n))
    (firstTreeBalancedRoleEnum role hbal)
  let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleBlackSlot role hbal i)
  let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
    idx (firstTreeRoleWhiteSlot role hbal j)
  let slot (j : Fin (firstTreeRoleCount role .external)) :=
    label (firstTreeRoleExternalSlot role hbal j)
  let vT := torusFirstStepImageRowGenerator T m q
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
  ENNReal.ofReal (torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi
    Cg u CgP uP c Wn m q ι) ≤
      ENNReal.ofReal Rres * (ENNReal.ofReal d *
        (∏ l, ∑' γ : torusFirstStepModePeriodLattice T,
          ENNReal.ofReal (w l γ *
            ‖torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ‖)) *
        ∏ j, torusFirstStepExternalImageMassAt T L M D y (1 / Real.sqrt D.cutoff.d.1)
          (1 * Real.sqrt D.cutoff.d.1) p hi (slot j)
            (torusFirstStepImageSiteEquiv T (vT (σ j)))) := by
  split
  · rename_i h0
    simp only [torusFirstStepPermEntryBoundLiftedSlots, dite_eq_left h0, ENNReal.ofReal_zero, le_refl]
  · rename_i h0
    intro hk k P hbal S h σ n label idx role a rowIx colIx slot vT ST K rowL colL Rc Scn ρc ρ Rres d w
    let f (l : Fin S.toList.length) (γ : torusFirstStepModePeriodLattice T) :=
      torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) γ
    let e (j : Fin (firstTreeRoleCount role .external)) (γ : torusFirstStepModePeriodLattice T) :=
      torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) p hi 0 (slot j) (torusFirstStepLegRep T m q (σ j)) γ
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image vT)
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (vT (σ j)) 1))
    let mass := ∑' x : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
        (Fin (firstTreeRoleCount role .external) → torusFirstStepModePeriodLattice T),
      (d * ∏ l, w l (x.1 l)) * ‖(∏ l, f l (x.1 l)) * ∏ j, e j (x.2 j)‖
    have hdef : torusFirstStepPermEntryBoundLiftedSlots T L M D y p hi
        Cg u CgP uP c Wn m q ι = ‖factor‖ * (mass * Rres) := by
      unfold torusFirstStepPermEntryBoundLiftedSlots
      rw [dite_eq_right h0]
    have hsign : ‖a.wickSign‖ = 1 := by
      obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
      rw [hε]
      exact firstTree_unitSign_norm ε
    have hfactor : ‖factor‖ ≤ 1 :=
      torusFirstStep_signedOutputFactor_norm_le_one (vT ∘ σ) _ a.wickSign hsign
        (contractionHistorySign h)
    have hd : 0 ≤ d := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    have hw (l : Fin S.toList.length) (γ : torusFirstStepModePeriodLattice T) :
        0 ≤ w l γ := Real.exp_nonneg _
    have hmass : 0 ≤ mass := tsum_nonneg fun x => mul_nonneg
      (mul_nonneg hd (Finset.prod_nonneg fun i _ => hw i (x.1 i))) (norm_nonneg _)
    have hE (j : Fin (firstTreeRoleCount role .external)) :
        (∑' γ, ENNReal.ofReal ‖e j γ‖) =
          torusFirstStepExternalImageMassAt T L M D y (1 / Real.sqrt D.cutoff.d.1)
            (1 * Real.sqrt D.cutoff.d.1) p hi (slot j) (torusFirstStepImageSiteEquiv T (vT (σ j))) :=
      (torusFirstStep_externalImageMassAt_rep T L M D y _ _ p hi (slot j)
        (torusFirstStepLegRep T m q (σ j))).trans
        (congrArg (torusFirstStepExternalImageMassAt T L M D y _ _ p hi (slot j))
          (torusFirstStepLegRep_quotient T m q (σ j)))
    have hsum := torusFirstStep_weightedImageProduct_le d hd w hw f e
    simp_rw [hE] at hsum
    rw [hdef, ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul hmass]
    have hfactor' : ENNReal.ofReal ‖factor‖ ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hfactor
    calc
      _ ≤ 1 * (ENNReal.ofReal mass * ENNReal.ofReal Rres) :=
        mul_le_mul_of_nonneg_right hfactor' bot_le
      _ ≤ _ := by
        rw [one_mul, mul_comm (ENNReal.ofReal mass)]
        exact mul_le_mul_of_nonneg_left hsum bot_le

end TiltedIsing.Impl.RG
