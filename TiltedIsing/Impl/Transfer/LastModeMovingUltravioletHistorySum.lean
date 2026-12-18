-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletVacuumSlots
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletQuotientEdge
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedPatch
import TiltedIsing.Impl.RG.TorusFirstStepImageForest
import TiltedIsing.Impl.RG.FirstTreesSupportProducts
import Mathlib.Tactic

/-! # Summing the moving winding weights over canonical contractions -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann
open scoped Classical ENNReal

/-- The spatial edge in the moving vacuum tree sum. It is common to
all input tuples and formed from the moving first-step envelope. -/
@[expose] noncomputable def lastMode_movingVacuumSupportEdge
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (Γ : AddSubgroup HexCoord) (x y : QuotientHexVertex Γ) : ℝ≥0∞ :=
  (lastMode_movingUltravioletQuotientEdge_of_familyEnvelope D Γ).choose x.1 y.1

/-- The symmetric edge has a row mass uniform in the quotient and in
the input tuple. Both vertex colours are included in the quotient sum. -/
theorem lastMode_movingVacuumSupportEdge_bounds
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] :
    (∀ x y, lastMode_movingVacuumSupportEdge D Γ x y = lastMode_movingVacuumSupportEdge D Γ y x) ∧
    (∀ x, (∑' y, lastMode_movingVacuumSupportEdge D Γ x y) ≤ ENNReal.ofReal (4 * C.rowMass)) := by
  let hEdge := lastMode_movingUltravioletQuotientEdge_of_familyEnvelope D Γ
  let edge := hEdge.choose
  obtain ⟨hedgesymm, hrow, _⟩ := hEdge.choose_spec
  refine ⟨fun x y => hedgesymm x.1 y.1, ?_⟩
  intro x
  change (∑' y : (HexCoord ⧸ Γ) × Bool, edge x.1 y.1) ≤ _
  rw [ENNReal.tsum_prod (f := fun y (_ : Bool) => edge x.1 y)]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hrow' : (∑ y, edge x.1 y) ≤ ENNReal.ofReal (2 * C.rowMass) := by
    simpa only [tsum_fintype] using hrow x.1
  refine (mul_le_mul_of_nonneg_left hrow' bot_le).trans_eq ?_
  change (2 : ℝ≥0∞) * ENNReal.ofReal (2 * C.rowMass) = _
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Sum the actual lifted line masses of the regular vacuum estimate
over the finite compatible contraction histories. The resulting tree
sum has a common quotient row envelope. The original label colours
give injectivity in each of the two blocks even when different inputs
overlap (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_historyRowMass_le_commonSupportTrees
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {m : ℕ} (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun j => (label j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
      counts.2.1) f
    let rows i := (label (firstTreeRoleBlackSlot role hbal i)).1
    let columns j := (label (firstTreeRoleWhiteSlot role hbal j)).1
    let Γ := torusFirstStepModePeriodLattice T
    let X := QuotientHexVertex Γ
    let π := quotientHex Γ
    let support v := (firstTreePatchSupport (patch v)).image π
    let mass (i j : Fin q) := ∑' γ : Γ,
      let z := firstBalanceBlackCentre (patch (columns j).1) (columns j).2 -
        torusFirstStepModeCoordinates (-(patch (rows i).1).white (rows i).2) + γ.val
      firstIntegrationTreeSpatialWeight C.rowExponent z * D.envelope z
    let k := lastMode_movingVacuumSupportEdge D Γ
    (∀ x y, k x y = k y x) ∧ (∀ x, (∑' y, k x y) ≤ ENNReal.ofReal (4 * C.rowMass)) ∧
    ENNReal.ofReal (∑ S ∈ wickSpanningTrees (V := Fin (m + 1)),
      ∑ h ∈ compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex,
        ∏ i : Fin S.toList.length, mass
          ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
          ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))) ≤
      ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * k x y)
          (support (firstTreeLabelledParent S j)) (support j.succ) := by
  intro n patch words label role q counts hbal f vacuum rows columns Γ X π support mass
  let hEdge := lastMode_movingUltravioletQuotientEdge_of_familyEnvelope D Γ
  let edge := hEdge.choose
  have hentry := hEdge.choose_spec.2.2
  intro k
  have hk (x y : X) : k x y = edge x.1 y.1 := rfl
  obtain ⟨hsymm, hkrow⟩ := lastMode_movingVacuumSupportEdge_bounds D Γ
  refine ⟨hsymm, hkrow, ?_⟩
  let W : Matrix (Fin q) (Fin q) ℂ := fun i j => (mass i j : ℂ)
  have hm (i j) : 0 ≤ mass i j := tsum_nonneg fun _ =>
    mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
  have hcoord (u : HexVertex) :
      ((firstTreePatchVertexEquiv u).1 : HexCoord ⧸ Γ) =
        torusFirstStepModeQuotientEquiv T ((-u.1 : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) := by
    rw [torusFirstStepModeQuotientEquiv_mk] <;> rfl
  have hπ (v) : Set.InjOn π (firstTreePatchSupport (patch v) : Set HexVertex) := by
    rw [firstTreeCanonicalInputData_support L M (p v)]
    intro u hu w hw he
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
    have hmode := congrArg Prod.fst he
    change ((firstTreePatchVertexEquiv u').1 : HexCoord ⧸ Γ) =
      ((firstTreePatchVertexEquiv w').1 : HexCoord ⧸ Γ) at hmode
    rw [hcoord, hcoord] at hmode
    have hbase := (torusFirstStepModeQuotientEquiv T).injective hmode
    have hfirst : (u'.1 : HexCoord ⧸ rgPeriodLattice T.basis) = w'.1 := by
      apply neg_injective
      simpa only [QuotientAddGroup.mk_neg] using hbase
    have hsecond : u'.2 = w'.2 := congrArg (fun u : X => u.2) he
    exact congrArg firstTreePatchVertexEquiv (hi v hu' hw' (Prod.ext hfirst hsecond))
  let bslot := firstTreeRoleBlackSlot role hbal
  let wslot := firstTreeRoleWhiteSlot role hbal
  let site s := firstTreePatchLabelPosition patch (label s)
  let black := π ∘ site ∘ bslot
  let white := π ∘ site ∘ wslot
  have hslot := lastMode_movingVacuum_canonicalBBF_eq_fullHistories (d := 0) n 0
    (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) (fun _ => 0)
  have hrowOwn (i) : (rows i).1 = vacuum.blackVertex i := by
    simpa only [rows, label, Function.comp_apply, firstTreePatchSlotIndex, Equiv.apply_symm_apply] using
      hslot.1 i
  have hcolOwn (j) : (columns j).1 = vacuum.whiteVertex j := by
    simpa only [columns, label, Function.comp_apply, firstTreePatchSlotIndex, Equiv.apply_symm_apply] using
      hslot.2.1 j
  have hsite (s) : site s ∈ firstTreePatchSupport (patch (label s).1.1) := by
    rw [firstTreePatchSlotLabel_owner]
    exact firstTreePatchSlotPosition_mem patch s
  have hblack : ∀ i, black i ∈ support (vacuum.blackVertex i) := by
    intro i
    rw [← hrowOwn]
    exact Finset.mem_image.mpr ⟨_, hsite (bslot i), rfl⟩
  have hwhite : ∀ j, white j ∈ support (vacuum.whiteVertex j) := by
    intro j
    rw [← hcolOwn]
    exact Finset.mem_image.mpr ⟨_, hsite (wslot j), rfl⟩
  have hbcolor (i) : (label (bslot i)).2 = true :=
    firstTreeChoiceRole_black_colour _ _ _ (firstTreeRoleBlackSlot_role role hbal i)
  have hwcolor (j) : (label (wslot j)).2 = false :=
    firstTreeChoiceRole_white_colour _ _ _ (firstTreeRoleWhiteSlot_role role hbal j)
  have hinj {b : Fin q → Fin (Fintype.card (FirstTreeInputSlot words))} {c : Bool}
      (hb : Function.Injective b) (hc : ∀ i, (label (b i)).2 = c) :
      Function.Injective (fun i => ((label (b i)).1.1, π (site (b i)))) := by
    intro i j he
    have howner : (label (b i)).1.1 = (label (b j)).1.1 := congrArg Prod.fst he
    have hj := hsite (b j)
    rw [← howner] at hj
    have hpos := hπ (label (b i)).1.1 (hsite (b i)) hj (congrArg Prod.snd he)
    apply hb
    apply firstTreePatchSlotPosition_injOn patch c (hc i) (hc j)
    exact Prod.ext ((firstTreePatchSlotLabel_owner n (b i)).symm.trans
      (howner.trans (firstTreePatchSlotLabel_owner n (b j)))) hpos
  have hbInj : Function.Injective (fun i => (vacuum.blackVertex i, black i)) := by
    simp only [← hrowOwn]
    exact hinj (firstTreeRoleBlackSlot_injective role hbal) hbcolor
  have hwInj : Function.Injective (fun j => (vacuum.whiteVertex j, white j)) := by
    simp only [← hcolOwn]
    exact hinj (firstTreeRoleWhiteSlot_injective role hbal) hwcolor
  have hW (i j) : ENNReal.ofReal ‖W i j‖ ≤ k (black i) (white j) := by
    rw [hk]
    change ENNReal.ofReal ‖(mass i j : ℂ)‖ ≤ edge (black i).1 (white j).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm i j)]
    have hB : (black i).1 =
        (torusFirstStepModeCoordinates (-(patch (rows i).1).white (rows i).2) : HexCoord ⧸ Γ) := by
      simp only [black, Function.comp_apply, site, firstTreePatchLabelPosition, hbcolor, ite_true] <;> rfl
    have hW' : (white j).1 = (firstBalanceBlackCentre (patch (columns j).1) (columns j).2 : HexCoord ⧸ Γ) := by
      simp only [white, Function.comp_apply, site, firstTreePatchLabelPosition, hwcolor, Bool.false_eq_true,
        ite_false]
      rcases eq_or_ne ((patch (columns j).1).patch (columns j).2) none with h | h <;>
        simp [columns, wslot, π, quotientHex, firstTreePatchBlackPosition,
          firstTreePatchWhitePosition, firstBalanceBlackCentre, h]
    rw [hB, hW']
    exact hentry _ _
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (firstTreeEndpointSum_le_supportProducts vacuum.blackVertex vacuum.whiteVertex W black white support
      k hsymm hbInj hwInj hblack hwhite hW)
  unfold firstTreeEndpointSum
  apply Finset.sum_le_sum
  intro S _
  refine le_trans ?_ (firstTreeHistoryNormSum_le S.toList vacuum.blackVertex vacuum.whiteVertex W)
  unfold firstTreeHistoryNormSum
  apply Finset.sum_le_sum
  intro h _
  rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => hm _ _)
  intro i _
  rw [show W _ _ = (mass _ _ : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hm _ _)]

/-- The tuple history sum admits a symmetric edge with uniform row
mass, by the common support-tree estimate. -/
theorem lastMode_movingVacuum_historyRowMass_le_supportTrees
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {m : ℕ} (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun j => (label j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
      counts.2.1) f
    let rows i := (label (firstTreeRoleBlackSlot role hbal i)).1
    let columns j := (label (firstTreeRoleWhiteSlot role hbal j)).1
    let Γ := torusFirstStepModePeriodLattice T
    let X := QuotientHexVertex Γ
    let π := quotientHex Γ
    let support v := (firstTreePatchSupport (patch v)).image π
    let mass (i j : Fin q) := ∑' γ : Γ,
      let z := firstBalanceBlackCentre (patch (columns j).1) (columns j).2 -
        torusFirstStepModeCoordinates (-(patch (rows i).1).white (rows i).2) + γ.val
      firstIntegrationTreeSpatialWeight C.rowExponent z * D.envelope z
    ∃ k : X → X → ℝ≥0∞,
      (∀ x y, k x y = k y x) ∧ (∀ x, (∑' y, k x y) ≤ ENNReal.ofReal (4 * C.rowMass)) ∧
      ENNReal.ofReal (∑ S ∈ wickSpanningTrees (V := Fin (m + 1)),
        ∑ h ∈ compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex,
          ∏ i : Fin S.toList.length, mass
            ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
            ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))) ≤
        ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * k x y)
            (support (firstTreeLabelledParent S j)) (support j.succ) := by
  intros
  exact ⟨lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T),
    lastMode_movingVacuum_historyRowMass_le_commonSupportTrees T L M p hi D⟩

end TiltedIsing.Impl.Transfer
