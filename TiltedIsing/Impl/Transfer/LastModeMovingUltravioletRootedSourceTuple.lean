-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSignedHistory
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedPrincipalMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceRootGeometry
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSourceHistory
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularTuple
import Mathlib.Tactic

/-! # Summation over signed histories with a fixed physical source root -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical ENNReal

/-- Sum the signed source comparison over all forest and contraction
histories at a fixed physical root. Source factors can use different
values on each embedded lift. The coefficient budgets are per labelled
input and the forest sum keeps the original log factorial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_rootedTuple_le_of_sourceTransport
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (hT : T ∈ A.tori)
      {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)),
    (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * a ≤ C₁.rowExponent →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel words j).2) Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let counts := lastMode_movingVacuum_fullChoice_roleCounts n
    let hbal := counts.1
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) (firstTreeBalancedRoleEnum role hbal)
    let vacuum := cast (congrArg (fun t => GaussianOccurrenceFamily (Fin (m + 1)) (q + q + t))
      counts.2.1) f
    let rows i := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleBlackSlot role hbal i))
    let columns j := firstTreePatchEnum n (firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot role hbal j))
    let w := cut.cutoff.weights
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    ∀ (phase coeff : Fin (m + 1) → ℂ), (∀ v, ‖phase v‖ = 1) →
    ∀ (ΦP : ℂ),
    let ΦT := ∏ v, phase v * (coeff v / (K v).det)
    ΦT * (∏ v, ∏ i, torusFirstStepSlotPhase y (patch v) 0 i true *
      torusFirstStepSlotPhase y (patch v) 0 i false) = ΦP →
    ∀ (root : Fin (m + 1)) (x : HexCoord),
      let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun u v => Classical.propDecidable (u = v))
        (fun v => v + (Z root).val) cells}
    let CP (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, selectedPatchMatrix (patch (columns j).1) w l (columns j).2 *
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates
            (((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) -
              ((patch (columns j).1).black l + (Z.val (columns j).1).val)))
    ∀ (marks : Finset HexCoord),
      (∀ u ∈ marks, ‖jetShellSite (u - x)‖ < (T.scale : ℝ) / (24 * A.shapeConstant)) →
    ∀ (source : ℂ) (transported : RootedLift → ℂ) (sourceCost : Fin (m + 1) → ℝ)
      (I : ℝ),
    let good (Z : RootedLift) := Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((witnessFirstStepPlanarVacuumCells ⟨m, fun v => firstBulkInputTranslation (Z.val v).val (p v)⟩
        ∪ marks : Finset HexCoord) : Set HexCoord)
    let Msrc := ∏ v, sourceCost v
    (∀ v, 0 ≤ sourceCost v) →
    ‖source‖ ≤ Msrc → 1 ≤ I →
    (∀ Z, ‖source - transported Z‖ ≤ I * Msrc) →
    (∀ Z, good Z → source = transported Z) →
    ∀ (d : ℕ) (c₀ η : ℝ), 0 < c₀ → 0 < η →
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let budget v := lastMode_movingVacuumNodeBudget (patch v) (coeff v) (K v).det c₀ B₀ (2 * a + η)
    let support v := (firstTreePatchSupport (patch v)).image
      (quotientHex (torusFirstStepModePeriodLattice T))
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D (torusFirstStepModePeriodLattice T) u v
    let histories (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex
    let torus := (source * ΦT * ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S,
      torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0) /
        ((m + 1).factorial : ℂ)
    let planar (Z : RootedLift) :=
      (transported Z * ΦP * ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S,
        torusFirstStepBBFCoordinateSummand (d := d) vacuum (CP Z) Fin.elim0 ∅ S h Fin.elim0) /
          ((m + 1).factorial : ℂ)
    Summable planar ∧ ENNReal.ofReal ‖torus - ∑' Z, planar Z‖ ≤
      ENNReal.ofReal ((C₀ * (2 / η ^ 2) + 1) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        (ENNReal.ofReal I * firstTreePatternTupleWeight support
          (fun v => ENNReal.ofReal (sourceCost v * budget v)) edge id / ((m + 1).factorial : ℝ≥0∞)) := by
  intro Cg a ha haa Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words role q counts hbal f vacuum rows columns
    w ST K C phase coeff hphase ΦP ΦT hpref root x cells hx RootedLift CP
    marks hmarks source transported sourceCost I good Msrc hsource₀ hsource hI habs hshort
    d c₀ η hc₀ hη B₀ budget support edge histories torus planar
  let Γ := torusFirstStepModePeriodLattice T
  let decay := (C₀ * (2 / η ^ 2) + 1) *
    Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
  let mass (i j : Fin q) := ∑' γ : Γ,
    let b := firstBalanceBlackCentre (patch (columns j).1) (columns j).2 -
      torusFirstStepModeCoordinates (-(patch (rows i).1).white (rows i).2) + γ.val
    firstIntegrationTreeSpatialWeight C₁.rowExponent b * D.envelope b
  let lines (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length) :=
    ∏ i : Fin S.toList.length, mass
      ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
      ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
  let termT (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length) :=
    (source * ΦT) * torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0
  let termP (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length)
      (Z : RootedLift) :=
    (transported Z * ΦP) * torusFirstStepBBFCoordinateSummand (d := d) vacuum (CP Z)
      Fin.elim0 ∅ S h Fin.elim0
  let budgetProd := ∏ v, sourceCost v * budget v
  have hbudget :
      Msrc * (‖ΦT‖ * (∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))) *
        (Real.sqrt (1 + c₀ ^ 2) ^ (∑ v, n v) *
          ∏ v, ∏ l, if (patch v).IsWhiteInterior l then 1 else B₀)) = budgetProd := by
    have hn (v) : n v = rgPlanarPatternSize (p v).1 := firstTreeCanonicalInputData_size L M (p v)
    dsimp only [Msrc, ΦT, budget, budgetProd, lastMode_movingVacuumNodeBudget]
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_mul, hphase, one_mul, Finset.prod_mul_distrib]
    rw [show (∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))) =
      ∏ v, Real.exp ((2 * a + η) * (n v : ℝ)) by simp only [hn]]
    ring
  have hlocal (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length) (hh : h ∈ histories S) :
      Summable (termP S h) ∧
        ‖termT S h - ∑' Z, termP S h Z‖ ≤ (decay * (I * budgetProd)) * lines S h := by
    have H := lastMode_movingVacuum_rootedHistory_le_of_sourceTransport F hfast a ha haa A hT
      L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁ hweight hkernel hexponent
      ΦT ΦP hpref (d := d) S hS h (Finset.mem_filter.mp hh).2 root x hx marks hmarks
      source transported Msrc I hsource hI habs hshort c₀ η hc₀ hη
    simp only [← mul_assoc] at H
    refine ⟨H.1, H.2.trans_eq ?_⟩
    dsimp only [lines, mass, decay, Γ]
    rw [← hbudget]
    ring
  have hall : Summable (fun Z => ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S, termP S h Z) :=
    summable_sum fun S hS => summable_sum fun h hh => (hlocal S hS h hh).1
  have hTsum : torus = (∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S, termT S h) /
      ((m + 1).factorial : ℂ) := by simp only [torus, termT, Finset.mul_sum]
  have hPsum (Z : RootedLift) :
      planar Z = (∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S, termP S h Z) /
      ((m + 1).factorial : ℂ) := by simp only [planar, termP, Finset.mul_sum]
  refine ⟨(hall.div_const _).congr (fun Z => (hPsum Z).symm), ?_⟩
  have hnorm : ‖(∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S, termT S h) -
      ∑' Z, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S, termP S h Z‖ ≤
      ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories S, ‖termT S h - ∑' Z, termP S h Z‖ := by
    rw [Summable.tsum_finsetSum (fun S hS => summable_sum fun h hh => (hlocal S hS h hh).1)]
    rw [Finset.sum_congr rfl (fun S hS =>
      Summable.tsum_finsetSum (fun h hh => (hlocal S hS h hh).1)), ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    rw [← Finset.sum_sub_distrib]
    exact norm_sum_le _ _
  have hbound := hnorm.trans (Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun h hh =>
    (hlocal S hS h hh).2)
  simp only [← Finset.mul_sum] at hbound
  simp only [hTsum, hPsum, tsum_div_const, ← sub_div, norm_div, Complex.norm_natCast]
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos (m + 1))]
  rw [ENNReal.ofReal_natCast, ← mul_div_assoc]
  apply ENNReal.div_le_div_right
  refine (ENNReal.ofReal_le_ofReal hbound).trans ?_
  have hdecay : 0 ≤ decay := by dsimp only [decay]; positivity [hfast.column_pos]
  have hI₀ := zero_le_one.trans hI
  have hnode (v) : 0 ≤ sourceCost v * budget v := mul_nonneg (hsource₀ v)
    (lastMode_movingVacuumNodeBudget_nonneg _ _ _ _ _ _ (zero_le_one.trans (le_max_left _ _)))
  have hprod : 0 ≤ budgetProd := Finset.prod_nonneg fun v _ => hnode v
  rw [ENNReal.ofReal_mul (mul_nonneg hdecay (mul_nonneg hI₀ hprod)),
    ENNReal.ofReal_mul hdecay, ENNReal.ofReal_mul hI₀,
    ENNReal.ofReal_prod_of_nonneg (fun v _ => hnode v)]
  unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
  simp only [id_eq, ← Finset.mul_sum, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ bot_le
  let rows' i := (firstTreeInputSlotLabel words (firstTreeRoleBlackSlot role hbal i)).1
  let columns' j := (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal j)).1
  have hrows : rows = rows' := by
    funext i
    simp only [rows, rows', words, firstTreePatchSlotIndex, Equiv.apply_symm_apply]
  have hcolumns : columns = columns' := by
    funext j
    simp only [columns, columns', words, firstTreePatchSlotIndex, Equiv.apply_symm_apply]
  let mass' (i j : Fin q) := ∑' γ : Γ,
    let b := firstBalanceBlackCentre (patch (columns' j).1) (columns' j).2 -
      torusFirstStepModeCoordinates (-(patch (rows' i).1).white (rows' i).2) + γ.val
    firstIntegrationTreeSpatialWeight C₁.rowExponent b * D.envelope b
  have hmass : mass = mass' := by
    unfold mass mass'
    rw [hrows, hcolumns]
  dsimp only [lines]
  rw [hmass]
  exact (lastMode_movingVacuum_historyRowMass_le_commonSupportTrees T L M p hi D).2.2

end TiltedIsing.Impl.Transfer
