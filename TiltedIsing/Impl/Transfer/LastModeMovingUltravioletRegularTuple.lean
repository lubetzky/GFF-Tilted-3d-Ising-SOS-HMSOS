-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompletedGram
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletHistorySum
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletNodeBudget
public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
import Mathlib.Tactic

/-! # Summing the regular moving ultraviolet vacuum comparison over forests -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical ENNReal

/-- The fully contracted BBF term does not depend on how many exterior
generators are available. The planar vacuum uses zero exterior generators
while the physical torus can retain a nonempty slow algebra. -/
theorem lastMode_movingVacuumBBFSummand_dimension
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ} (d d' : ℕ)
    (vacuum : GaussianOccurrenceFamily V (q + q + 0)) (C : Matrix (Fin q) (Fin q) ℂ)
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length) :
    torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0 =
      torusFirstStepBBFCoordinateSummand (d := d') vacuum C Fin.elim0 ∅ S h Fin.elim0 := by
  have hcoord (n : ℕ) : (monomialBasis n).coord ∅ 1 = 1 := by
    calc
      _ = (monomialBasis n).coord ∅ (monomialBasis n ∅) :=
        congrArg ((monomialBasis n).coord ∅) (monomialBasis_empty n).symm
      _ = 1 := by simp
  simp [torusFirstStepBBFCoordinateSummand, ExteriorAlgebra.ιMulti_zero_apply, hcoord]

private theorem movingVacuumNodeBudgets_product
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    {m : ℕ} (p : Fin (m + 1) → FirstTreeCanonicalInput) (det : Fin (m + 1) → ℂ)
    (c₀ B₀ reserve : ℝ) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let Φ := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
        det v)
    ‖Φ‖ * (∏ v, Real.exp (reserve * (rgPlanarPatternSize (p v).1 : ℝ))) *
        (Real.sqrt (1 + c₀ ^ 2) ^ (∑ v, n v) *
          ∏ v, ∏ l, if (patch v).IsWhiteInterior l then 1 else B₀) =
      ∏ v, lastMode_movingVacuumNodeBudget (patch v)
        (firstTreeCanonicalInputCoefficient Q w y (p v)) (det v) c₀ B₀ reserve := by
  intro n patch Φ
  have hn (v) : n v = rgPlanarPatternSize (p v).1 :=
    firstTreeCanonicalInputData_size L M (p v)
  dsimp only [Φ, lastMode_movingVacuumNodeBudget]
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    firstTreeCanonicalWordPhase_norm, Finset.prod_mul_distrib]
  rw [show (∏ v, Real.exp (reserve * (rgPlanarPatternSize (p v).1 : ℝ))) =
      ∏ v, Real.exp (reserve * (n v : ℝ)) by simp only [hn]]
  ring

/-- At a fixed regular canonical tuple and rooted cell, the absolute
history differences are bounded by a support-tree sum times one
coefficient and Gram budget for the whole tuple (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularTuple_le_of_matchedKernel
    (F : DressedDispersionSourceFastFamily) :
    ∃ a₀ C₀ Cg : ℝ, 0 < a₀ ∧ 0 < C₀ ∧ 0 < Cg ∧
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (_hT : T ∈ A.tori)
      {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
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
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
        (K v).det)
    let ΦP := ∏ v, firstTreeCanonicalWordPhase L M (p v) *
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
        (selectedPatchMatrix (patch v) w).det)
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
    let Γ := torusFirstStepModePeriodLattice T
    let support v := (firstTreePatchSupport (patch v)).image (quotientHex Γ)
    let edge := lastMode_movingVacuumSupportEdge D Γ
    (∀ u v, edge u v = edge v u) ∧
    (∀ u, (∑' v, edge u v) ≤ ENNReal.ofReal (4 * C₁.rowMass)) ∧
    ∀ (d : ℕ) (c₀ η : ℝ), 0 < c₀ → 0 < η →
    let planar (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length)
        (Z : RootedLift) := ΦP *
      torusFirstStepBBFCoordinateSummand (d := 0) vacuum (CP Z) Fin.elim0 ∅ S h Fin.elim0
    let torus (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length) :=
      ΦT * torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let reserve := 2 * a + η
    let budget v := lastMode_movingVacuumNodeBudget (patch v)
      (firstTreeCanonicalInputCoefficient Q w y (p v)) (K v).det c₀ B₀ reserve
    (∀ S ∈ wickSpanningTrees, ∀ h ∈ compatibleContractionHistories S.toList
      vacuum.blackVertex vacuum.whiteVertex, Summable (planar S h)) ∧
    ENNReal.ofReal (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories
      S.toList vacuum.blackVertex vacuum.whiteVertex, ‖torus S h - ∑' Z, planar S h Z‖) ≤
      ENNReal.ofReal (C₀ * (2 / η ^ 2) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        firstTreePatternTupleWeight support (fun v => ENNReal.ofReal (budget v))
          (fun u v => 2 * edge u v) id := by
  obtain ⟨a₀, C₀, Cg, ha₀, hC₀, hCg, hbound⟩ :=
    lastMode_movingVacuum_regularHistory_le_of_completedGram F
  refine ⟨a₀, C₀, Cg, ha₀, hC₀, hCg, ?_⟩
  intro a ha haa Ξ _ A T hT β hβ ξ hξ Q m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words role q counts hbal f vacuum rows columns
    w ST K C ΦT ΦP root x cells hx RootedLift CP Γ support edge
  obtain ⟨hsymm, hrow, hsum⟩ :=
    lastMode_movingVacuum_historyRowMass_le_commonSupportTrees T L M p hi D
  refine ⟨hsymm, hrow, ?_⟩
  intro d c₀ η hc₀ hη planar torus B₀ reserve budget
  let B v (l : Fin (n v)) := if (patch v).IsWhiteInterior l then (1 : ℝ) else B₀
  let sizeBudget := ‖ΦT‖ *
    (∏ v, Real.exp (reserve * (rgPlanarPatternSize (p v).1 : ℝ))) *
    ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)
  let decay := C₀ * (2 / η ^ 2) *
    Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
  let factor := decay * sizeBudget
  let mass (i j : Fin q) := ∑' γ : Γ,
    let b := firstBalanceBlackCentre (patch (columns j).1) (columns j).2 -
      torusFirstStepModeCoordinates (-(patch (rows i).1).white (rows i).2) + γ.val
    firstIntegrationTreeSpatialWeight C₁.rowExponent b * D.envelope b
  let lines (S : Finset (ForestPair (Fin (m + 1)))) (h : ContractionHistory q S.toList.length) :=
    ∏ i : Fin S.toList.length, mass
      ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
      ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
  have hterm (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length)
      (hh : h ∈ compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex) :
      Summable (planar S h) ∧ ‖torus S h - ∑' Z, planar S h Z‖ ≤ factor * lines S h := by
    have hcompat := (Finset.mem_filter.mp hh).2
    dsimp only [planar]
    simp_rw [lastMode_movingVacuumBBFSummand_dimension 0 d]
    exact hbound a ha haa A hT Q L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁ hweight
      hkernel hexponent (d := d) S hS h hcompat root x hx c₀ η hc₀ hη
  refine ⟨fun S hS h hh => (hterm S hS h hh).1, ?_⟩
  have hsize : sizeBudget = ∏ v, budget v :=
    movingVacuumNodeBudgets_product Q L M w y p (fun v => (K v).det) c₀ B₀ reserve
  have hnonneg (v) : 0 ≤ budget v :=
    lastMode_movingVacuumNodeBudget_nonneg _ _ _ _ _ _ (zero_le_one.trans (le_max_left _ _))
  have hdecay : 0 ≤ decay := by
    dsimp only [decay]
    positivity
  have hfactor : 0 ≤ factor := mul_nonneg hdecay
    (hsize.symm ▸ Finset.prod_nonneg fun v _ => hnonneg v)
  have hmul :
      (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList
        vacuum.blackVertex vacuum.whiteVertex, ‖torus S h - ∑' Z, planar S h Z‖) ≤
      factor * (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList
        vacuum.blackVertex vacuum.whiteVertex, lines S h) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun h hh => (hterm S hS h hh).2
  refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
  rw [ENNReal.ofReal_mul hfactor, show factor = decay * sizeBudget from rfl,
    ENNReal.ofReal_mul hdecay, hsize, ENNReal.ofReal_prod_of_nonneg (fun v _ => hnonneg v)]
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
  exact hsum

end TiltedIsing.Impl.Transfer
