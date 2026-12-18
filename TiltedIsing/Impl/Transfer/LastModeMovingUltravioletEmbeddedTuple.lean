-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCollisionMass
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularTuple

/-! # Comparison with the embedded planar ultraviolet lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical ENNReal

/-- At a fixed regular canonical tuple and rooted cell, compare the torus
history sum with only its embedded planar lifts. The same node and support
weights control the regular comparison and the colliding-lift correction
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_embeddedTuple_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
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
    let Embedded := {Z : RootedLift // Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (witnessFirstStepPlanarVacuumCells
        ⟨m, fun i => firstBulkInputTranslation (Z.val i).val (p i)⟩ : Set HexCoord)}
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
      vacuum.blackVertex vacuum.whiteVertex, Summable (fun Z : Embedded => planar S h Z.val)) ∧
    ENNReal.ofReal (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories
      S.toList vacuum.blackVertex vacuum.whiteVertex, ‖torus S h - ∑' Z : Embedded, planar S h Z.val‖) ≤
      ENNReal.ofReal ((C₀ * (2 / η ^ 2) + 1) *
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        firstTreePatternTupleWeight support (fun v => ENNReal.ofReal (budget v))
          (fun u v => 2 * edge u v) id := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hbound := lastMode_movingVacuum_regularHistory_le_of_completedGram_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT β hβ ξ hξ Q m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words role q counts hbal f vacuum rows columns
    w ST K C ΦT ΦP root x cells hx RootedLift Embedded CP Γ support edge
  obtain ⟨hsymm, hrow, hsum⟩ :=
    lastMode_movingVacuum_historyRowMass_le_commonSupportTrees T L M p hi D
  refine ⟨hsymm, hrow, ?_⟩
  intro d c₀ η hc₀ hη planar torus B₀ reserve budget
  let B v (l : Fin (n v)) := if (patch v).IsWhiteInterior l then (1 : ℝ) else B₀
  let sizeBudget := ‖ΦT‖ *
    (∏ v, Real.exp (reserve * (rgPlanarPatternSize (p v).1 : ℝ))) *
    ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)
  let decay := (C₀ * (2 / η ^ 2) + 1) *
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
  have hreserve (v : Fin (m + 1)) :
      Real.exp (2 * a * (rgPlanarPatternSize (p v).1 : ℝ)) ≤
        Real.exp (reserve * (rgPlanarPatternSize (p v).1 : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le)
      (Nat.cast_nonneg _))
  have hterm (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length)
      (hh : h ∈ compatibleContractionHistories S.toList vacuum.blackVertex vacuum.whiteVertex) :
      Summable (fun Z : Embedded => planar S h Z.val) ∧
        ‖torus S h - ∑' Z : Embedded, planar S h Z.val‖ ≤ factor * lines S h := by
    have hcompat := (Finset.mem_filter.mp hh).2
    let rate := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    have hregular :
        Summable (planar S h) ∧ ‖torus S h - ∑' Z, planar S h Z‖ ≤
          (C₀ * (2 / η ^ 2) * rate) * sizeBudget * lines S h := by
      dsimp only [planar]
      simp_rw [lastMode_movingVacuumBBFSummand_dimension 0 d]
      exact hbound a ha haa A hT Q L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁ hweight
        hkernel hexponent (d := d) S hS h hcompat root x hx c₀ η hc₀ hη
    let good : Set RootedLift := {Z | Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (witnessFirstStepPlanarVacuumCells
        ⟨m, fun i => firstBulkInputTranslation (Z.val i).val (p i)⟩ : Set HexCoord)}
    let entry (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (columns j).1 l (columns j).2 * lastMode_movingFastPairImage T F z y
        ((patch (columns j).1).black l + (Z.val (columns j).1).val)
        ((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) 0
    have hprincipal (Z : RootedLift) :
        ΦT * torusFirstStepBBFCoordinateSummand (d := d) vacuum (entry Z) Fin.elim0 ∅ S h Fin.elim0 =
          planar S h Z := by
      dsimp only [planar]
      rw [lastMode_movingVacuumBBFSummand_dimension 0 d]
      exact lastMode_movingVacuum_principalTerm_eq A T hT Q L M w y hy₀ hy₁ hy₂ F z p hi hsmall
        (fun v => (Z.val v).val) Finset.univ hbal counts.2.1 vacuum S h
    let badTerm (Z : RootedLift) := if Z ∉ good then planar S h Z else 0
    have hB₀ : max 1 (3 * C₁.ordinaryMass / c₀) ≤ B₀ := max_le_max le_rfl
      (div_le_div_of_nonneg_right (le_max_left _ _) hc₀.le)
    have hbad := lastMode_movingVacuum_collidingHistory_le_of_matchedKernel F a ha.le
      A hT Q L M p hi hsmall cut y hy₀ hy₁ hy₂ z D a₁ hweight hkernel hexponent (d := d)
      S hS h hcompat root x hx c₀ B₀ hc₀ hB₀
    have hbad' : Summable (fun Z => ‖badTerm Z‖) ∧
        (∑' Z, ‖badTerm Z‖) ≤ rate *
          (‖ΦT‖ * (∏ v, Real.exp (2 * a * (rgPlanarPatternSize (p v).1 : ℝ))) *
            ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)) * lines S h := by
      let badPrincipal (Z : RootedLift) := if Z ∉ good then
        ΦT * torusFirstStepBBFCoordinateSummand (d := d) vacuum (entry Z) Fin.elim0 ∅ S h Fin.elim0
        else 0
      change Summable (fun Z => ‖badPrincipal Z‖) ∧ (∑' Z, ‖badPrincipal Z‖) ≤ _ at hbad
      simpa only [badPrincipal, hprincipal, badTerm] using hbad
    have hbadSum : (∑' Z : ↥goodᶜ, planar S h Z.val) = ∑' Z, badTerm Z := by
      rw [tsum_subtype]
      exact tsum_congr fun Z => by rw [Set.indicator_apply]; rfl
    have hsplit : (∑' Z, planar S h Z) =
        (∑' Z : Embedded, planar S h Z.val) + ∑' Z, badTerm Z := by
      rw [← hbadSum]
      exact (hregular.1.tsum_subtype_add_tsum_subtype_compl good).symm
    have hBnonneg : ∀ v l, 0 ≤ B v l := by
      intro v l
      dsimp only [B]
      split
      · exact zero_le_one
      · exact zero_le_one.trans (le_max_left _ _)
    have hGram₀ : 0 ≤ (Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun l _ => hBnonneg v l)
    have hlines₀ : 0 ≤ lines S h := Finset.prod_nonneg fun i _ =>
      tsum_nonneg fun γ => mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
    have hsizeLe :
        ‖ΦT‖ * (∏ v, Real.exp (2 * a * (rgPlanarPatternSize (p v).1 : ℝ))) *
            ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l) ≤ sizeBudget :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun v _ => hreserve v)) (norm_nonneg _))
        hGram₀
    refine ⟨hregular.1.comp_injective Subtype.val_injective, ?_⟩
    have hdiff : torus S h - (∑' Z : Embedded, planar S h Z.val) =
        (torus S h - ∑' Z, planar S h Z) + ∑' Z, badTerm Z := by rw [hsplit]; abel
    rw [hdiff]
    calc
      _ ≤ ‖torus S h - ∑' Z, planar S h Z‖ + ‖∑' Z, badTerm Z‖ := norm_add_le _ _
      _ ≤ (C₀ * (2 / η ^ 2) * rate) * sizeBudget * lines S h +
          rate * sizeBudget * lines S h :=
        add_le_add hregular.2 ((norm_tsum_le_tsum_norm hbad'.1).trans (hbad'.2.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsizeLe (Real.exp_nonneg _)) hlines₀)))
      _ = factor * lines S h := by dsimp only [factor, decay, rate]; ring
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
        vacuum.blackVertex vacuum.whiteVertex, ‖torus S h - ∑' Z : Embedded, planar S h Z.val‖) ≤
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
