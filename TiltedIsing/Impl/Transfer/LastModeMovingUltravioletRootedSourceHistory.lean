-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSignedHistory
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedPrincipalMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceRootGeometry
import Mathlib.Tactic

/-! # Signed source reevaluation on one rooted ultraviolet history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical

private theorem rootedSourceHistory_sub_le {I : Type*} (torus source : ℂ)
    (plane transported : I → ℂ) (M C d B : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hs : ‖source‖ ≤ M) (hp : Summable plane)
    (hkernel : ‖torus - ∑' i, plane i‖ ≤ C * d * B)
    (herror : Summable (fun i => ‖source - transported i‖ * ‖plane i‖) ∧
      (∑' i, ‖source - transported i‖ * ‖plane i‖) ≤ d * M * B) :
    Summable (fun i => transported i * plane i) ∧
      ‖source * torus - ∑' i, transported i * plane i‖ ≤ (C + 1) * d * (M * B) := by
  have hnorm : Summable (fun i => ‖(source - transported i) * plane i‖) := by
    simpa only [norm_mul] using herror.1
  have hdiff := hnorm.of_norm
  have hsP : Summable (fun i => source * plane i) := hp.mul_left _
  have hsub (i : I) : source * plane i - (source - transported i) * plane i =
      transported i * plane i := by ring
  have ht : Summable (fun i => transported i * plane i) :=
    (hsP.sub hdiff).congr hsub
  have hsplit : source * torus - (∑' i, transported i * plane i) =
      source * (torus - ∑' i, plane i) + ∑' i, (source - transported i) * plane i := by
    have hsum : (∑' i, (source - transported i) * plane i) =
        source * (∑' i, plane i) - ∑' i, transported i * plane i := by
      simp_rw [sub_mul, hsP.tsum_sub ht, tsum_mul_left]
    rw [hsum]
    ring
  refine ⟨ht, ?_⟩
  rw [hsplit]
  calc
    _ ≤ ‖source * (torus - ∑' i, plane i)‖ + ‖∑' i, (source - transported i) * plane i‖ :=
      norm_add_le _ _
    _ ≤ M * (C * d * B) + d * M * B := by
      rw [norm_mul]
      apply add_le_add
      · exact mul_le_mul hs hkernel (norm_nonneg _) hM
      · exact (norm_tsum_le_tsum_norm hnorm).trans (by simpa only [norm_mul] using herror.2)
    _ = _ := by ring

/-- Compare the two signed rows of a rooted history with source factors
evaluated on the physical lifts. On a jointly embedded short lift the
source coefficient agrees with the torus factor. The rest uses the
spatial reserve of the selected tree lines and the marked Gram bound.
The root remains fixed throughout the signed comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_rootedHistory_le_of_sourceTransport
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
    ∀ (ΦT ΦP : ℂ),
    ΦT * (∏ v, ∏ i, torusFirstStepSlotPhase y (patch v) 0 i true *
      torusFirstStepSlotPhase y (patch v) 0 i false) = ΦP →
    ∀ {d : ℕ} (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length),
      ContractionHistoryCompatible S.toList vacuum.blackVertex vacuum.whiteVertex h →
    ∀ (root : Fin (m + 1)) (x : HexCoord),
      let cells := (rgPlanarPatternSupportFinset (p root).1).image Prod.fst
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
        (fun v => v + (Z root).val) cells}
    let CP (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, selectedPatchMatrix (patch (columns j).1) w l (columns j).2 *
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates
            (((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) -
              ((patch (columns j).1).black l + (Z.val (columns j).1).val)))
    let planar (Z : RootedLift) := ΦP *
      torusFirstStepBBFCoordinateSummand (d := d) vacuum (CP Z) Fin.elim0 ∅ S h Fin.elim0
    let torus := ΦT * torusFirstStepBBFCoordinateSummand (d := d) vacuum C Fin.elim0 ∅ S h Fin.elim0
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let rowMass (i : Fin S.toList.length) :=
      ∑' γ : torusFirstStepModePeriodLattice T,
        let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
          torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
        firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
    ∀ (marks : Finset HexCoord),
      (∀ u ∈ marks, ‖jetShellSite (u - x)‖ < (T.scale : ℝ) / (24 * A.shapeConstant)) →
    ∀ (source : ℂ) (transported : RootedLift → ℂ) (Msrc I : ℝ),
    let good (Z : RootedLift) := Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((witnessFirstStepPlanarVacuumCells ⟨m, fun v => firstBulkInputTranslation (Z.val v).val (p v)⟩
        ∪ marks : Finset HexCoord) : Set HexCoord)
    ‖source‖ ≤ Msrc → 1 ≤ I →
    (∀ Z, ‖source - transported Z‖ ≤ I * Msrc) →
    (∀ Z, good Z → source = transported Z) →
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let B (v : Fin (m + 1)) (l : Fin (n v)) :=
      if (patch v).IsWhiteInterior l then (1 : ℝ) else B₀
    let budget := ‖ΦT‖ * (∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))) *
      ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l) * ∏ i, rowMass i
    Summable (fun Z => transported Z * planar Z) ∧
    ‖source * torus - ∑' Z, transported Z * planar Z‖ ≤
      ((C₀ * (2 / η ^ 2) + 1) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        (I * Msrc * budget) := by
  intro Cg a ha haa Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words role q counts hbal f vacuum rows columns
    w ST K C ΦT ΦP hpref d S hS h hcompat root x cells hx RootedLift CP planar torus row col rowMass
    marks hmarks source transported Msrc I good hsource hI habs hshort c₀ η hc₀ hη B₀ B budget
  have hMsrc : 0 ≤ Msrc := (norm_nonneg _).trans hsource
  let R := a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))
  let W (Z : RootedLift) := if good Z then 0 else Real.exp R
  let D₀ := Real.exp (-R)
  let C₀' := C₀ * (2 / η ^ 2)
  have hM : 0 ≤ I * Msrc := mul_nonneg (zero_le_one.trans hI) hMsrc
  have hW (Z : RootedLift) : 0 ≤ W Z := by unfold W; split <;> positivity
  have hWle (Z : RootedLift) :
      W Z ≤ (∏ v, Real.exp (2 * a * (rgPlanarPatternSize (p v).1 : ℝ))) *
        ∏ i, firstIntegrationSpatialWeight (2 * a)
          ((firstBalanceBlackCentre (patch (col i).1) (col i).2 -
              torusFirstStepModeCoordinates (Z.val (col i).1).val) -
            (torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) -
              torusFirstStepModeCoordinates (Z.val (row i).1).val)) := by
    by_cases hg : good Z
    · simp only [W, ite_eq_left hg]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
        (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    · obtain ⟨u, hu, he⟩ := (@Finset.mem_image HexCoord HexCoord
        (fun u v => Classical.propDecidable (u = v)) _ _ _).mp Z.property
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      have hslot := lastMode_movingVacuum_canonicalBBF_eq_fullHistories (d := d) n
        (torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y))
        (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) (fun _ => 0)
      have hrow (i) : (rows i).1 = vacuum.blackVertex i := hslot.1 i
      have hcol (j) : (columns j).1 = vacuum.whiteVertex j := hslot.2.1 j
      have hends (i : Fin S.toList.length) :
          s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2) := by
        simpa only [row, col, hrow, hcol] using
          contractionHistoryCompatible_get S.toList vacuum.blackVertex vacuum.whiteVertex h hcompat i
      simpa only [W, ite_eq_right hg, R] using
        (lastMode_movingVacuum_sourceChart_injOn_or_winding A hT L M p S hS Z.val a ha.le
          root v hv marks (fun u hu => by rw [he]; exact hmarks u hu) row col hends).resolve_left hg
  have hB₀ : max 1 (3 * C₁.ordinaryMass / c₀) ≤ B₀ := max_le_max le_rfl
    (div_le_div_of_nonneg_right (le_max_left _ _) hc₀.le)
  have hprincipal := lastMode_movingVacuum_weightedPrincipalHistory_le_of_matchedKernel
    F a ha.le A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z D a₁ hweight hkernel hexponent
    (d := d) S hS h hcompat root x hx ΦT W hW hWle c₀ B₀ hc₀ hB₀
  let entry (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    ∑ l, K (columns j).1 l (columns j).2 * lastMode_movingFastPairImage T F z y
      ((patch (columns j).1).black l + (Z.val (columns j).1).val)
      ((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) 0
  let g (Z : RootedLift) := W Z * ‖ΦT *
    torusFirstStepBBFCoordinateSummand (d := d) vacuum (entry Z) Fin.elim0 ∅ S h Fin.elim0‖
  have hg (Z : RootedLift) : g Z = W Z * ‖planar Z‖ := by
    unfold g
    exact congrArg (fun b : ℂ => W Z * ‖b‖)
      (lastMode_movingVacuum_principalTerm_eq_of_slotProduct
        A T hT L M w y hy₀ hy₁ hy₂ F z (d := d) p hi hsmall (fun v => (Z.val v).val)
        Finset.univ hbal counts.2.1 ΦT ΦP hpref vacuum S h)
  have hweighted : Summable (fun Z => W Z * ‖planar Z‖) ∧
      (∑' Z, W Z * ‖planar Z‖) ≤ budget := by
    refine ⟨hprincipal.1.congr hg, ?_⟩
    rw [← tsum_congr hg]
    refine hprincipal.2.trans ?_
    have hreserve := Finset.prod_le_prod₀
      (fun v (_ : v ∈ Finset.univ) => Real.exp_nonneg (2 * a * (rgPlanarPatternSize (p v).1 : ℝ)))
      (fun v _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hη.le) (Nat.cast_nonneg (rgPlanarPatternSize (p v).1))))
    dsimp only [budget]
    gcongr
    exact Finset.prod_nonneg (fun i _ => tsum_nonneg fun _ =>
      mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _))
  have hpoint (Z : RootedLift) : ‖source - transported Z‖ * ‖planar Z‖ ≤
      (D₀ * (I * Msrc)) * (W Z * ‖planar Z‖) := by
    by_cases hgood : good Z
    · rw [hshort Z hgood]
      simp [W, hgood]
    · have hd : D₀ * Real.exp R = 1 := by simp [D₀, ← Real.exp_add]
      rw [show W Z = Real.exp R from ite_eq_right hgood]
      have heq : (D₀ * (I * Msrc)) * (Real.exp R * ‖planar Z‖) =
          (I * Msrc) * ‖planar Z‖ := by rw [show
            (D₀ * (I * Msrc)) * (Real.exp R * ‖planar Z‖) =
              (D₀ * Real.exp R) * (I * Msrc) * ‖planar Z‖ by ring, hd, one_mul]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (habs Z) (norm_nonneg _)
  have hmaj := hweighted.1.mul_left (D₀ * (I * Msrc))
  have herror : Summable (fun Z => ‖source - transported Z‖ * ‖planar Z‖) :=
    hmaj.of_nonneg_of_le (fun _ => by positivity) hpoint
  have herror_le : (∑' Z, ‖source - transported Z‖ * ‖planar Z‖) ≤ D₀ * (I * Msrc) * budget := by
    refine (herror.tsum_le_tsum hpoint hmaj).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hweighted.2 (mul_nonneg (Real.exp_nonneg _) hM)
  have hkernel' := lastMode_movingVacuum_regularHistory_le_of_slotProduct_and_fastBounds F hfast
    a ha haa A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁ hweight hkernel hexponent
    ΦT ΦP hpref (d := d) S hS h hcompat root x hx c₀ η hc₀ hη
  have hrows₀ : ∀ i, 0 ≤ rowMass i := fun _ =>
    tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
  have hbudget : 0 ≤ budget := by
    unfold budget
    refine mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg
      fun _ _ => Real.exp_nonneg _)) (mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ =>
      Finset.prod_nonneg fun l _ => ?_))) (Finset.prod_nonneg fun i _ => hrows₀ i)
    dsimp only [B, B₀]
    split
    · exact zero_le_one
    · exact zero_le_one.trans (le_max_left _ _)
  have hkernel_le : ‖torus - ∑' Z, planar Z‖ ≤ C₀' * D₀ * budget := by
    let nodes := ‖ΦT‖ * (∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))) *
      (Real.sqrt (1 + c₀ ^ 2) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)
    change ‖torus - ∑' Z, planar Z‖ ≤ (C₀' * D₀) * (nodes * ∏ i, rowMass i)
    rw [← mul_assoc]
    simpa only [C₀', D₀, R, neg_mul, nodes, B₀, B] using hkernel'.2
  have hs : ‖source‖ ≤ I * Msrc :=
    hsource.trans (le_mul_of_one_le_left hMsrc hI)
  obtain ⟨hsum, hbound⟩ := rootedSourceHistory_sub_le torus source planar transported
    (I * Msrc) C₀' D₀ budget hM (by dsimp [C₀']; positivity [hfast.column_pos])
    (Real.exp_nonneg _) hbudget hs hkernel'.1 hkernel_le ⟨herror, herror_le⟩
  exact ⟨hsum, by simpa only [C₀', D₀, R, neg_mul] using hbound⟩

end TiltedIsing.Impl.Transfer
