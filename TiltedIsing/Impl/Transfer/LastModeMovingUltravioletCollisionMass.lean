-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularTuple
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumProjection
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCollisionReserve
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWeightedTreeLift
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarGram

/-! # The colliding planar BBF mass at the moving first integration -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical InnerProductSpace

/-- The mass of the principal BBF history on colliding rooted lifts has a
winding factor. Its residual determinant uses the moving planar Gram
vectors, and its selected lines use the same periodized row masses as the
regular comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_collidingHistory_le_of_matchedKernel
    (F : DressedDispersionSourceFastFamily) (a : ℝ) (ha : 0 ≤ a)
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape} (hT : T ∈ A.tori)
      {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)) :
    (∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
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
    let ΦT := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
        (K v).det)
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
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let rowMass (i : Fin S.toList.length) :=
      ∑' γ : torusFirstStepModePeriodLattice T,
        let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
          torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
        firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
    let entry (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (columns j).1 l (columns j).2 * lastMode_movingFastPairImage T F z y
        ((patch (columns j).1).black l + (Z.val (columns j).1).val)
        ((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) 0
    let collides (Z : RootedLift) := ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (witnessFirstStepPlanarVacuumCells
        ⟨m, fun i => firstBulkInputTranslation (Z.val i).val (p i)⟩ : Set HexCoord)
    let term (Z : RootedLift) := if collides Z then
      ΦT * torusFirstStepBBFCoordinateSummand (d := d) vacuum (entry Z) Fin.elim0 ∅ S h Fin.elim0
      else 0
    ∀ (c₀ B₀ : ℝ), 0 < c₀ → max 1 (3 * C₁.ordinaryMass / c₀) ≤ B₀ →
    let B (v : Fin (m + 1)) (l : Fin (n v)) :=
      if (patch v).IsWhiteInterior l then (1 : ℝ) else B₀
    Summable (fun Z => ‖term Z‖) ∧
      (∑' Z, ‖term Z‖) ≤
        Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (‖ΦT‖ * (∏ v, Real.exp (2 * a * (rgPlanarPatternSize (p v).1 : ℝ))) *
            ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)) *
          ∏ i, rowMass i := by
  intro hsmall cut y hy₀ hy₁ hy₂ z ι C₁ D a₁ hweight hkernel hExponent
    n patch words role q counts hbal f vacuum rows columns w ST K ΦT d S hS h hcompat root x cells hx
    RootedLift row col rowMass entry collides term c₀ B₀ hc₀ hB₀ B
  let P i := torusFirstTrees_projectPlanarPattern T (p i).1 (hi i)
  have hcut i := lastMode_movingVacuum_canonicalPatch_eq_cutOpen_of_small A hT L M
    (p i) (hi i) (hsmall i)
  choose u v hB hW _hpatch using hcut
  let V i := (rgPlanarPatternSupportFinset (p i).1).image Prod.fst
  have hchart i := torusFirstStep_planarPattern_neighbourChart_injOn A hT (p i).1 (hsmall i)
  have hb i j : blackVertex ((patch i).black j) ∈ rgPlanarPatternSupportFinset (p i).1 := by
    have hmem : firstTreePatchVertexEquiv (blackVertex ((patch i).black j)) ∈
        firstTreePatchSupport (patch i) :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [show patch i = (firstTreeCanonicalInputData L M (p i)).2.2 from rfl,
      firstTreeCanonicalInputData_support] at hmem
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hmem
    exact (firstTreePatchVertexEquiv.injective he) ▸ hw
  have hw i j : whiteVertex ((patch i).white j) ∈ rgPlanarPatternSupportFinset (p i).1 := by
    have hmem : firstTreePatchVertexEquiv (whiteVertex ((patch i).white j)) ∈
        firstTreePatchSupport (patch i) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [show patch i = (firstTreeCanonicalInputData L M (p i)).2.2 from rfl,
      firstTreeCanonicalInputData_support] at hmem
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hmem
    exact (firstTreePatchVertexEquiv.injective he) ▸ hw
  have hmem i l : (patch i).black l ∈ V i ∧ (patch i).white l ∈ V i :=
    ⟨Finset.mem_image.mpr ⟨_, hb i l, rfl⟩, Finset.mem_image.mpr ⟨_, hw i l, rfl⟩⟩
  have hcell : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (cells : Set HexCoord) :=
    (hchart root).mono Set.subset_union_left

  have hcutPatch i : ST i = torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i)
      (patch i) (hB i) (hW i) := _hpatch i
  have hK (i) : K i = rgTorusPatchMatrix
      (torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i))
      (torusEntropyPatches_actualBerezinPatchKernel T D.weights y) := by
    change rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y) = _
    rw [hcutPatch, hweight]
  have hslot := lastMode_movingVacuum_canonicalBBF_eq_fullHistories (d := d) n
    (torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y))
    (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) (fun _ => 0)
  have hrow i : (rows i).1 = vacuum.blackVertex i := hslot.1 i
  have hcol j : (columns j).1 = vacuum.whiteVertex j := hslot.2.1 j
  have hends (i : Fin S.toList.length) :
      s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2) := by
    simpa only [row, col, hrow, hcol] using
      contractionHistoryCompatible_get S.toList vacuum.blackVertex vacuum.whiteVertex h hcompat i
  let b i := fun j => (patch i).black j
  let sW i := fun j => (patch i).white j
  let b₀ i := firstBalanceBlackCentre (patch i)
  let w₀ i := fun j => torusFirstStepModeCoordinates (-sW i j)
  let delta (Z : RootedLift) (i : Fin S.toList.length) :=
      (b₀ (col i).1 (col i).2 - torusFirstStepModeCoordinates (Z.val (col i).1).val) -
        (w₀ (row i).1 (row i).2 - torusFirstStepModeCoordinates (Z.val (row i).1).val)
  let wt := firstIntegrationSpatialWeight (2 * a)
  let lines (Z : RootedLift) := ∏ i, wt (delta Z i) * ‖∑ l,
    K (col i).1 l (col i).2 * lastMode_movingFastPairImage T F z y
      (b (col i).1 l + (Z.val (col i).1).val) (sW (row i).1 (row i).2 + (Z.val (row i).1).val) 0‖
  have hline := lastMode_movingSelectedTreeLines_weightedMass_le_of_rootCell
    K F z y b sW b₀ w₀ rows columns S hS h root cells x hcell hx wt
    (fun _ => Real.exp_nonneg _) hends rowMass
  have hmass i := lastMode_movingSelectedColumn_weightedMass_le_of_familyEnvelope T
    (u (col i).1) (v (col i).1) (P (col i).1) (patch (col i).1) (hB _) (hW _)
    D a₁ F z hkernel y hy₀ hy₁ hy₂ (col i).2 (sW (row i).1 (row i).2)
    (V (col i).1) (hchart _) (fun _ _ l _ => hmem _ l) (2 * a) hExponent
  let imageMass (i : Fin S.toList.length) (γ : torusFirstStepModePeriodLattice T) :=
    wt (b₀ (col i).1 (col i).2 - w₀ (row i).1 (row i).2 + γ.val) *
      ‖∑ l, K (col i).1 l (col i).2 *
        lastMode_movingFastPairImage T F z y (b (col i).1 l) (sW (row i).1 (row i).2) γ‖
  have hl : Summable lines ∧ (∑' Z, lines Z) ≤ ∏ i, rowMass i := by
    refine hline (fun i => ?_) (fun i => ?_)
    · change Summable (imageMass i)
      unfold imageMass
      rw [hK (col i).1]
      exact (hmass i).1
    · change (∑' γ, imageMass i γ) ≤ rowMass i
      unfold imageMass
      rw [hK (col i).1]
      exact (hmass i).2
  have hcolInj : Function.Injective columns := by
    have hslots := firstTreeRoleWhiteSlot_injective role hbal
    intro i j he
    apply hslots
    have hposition : (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal i)).1 =
        (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal j)).1 := by
      simpa only [columns, firstTreePatchSlotIndex, Equiv.apply_symm_apply] using he
    have hcolour :
        (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal i)).2 =
          (firstTreeInputSlotLabel words (firstTreeRoleWhiteSlot role hbal j)).2 :=
      (firstTreeChoiceRole_white_colour _ _ _ (firstTreeRoleWhiteSlot_role role hbal i)).trans
        (firstTreeChoiceRole_white_colour _ _ _ (firstTreeRoleWhiteSlot_role role hbal j)).symm
    apply firstTreeInputWordFamily_position_injective words (firstTreePatchWord_nodup n)
    exact Prod.ext ((firstTreePatchSlotLabel_owner n _).symm.trans
      ((congrArg Sigma.fst hposition).trans (firstTreePatchSlotLabel_owner n _)))
      (Prod.ext hposition hcolour)

  let residual j := columns (contractionResidualWhite h j)
  have hresidual : Function.Injective residual :=
    fun _ _ he => (contractionResidualWhite h).injective (hcolInj he)
  have hslotB (s : Σ v, Fin (n v)) : 1 ≤ B s.1 s.2 := by
    dsimp only [B]
    split
    · exact le_rfl
    · exact (le_max_left _ _).trans hB₀
  have hcolumns : (∏ j, B (residual j).1 (residual j).2) ≤ ∏ v, ∏ l, B v l := by
    rw [← Fintype.prod_sigma (fun s : Σ v, Fin (n v) => B s.1 s.2)]
    let slotWeight (s : Σ v, Fin (n v)) := B s.1 s.2
    change (∏ j, slotWeight (residual j)) ≤ ∏ s, slotWeight s
    rw [← Finset.prod_image hresidual.injOn]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun s _ => zero_le_one.trans (hslotB s)) (fun s _ _ => hslotB s)
  let R := Real.sqrt (1 + c₀ ^ 2)
  have hR : 1 ≤ R :=
    (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg c₀])
  let G := R ^ (∑ v, n v) * ∏ v, ∏ l, B v l
  have hG : 0 ≤ G := mul_nonneg (pow_nonneg (zero_le_one.trans hR) _)
    (Finset.prod_nonneg fun v _ => Finset.prod_nonneg fun l _ => zero_le_one.trans (hslotB ⟨v,l⟩))
  have hdet (Z : RootedLift) :
      ‖∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S vacuum.blackVertex vacuum.whiteVertex (entry Z) s h).det‖ ≤ G := by
    obtain ⟨W, U, hrep, hWbound, hUbound⟩ :=
      lastMode_movingPrincipal_gram_of_familyKernel P u v patch hB hW (fun i _ => V i)
        (fun i _ => hchart i) (fun i _ _ _ l _ => hmem i l)
        F z D a₁ hkernel y hy₀ hy₁ hy₂ Z.val c₀ hc₀
    have he : entry Z = fun i j => ⟪W (rows i), U (columns j)⟫_ℂ := by
      ext i j
      dsimp only [entry]
      rw [hK (columns j).1]
      exact hrep (rows i) (columns j)
    rw [he]
    refine (firstTreeResidualIntegral_le S vacuum.blackVertex vacuum.whiteVertex
      (W ∘ rows) (U ∘ columns) h).trans ?_
    have hrowprod :
        (∏ j, ‖W (rows (contractionResidualBlack h j))‖) ≤ R ^ (∑ v, n v) := by
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hWbound _)).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← counts.2.2]
      exact pow_le_pow_right₀ hR (Nat.sub_le _ _)
    have hcolprod :
        (∏ j, ‖U (residual j)‖) ≤ ∏ v, ∏ l, B v l := by
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => (hUbound _).trans ?_)).trans hcolumns
      dsimp only [B]
      split
      · exact le_rfl
      · exact (le_max_right _ _).trans hB₀
    exact mul_le_mul hrowprod hcolprod
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
  have hunit (ε : ℤˣ) : ‖(ε : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or ε with e | e <;> simp [e]
  have hcoord : (monomialBasis d).coord ∅ 1 = 1 := by
    rw [← monomialBasis_empty d]
    simp
  obtain ⟨ε, hε⟩ := vacuum.wickSign_is_unit_sign
  let reserve := ∏ v, Real.exp (2 * a * (rgPlanarPatternSize (p v).1 : ℝ))
  let radius := a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))
  let factor := Real.exp (-radius) * (‖ΦT‖ * reserve * G)
  have hfactor : 0 ≤ factor := mul_nonneg (Real.exp_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)) hG)
  have hle (Z : RootedLift) : ‖term Z‖ ≤ factor * lines Z := by
    by_cases hcollision : collides Z
    · have hwinding := lastMode_movingVacuum_collidingLift_le_of_selectedLines
        A hT L M p S hS Z.val a ha row col hends hcollision
      have hwt (x : HexCoord) : wt x = Real.exp (2 * a * Real.sqrt ‖jetShellSite x‖) := by
        dsimp only [wt, firstIntegrationSpatialWeight, momentumNorm]
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [jetShellSite, pow_two]
      have hwinding' : (1 : ℝ) ≤ Real.exp (-radius) * (reserve * ∏ i, wt (delta Z i)) := by
        rw [← Real.exp_zero, ← neg_add_cancel radius, Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        simpa only [radius, reserve, hwt, delta, b₀, w₀, sW] using hwinding
      let lineNorm (i : Fin S.toList.length) := ‖entry Z
        ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
        ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))‖
      let lineProduct := ∏ i, lineNorm i
      have hline₀ : 0 ≤ lineProduct := Finset.prod_nonneg fun _ _ => norm_nonneg _
      have hterm : ‖term Z‖ ≤ ‖ΦT‖ * (lineProduct * G) := by
        simp only [term, ite_eq_left hcollision, torusFirstStepBBFCoordinateSummand,
          ExteriorAlgebra.ιMulti_zero_apply, hcoord, Finset.univ_eq_empty, Finset.prod_empty,
          mul_one, norm_mul, hε, hunit, one_mul,
          torusFirstStep_contractionCovarianceProduct_eq_selectedLines, norm_prod]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hdet Z) hline₀) (norm_nonneg _)
      have hsplit : lines Z = (∏ i, wt (delta Z i)) * lineProduct :=
        Finset.prod_mul_distrib
      calc
        ‖term Z‖ ≤ ‖ΦT‖ * (lineProduct * G) := hterm
        _ ≤ (Real.exp (-radius) * (reserve * ∏ i, wt (delta Z i))) *
            (‖ΦT‖ * (lineProduct * G)) :=
          le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (mul_nonneg hline₀ hG)) hwinding'
        _ = factor * lines Z := by rw [hsplit]; dsimp only [factor]; ring
    · have hlines₀ : 0 ≤ lines Z := by
        unfold lines
        exact Finset.prod_nonneg fun i _ =>
          mul_nonneg (Real.exp_nonneg (2 * a * Real.sqrt (momentumNorm
            ((delta Z i).1, (delta Z i).2)))) (norm_nonneg _)
      simp only [term, ite_eq_right hcollision, norm_zero]
      exact mul_nonneg hfactor hlines₀
  have hsum := (hl.1.mul_left factor).of_nonneg_of_le (fun Z => norm_nonneg (term Z)) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle (hl.1.mul_left factor)).trans ?_⟩
  rw [tsum_mul_left]
  simpa only [factor, radius, neg_mul, reserve, G, R] using
    mul_le_mul_of_nonneg_left hl.2 hfactor

end TiltedIsing.Impl.Transfer
