-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletVacuumSlots
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBound
public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotPhases
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPrincipal
import TiltedIsing.Impl.RG.HmsosRgAssemblyCounts
import TiltedIsing.Impl.RG.SelectedPatchTranslate
import Mathlib.Tactic

/-! # Signed vacuum histories with interaction and free-edge prefactors -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers
open scoped Classical

/-- The principal covariance transports arbitrary scalar prefactors whose
ratio is the full slot phase. This applies to a free source edge on its
one-edge thin chart as well as to an interaction (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_principalTerm_eq_of_slotProduct
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ A.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    {r d : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Z : Fin (r + 1) → HexCoord) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    ∀ (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))))),
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ (hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack),
    firstTreeRoleCount role .external = 0 →
    let q := firstTreeRoleCount role .fastBlack
    let row i := firstTreePatchEnum n (idx (firstTreeRoleBlackSlot role hbal i))
    let col j := firstTreePatchEnum n (idx (firstTreeRoleWhiteSlot role hbal j))
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (col j).1 l (col j).2 * lastMode_movingFastPairImage T F z y
        ((Sc (col j).1).black l + Z (col j).1)
        ((Sc (row i).1).white (row i).2 + Z (row i).1) 0
    let CP : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, selectedPatchMatrix (Sc (col j).1) w l (col j).2 *
        dressedSourceFastSpatialMatrixElement F z
          (torusFirstStepModeCoordinates
            (((Sc (row i).1).white (row i).2 + Z (row i).1) -
              ((Sc (col j).1).black l + Z (col j).1)))
    ∀ (ΦT ΦP : ℂ),
    ΦT * (∏ v, ∏ i, torusFirstStepSlotPhase y (Sc v) 0 i true *
      torusFirstStepSlotPhase y (Sc v) 0 i false) = ΦP →
    ∀ (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
      (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length),
    ΦT * torusFirstStepBBFCoordinateSummand (d := d) a CT Fin.elim0 ∅ S h Fin.elim0 =
      ΦP * torusFirstStepBBFCoordinateSummand (d := d) a CP Fin.elim0 ∅ S h Fin.elim0 := by
  intro n Sc label idx P role hbal hvac q row col K CT CP ΦT ΦP hpref a S h
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let gB (i : Fin q) := (τ (R ((Sc (row i).1).white (row i).2 + Z (row i).1)))⁻¹
  let gW (j : Fin q) := τ (R (Z (col j).1)) *
    torusFirstStepProjectedColumnPhase y (Sc (col j).1) (col j).2
  have hCT : CT = torusFirstStepImageGaugeMatrix gB gW CP := by
    ext i j
    change (∑ l, _) = gB i * (∑ l, _) * gW j
    rw [mul_comm _ (gW j), ← mul_assoc, mul_comm (gW j) (gB i), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [movingColumn_zeroImage_term T w F z y hy₀ hy₁ hy₂ (Sc (col j).1) (K (col j).1)
      (torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small A T hT L M
        (p (col j).1) (hi (col j).1) (hsmall (col j).1) w y hy₀ hy₁ hy₂)
      (Z (col j).1) ((Sc (row i).1).white (row i).2 + Z (row i).1) l (col j).2]
    dsimp only [gB, gW, τ, R]
    ring
  have hsign := torusFirstStep_bbfCoordinateSummand_gauge (d := d) a CP gB gW
    Fin.elim0 Fin.elim0 (fun _ => 1) ∅ S h Fin.elim0
  have hempty (g : Fin 0 → GeneratorSpace d) : g = Fin.elim0 := Subsingleton.elim _ _
  simp only [hempty, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at hsign
  letI : IsEmpty (Fin (firstTreeRoleCount role .external)) :=
    ⟨fun i => (Fin.cast hvac i).elim0⟩
  have hslots : (∏ i, gB i) * (∏ j, gW j) =
      ∏ v, ∏ k, torusFirstStepSlotPhase y (Sc v) 0 k true *
        torusFirstStepSlotPhase y (Sc v) 0 k false := by
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, gB, gW, τ, R, row, col,
      SelectedPatchSupport.translate] using
      torusFirstStep_bbfSlotPhase_prod y n (fun v => (firstTreeCanonicalInputData L M (p v)).2.1)
        Sc Z P hbal
  rw [hCT, hsign, ← mul_assoc, hslots, hpref]

/-- The signed summand of a regular canonical vacuum forest differs from
its rooted principal planar sum by the winding estimate with the
transported scalar prefactors. A tree on \(m+1\) nonempty
patterns leaves at least one residual pair. The upper bound on the
residual count comes from the full BBF slot count (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingVacuum_regularHistory_le_of_slotProduct_and_fastBounds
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
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    let B (v : Fin (m + 1)) (l : Fin (n v)) :=
        if (patch v).IsWhiteInterior l then (1 : ℝ)
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    Summable planar ∧
      ‖torus - ∑' Z, planar Z‖ ≤
        ((C₀ * (2 / η ^ 2)) *
          Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))) *
        (‖ΦT‖ * (∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))) *
          ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)) *
        ∏ i, rowMass i := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hbound := lastMode_movingVacuum_canonicalSignedDefect_le_of_matchedKernel_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweight hkernel hexponent n patch words role q counts hbal f vacuum rows columns
    w ST K C ΦT ΦP hpref d S hS h hcompat root x cells hx RootedLift CP planar torus row col rowMass
    c₀ η hc₀ hη B
  have hn (v) : n v = rgPlanarPatternSize (p v).1 := firstTreeCanonicalInputData_size L M (p v)
  have hnpos (v) : 0 < n v := (hn v).symm ▸ rgPlanarPatternSize_pos (p v).1
  have hq : q = ∑ v, n v := counts.2.2
  have hqmin : m + 1 ≤ q := by
    calc
      m + 1 = ∑ _ : Fin (m + 1), (1 : ℕ) := by simp
      _ ≤ ∑ v, n v := Finset.sum_le_sum fun v _ => hnpos v
      _ = q := hq.symm
  have hlen : S.toList.length + 1 = m + 1 := by
    simpa only [Finset.length_toList, Fintype.card_fin] using wickSpanningTrees_card hS
  let k := q - S.toList.length - 1
  have hk : k + 1 = q - S.toList.length := by dsimp only [k]; omega
  have hcount : (k + 1 : ℝ) ≤ ∑ v, (rgPlanarPatternSize (p v).1 : ℝ) := by
    have hqsize : q = ∑ v, rgPlanarPatternSize (p v).1 := by simpa only [hn] using hq
    have hnat : k + 1 ≤ ∑ v, rgPlanarPatternSize (p v).1 := by
      rw [hk, ← hqsize]
      exact Nat.sub_le _ _
    exact_mod_cast hnat
  have hslot := lastMode_movingVacuum_canonicalBBF_eq_fullHistories (d := d) n
    (torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y))
    (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) (fun _ => 0)
  have hcmp := hbound a ha haa A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    D a₁ hweight hkernel hexponent rows columns S hS h hk (d := d) vacuum hslot.1 hslot.2.1
    hcompat root ⟨0, hnpos root⟩ x hx c₀ η hc₀ hη hcount
  let entry (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    ∑ l, K (columns j).1 l (columns j).2 * lastMode_movingFastPairImage T F z y
      ((patch (columns j).1).black l + (Z.val (columns j).1).val)
      ((patch (rows i).1).white (rows i).2 + (Z.val (rows i).1).val) 0
  let g (Z : RootedLift) :=
    torusFirstStepBBFCoordinateSummand (d := d) vacuum (entry Z) Fin.elim0 ∅ S h Fin.elim0
  have hg : Summable g := hcmp.1
  have hP : HasSum planar (ΦT * ∑' Z, g Z) := by
    refine (hg.hasSum.mul_left ΦT).congr_fun fun Z => ?_
    symm
    exact lastMode_movingVacuum_principalTerm_eq_of_slotProduct A T hT L M w y hy₀ hy₁ hy₂ F z p hi hsmall
      (fun v => (Z.val v).val) Finset.univ hbal counts.2.1 ΦT ΦP hpref vacuum S h
  refine ⟨hP.summable, ?_⟩
  rw [hP.tsum_eq]
  dsimp only [torus]
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left hcmp.2 (norm_nonneg _)).trans ?_
  let residual (j : Fin (k + 1)) := columns (contractionResidualWhite h (finCongr hk j))
  let slotWeight (s : Σ v, Fin (n v)) := B s.1 s.2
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
  have hresidual : Function.Injective residual := fun _ _ he =>
    (finCongr hk).injective ((contractionResidualWhite h).injective (hcolInj he))
  have hB (s : Σ v, Fin (n v)) : 1 ≤ slotWeight s := by
    by_cases hInterior : (patch s.1).IsWhiteInterior s.2
    · simp [slotWeight, B, hInterior]
    · simp [slotWeight, B, hInterior]
  have hcolumns : (∏ j, slotWeight (residual j)) ≤ ∏ v, ∏ l, B v l := by
    rw [← Fintype.prod_sigma (fun s : Σ v, Fin (n v) => B s.1 s.2)]
    change _ ≤ ∏ s, slotWeight s
    rw [← Finset.prod_image hresidual.injOn]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun s _ => zero_le_one.trans (hB s)) (fun s _ _ => hB s)
  have hcount : k + 1 ≤ ∑ v, n v := by
    rw [← counts.2.2, hk]
    exact Nat.sub_le _ _
  have hrow : 1 ≤ Real.sqrt (1 + c₀ ^ 2) := by
    exact (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg c₀])
  have hrows :
      (∏ _ : Fin (k + 1), Real.sqrt (1 + c₀ ^ 2)) ≤
        (Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      pow_le_pow_right₀ hrow hcount
  have hslots := mul_le_mul hrows hcolumns
    (Finset.prod_nonneg fun j _ => zero_le_one.trans (hB (residual j))) (by positivity)
  have hm (i) : 0 ≤ rowMass i := tsum_nonneg fun _ =>
    mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
  let prefactor := (C₀ * (2 / η ^ 2)) *
    Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
  let reserve := ∏ v, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p v).1 : ℝ))
  let lines := ∏ i, rowMass i
  have hscale : 0 ≤ ‖ΦT‖ * (prefactor * reserve * lines) := by
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (by
      dsimp only [prefactor, reserve]
      positivity) (Finset.prod_nonneg fun i _ => hm i))
  change ‖ΦT‖ * (prefactor * reserve * lines *
    ((∏ _ : Fin (k + 1), Real.sqrt (1 + c₀ ^ 2)) * ∏ j, slotWeight (residual j))) ≤ _
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hslots hscale).trans_eq ?_
  change ‖ΦT‖ * (prefactor * reserve * lines) *
    ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l) =
      prefactor * (‖ΦT‖ * reserve *
        ((Real.sqrt (1 + c₀ ^ 2)) ^ (∑ v, n v) * ∏ v, ∏ l, B v l)) * lines
  ring

end TiltedIsing.Impl.Transfer
