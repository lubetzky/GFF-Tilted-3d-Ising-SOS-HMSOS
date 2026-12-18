-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPrincipalMass
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedDiameterReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
import TiltedIsing.Impl.RG.TorusFirstStepImageOutputBudget
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPin
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarGram
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRowEnvelope
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWeightedExterior
import TiltedIsing.Impl.RG.FirstTreesGram
import Mathlib.Tactic

/-! # Source-path mass of the signed positive-degree principal history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical InnerProductSpace

set_option backward.isDefEq.respectTransparency false in
/-- The signed principal row of one selected BBF history has an absolute
mass over all exterior outputs with both the source-path and
output-diameter reserves retained.
Each possible slot assignment determines the output support. The bound
uses one residual Gram budget and the product of the individual line
and leg budgets, without a volume or permutation factor
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedPrincipal_sourcePathMass_le_of_rows
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r k d q : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (physical : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hphysical : ∀ v, (physical v).support = rgPlanarPatternSupportFinset (p v).1)
    (root : Fin (r + 1)) (c cD : ℝ) (hc : 0 ≤ c) (hcD : 0 ≤ cD)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (hout : Function.Injective out) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    ∀ (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
      (rows cols : Fin q → Σ v, Fin (n v))
      (slot : Fin (k + 1) → FirstTreePatchLabel n)
      (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (k + 1)))
      (S : Finset (ForestPair (Fin (r + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length),
    let row j := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm j))
    let col j := cols ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm j))
    (∀ j, s((row j).1, (col j).1) = s((S.toList.get j).1.1, (S.toList.get j).1.2)) →
    let Γ := rgPeriodLattice T.basis
    let b v j := (patch v).black j
    let w v j := (patch v).white j
    let o i := !(slot i).2
    let R := torusFirstStepModeCoordinates
    let W j (γ : Γ) := firstIntegrationSpatialWeight (c + 2 * cD)
      (hmsosSampledUVSelectedDisplacement patch 0 (row j) (col j) + torusFirstStepModeCoordinates γ.val)
    let tree (j : Fin S.toList.length) (γ : Γ) :=
      W j γ * ‖∑ i, K (col j).1 i (col j).2 *
        lastMode_movingFastPairImage T F z y (b (col j).1 i) (w (row j).1 (row j).2)
          (torusFirstStep_periodModeEquiv T γ)‖
    let base i := if (slot i).2 then R (-w (slot i).1.1 (slot i).1.2)
      else firstBalanceBlackCentre (patch (slot i).1.1) (slot i).1.2
    let legWeight i (x : HexCoord) := Real.exp (2 * cD * Real.sqrt (1 + ‖jetShellSite (base i - R (-x))‖))
    let leg (i : Fin (k + 1)) (x : HexCoord) :=
      legWeight i x * ‖lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (slot i) (o i) x 0 0‖
    ∀ (B : Fin S.toList.length → ℝ) (E : Fin (k + 1) → ℝ),
      (∀ j, Summable (tree j)) → (∀ j, (∑' γ, tree j γ) ≤ B j) →
      (∀ i, Summable (leg i)) → (∀ i, (∑' x, leg i x) ≤ E i) →
    let entry (Z : Fin (r + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T F z y
        (b (cols j).1 l + (Z (cols j).1).val) (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let residual Z := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (entry Z) s h).det
    ∀ G : ℝ, 0 ≤ G → (∀ Z, ‖residual Z‖ ≤ G) →
    let support := {U : Finset (Fin (2 * d)) // U.card = k + 1}
    ∀ (v : support → Fin (k + 1) → Fin (2 * d)),
      (∀ U, Function.Injective (v U)) → (∀ U, Finset.univ.image (v U) = U.val) →
    ∀ (pin : Fin (k + 1)),
    let I := (Fin (r + 1) → Γ) × {δ : Fin (k + 1) → Γ // δ pin = 0}
    let rep (x : HexCoord ⧸ Γ) := infraredTorusImageEquiv Γ (x, 0)
    let principal (U : support) (f : I) :=
      ∑ σ : Equiv.Perm (Fin (k + 1)),
        ((a.wickSign * (contractionHistorySign h : ℂ)) * (monomialBasis d).coord U.val
          (ExteriorAlgebra.ιMulti ℂ (k + 1) (fun j => Pi.single (v U (σ j)) 1))) *
          (contractionCovarianceProduct (entry f.1) h *
            ∏ j, lastModeUltravioletLiftedExternalEntry K D y cB cW b w (slot j)
              (out (v U (σ j))).2 (rep (out (v U (σ j))).1)
              (f.1 (slot j).1.1) (f.2.val (σ j))) * residual f.1
    let site (Z : Fin (r + 1) → Γ) v := (hmsosSampledUVTranslateInput
      (Z v - Z root : Γ).val (physical v)).support.image Prod.fst
    let cost (Z : Fin (r + 1) → Γ) :=
      (∏ j, Real.exp (c * Real.sqrt (finsetPairDist torusFirstStepHexNorm
        (site Z (row j).1) (site Z (col j).1) 0))) *
      ∏ v, Real.exp (c * Real.sqrt (finsetDiam torusFirstStepHexNorm (site Z v)))
    let weight (V : support) := Real.exp (cD * Real.sqrt
      (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        ((fun z => -torusFirstStepModeQuotientEquiv T z) ∘ Prod.fst ∘ out) V.val))
    (∀ V, Summable (fun f : I => (cost f.1 * weight V) * ‖principal V f‖)) ∧
      (∑ V, ∑' f : I, (cost f.1 * weight V) * ‖principal V f‖) ≤
        (G * ∏ v, Real.exp (c * Real.sqrt (torusFirstStepPatternDiam L M p v) +
          2 * cD * (rgPlanarPatternSize (p v).1 : ℝ))) *
          ((∏ j, B j) * ∏ j, E j) := by
  intro n patch K rows cols slot a S hS h row col hends Γ b w o R W tree base legWeight leg
    B E ht hBt hl hEl entry residual G hG hdet support v hv hU pin I rep principal site cost weight
  let reserve := ∏ v, Real.exp (c * Real.sqrt (torusFirstStepPatternDiam L M p v) +
    2 * cD * (rgPlanarPatternSize (p v).1 : ℝ))
  have hr : 0 ≤ reserve := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hc₀ (Z : Fin (r + 1) → Γ) : 0 ≤ cost Z := by unfold cost; positivity
  have hwgt (V : support) : 0 ≤ weight V := Real.exp_nonneg _
  let x (V : support) (σ : Equiv.Perm (Fin (k + 1))) (f : I) (j : Fin (k + 1)) :=
    rep (out (v V (σ j))).1 + (f.2.val (σ j)).val
  have hcost (V : support) (σ : Equiv.Perm (Fin (k + 1))) (f : I) :
      cost f.1 * weight V ≤
        reserve * (∏ j, W j (f.1 (row j).1 - f.1 (col j).1)) *
          ∏ j, legWeight j (x V σ f j - (f.1 (slot j).1.1).val) := by
    have he (j : Fin (k + 1)) :
        (x V σ f j : HexCoord ⧸ Γ) = (out (v V (σ j))).1 := by
      have hrep : (rep (out (v V (σ j))).1 : HexCoord ⧸ Γ) = (out (v V (σ j))).1 :=
        infraredTorusImageEquiv_quotient Γ _ 0
      change (QuotientAddGroup.mk' Γ) (_ + _) = _
      change (QuotientAddGroup.mk' Γ) (rep (out (v V (σ j))).1) = _ at hrep
      rw [map_add, hrep]
      exact add_eq_left.mpr ((QuotientAddGroup.eq_zero_iff _).mpr (f.2.val (σ j)).property)
    have hi : Finset.univ.image (v V ∘ σ) = V.val := by
      rw [← hU V, ← Finset.image_image, Finset.image_univ_of_surjective σ.surjective]
    have hd := lastModeOutputDiameter_image (torusFirstStepModePeriodLattice T)
      ((fun z => -torusFirstStepModeQuotientEquiv T z) ∘ Prod.fst ∘ out) (v V ∘ σ)
    rw [hi] at hd
    change lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
      (fun i => -torusFirstStepModeQuotientEquiv T (out i).1) V.val =
        finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T)
          (fun i => -torusFirstStepModeQuotientEquiv T (out (v V (σ i))).1) at hd
    unfold weight
    rw [show ((fun z => -torusFirstStepModeQuotientEquiv T z) ∘ Prod.fst ∘ out) =
      (fun i => -torusFirstStepModeQuotientEquiv T (out i).1) from rfl, hd]
    simpa only [he, reserve, W, legWeight, cost, site, base] using
      hmsosSampledUVSourcePath_outputDiameterWeight_le L M p physical hphysical f.1 root S hS
        row col hends slot (x V σ f) c cD hc hcD
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  have hsign : ‖a.wickSign‖ = 1 := hε ▸ firstTree_unitSign_norm ε
  let positive (U : support) (σ : Equiv.Perm (Fin (k + 1))) (f : I) :=
    if ∀ j, (out (v U (σ j))).2 = o j then
      (∏ j : Fin S.toList.length, W j (f.1 (row j).1 - f.1 (col j).1) *
        ‖entry f.1 ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm j))
          ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm j))‖) *
      (∏ j, legWeight j (x U σ f j - (f.1 (slot j).1.1).val) * ‖lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (slot j) (o j)
        (rep (out (v U (σ j))).1 + (f.2.val (σ j)).val) (f.1 (slot j).1.1) 0‖)
    else 0
  have hmain (U : support) (f : I) :
      (cost f.1 * weight U) * ‖principal U f‖ ≤ (G * reserve) * ∑ σ, positive U σ f := by
    unfold principal
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (hc₀ _) (hwgt _))).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    let φ j := lastModeUltravioletLiftedExternalEntry K D y cB cW b w (slot j)
      (out (v U (σ j))).2 (rep (out (v U (σ j))).1) (f.1 (slot j).1.1) (f.2.val (σ j))
    let L := contractionCovarianceProduct (entry f.1) h
    let sign := (a.wickSign * (contractionHistorySign h : ℂ)) * (monomialBasis d).coord U.val
        (ExteriorAlgebra.ιMulti ℂ (k + 1) (fun j => Pi.single (v U (σ j)) 1))
    change (cost f.1 * weight U) * ‖sign * (L * ∏ j, φ j) * residual f.1‖ ≤ _
    by_cases hvalid : ∀ j, (out (v U (σ j))).2 = o j
    · have hsign₁ : ‖sign‖ ≤ 1 :=
        torusFirstStep_signedOutputFactor_norm_le_one (v U ∘ σ) _ a.wickSign hsign (contractionHistorySign h)
      have hφ (j) : φ j = lastModeUltravioletLiftedExternalEntry K D y cB cW b w (slot j) (o j)
          (rep (out (v U (σ j))).1 + (f.2.val (σ j)).val) (f.1 (slot j).1.1) 0 := by
        unfold φ
        rw [hvalid j, lastMode_ultravioletLiftedExternalEntry_sub_period,
          lastMode_ultravioletLiftedExternalEntry_sub_period K D y cB cW b w _ _
            (rep (out (v U (σ j))).1 + (f.2.val (σ j)).val) (f.1 (slot j).1.1) 0]
        simp only [lastModeUltravioletLiftedExternalEntry, AddSubgroup.coe_sub, ZeroMemClass.coe_zero]
        rw [show rep (out (v U (σ j))).1 + ((f.2.val (σ j)).val - (f.1 (slot j).1.1).val) =
          rep (out (v U (σ j))).1 + (f.2.val (σ j)).val + (0 - (f.1 (slot j).1.1).val) by abel]
      calc
        _ ≤ (cost f.1 * weight U) * ((‖L‖ * ∏ j, ‖φ j‖) * G) := by
          simp only [norm_mul, norm_prod]
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            ((mul_le_mul_of_nonneg_right hsign₁ (by positivity)).trans_eq (one_mul _))
            (hdet _) (norm_nonneg _) (by positivity)) (mul_nonneg (hc₀ _) (hwgt _))
        _ ≤ (reserve * (∏ j, W j (f.1 (row j).1 - f.1 (col j).1)) *
              ∏ j, legWeight j (x U σ f j - (f.1 (slot j).1.1).val)) *
            ((‖L‖ * ∏ j, ‖φ j‖) * G) :=
          mul_le_mul_of_nonneg_right (hcost U σ f) (by positivity)
        _ = _ := by
          rw [show positive U σ f = _ from ite_eq_left hvalid]
          simp only [← hφ, L, torusFirstStep_contractionCovarianceProduct_eq_selectedLines,
            norm_prod, Finset.prod_mul_distrib, row, col, x]
          ac_rfl
    · obtain ⟨j, hj⟩ := not_forall.mp hvalid
      have hφ : φ j = 0 := lastMode_ultravioletLiftedExternalEntry_eq_zero_of_wrongColour
        K D y cB cW b w _ _ _ _ _ hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hφ]
      simp only [positive, ite_eq_right hvalid, mul_zero, zero_mul, norm_zero, le_refl]
  have hs := hmsosSampledUVPrincipalLines_le_of_rowMass S hS row col hends K F z D y cB cW b w
    slot o W legWeight (fun _ _ => Real.exp_nonneg _) (fun _ _ => Real.exp_nonneg _) out hout pin
    B E ht hBt hl hEl v hv hU
  have hs' : (∀ U, Summable (fun f : I => ∑ σ, positive U σ f)) ∧
      (∑ U, ∑' f : I, ∑ σ, positive U σ f) ≤ (∏ j, B j) * ∏ j, E j := by
    simpa only [positive, x] using hs
  have hsFinal (U : support) : Summable (fun f : I => (cost f.1 * weight U) * ‖principal U f‖) :=
    ((hs'.1 U).mul_left (G * reserve)).of_nonneg_of_le
      (fun f => mul_nonneg (mul_nonneg (hc₀ f.1) (hwgt U)) (norm_nonneg _)) (hmain U)
  refine ⟨hsFinal, ?_⟩
  calc
    _ ≤ ∑ U, (G * reserve) * ∑' f : I, ∑ σ, positive U σ f := by
      refine Finset.sum_le_sum fun U _ => ?_
      rw [← tsum_mul_left]
      exact (hsFinal U).tsum_le_tsum (hmain U) ((hs'.1 U).mul_left (G * reserve))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs'.2 (mul_nonneg hG hr)

/-- The lifted principal residual uses the same slotwise Gram costs as
its torus comparison. The actual interior columns retain their smaller
cost, including when every slot in a minor has been contracted
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedPrincipal_residual_le_of_familyKernel
    {V : Type*} [Fintype V] [LinearOrder V] {T : RGTorusShape} {n t : V → ℕ}
    (P : V → RGTorusPattern T) (u v : V → ℝ)
    (patch : ∀ i, SelectedPatchSupport (n i) (t i))
    (hB : ∀ i, Set.range (patch i).black = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).black)
    (hW : ∀ i, Set.range (patch i).white = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).white)
    (chart : (i : V) → Fin (n i) → Finset HexCoord)
    (hchart : ∀ i j, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((chart i j : Set HexCoord) ∪ ((chart i j).biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (hmem : ∀ i j h, (patch i).patch j = some h →
      ∀ l, (patch i).patch l = some h → (patch i).black l ∈ chart i j ∧ (patch i).white l ∈ chart i j)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (a : ι)
    (hkernel : ∀ x, D.covariance.kernel a x = dressedSourceFastSpatialMatrixElement F z x)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (c₀ Cg : ℝ) (hc₀ : 0 < c₀) {q : ℕ}
    (rows cols : Fin q → Σ i, Fin (n i)) (b w : Fin q → V)
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length) :
    let ST i := torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T D.weights y)
    let entry (Z : V → rgPeriodLattice T.basis) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T F z y
        ((patch (cols j).1).black l + (Z (cols j).1).val)
        ((patch (rows i).1).white (rows i).2 + (Z (rows i).1).val) 0
    let R := Real.sqrt (1 + c₀ ^ 2)
    let B (j : Fin (q - S.toList.length)) :=
      let col := cols (contractionResidualWhite h j)
      if (patch col.1).IsWhiteInterior col.2 then 1 else max 1 (max (3 * C.ordinaryMass) Cg / c₀)
    ∀ Z, ‖∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w (entry Z) s h).det‖ ≤
        (∏ _ : Fin (q - S.toList.length), R) * ∏ j, B j := by
  intro ST K entry R B Z
  obtain ⟨W, V₀, hrep, hrow, hcol⟩ := lastMode_movingPrincipal_gram_of_familyKernel P u v patch hB hW
    chart hchart hmem F z D a hkernel y hy₀ hy₁ hy₂ Z c₀ hc₀
  rw [show entry Z = fun i j => ⟪W (rows i), V₀ (cols j)⟫_ℂ from Matrix.ext fun i j => hrep _ _]
  refine (firstTreeResidualIntegral_le S b w (W ∘ rows) (V₀ ∘ cols) h).trans ?_
  unfold firstTreeResidualGramWeight
  apply mul_le_mul
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hrow _)
  · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => (hcol _).trans ?_)
    dsimp only [Function.comp_apply, B]
    split
    · exact le_rfl
    · exact (div_le_div_of_nonneg_right (le_max_left _ _) hc₀.le).trans (le_max_right _ _)
  · exact Finset.prod_nonneg fun _ _ => norm_nonneg _
  · exact Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _

/-- The fast line and the two exterior rows of the lifted principal
history use the original matched row envelopes. The argument uses the
selected patch column and its own physical centre (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedPrincipal_columnRows_le_of_matchedKernel
    {T : RGTorusShape} (P : RGTorusPattern T) (u v : ℝ)
    {n t : ℕ} (patch : SelectedPatchSupport n t)
    (hB : Set.range patch.black = (torusEntropyPatches_cutOpenSelectedPattern T u v P).black)
    (hW : Set.range patch.white = (torusEntropyPatches_cutOpenSelectedPattern T u v P).white)
    (V : Finset HexCoord) (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
        (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)))
    (j : Fin n) (hmem : ∀ h, patch.patch j = some h →
      ∀ l, patch.patch l = some h → patch.black l ∈ V ∧ patch.white l ∈ V)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (a : ι)
    (hkernel : ∀ x, D.covariance.kernel a x = dressedSourceFastSpatialMatrixElement F z x)
    (cut : TorusFirstStepCutoff) (hw : D.weights = cut.cutoff.weights)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (x : HexCoord) (c cD : ℝ) (hc : c ≤ C.rowExponent) (hcD : 0 ≤ cD)
    (rB rW : ℝ) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (hExt : Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
      ‖firstIntegrationExternalKernel cut.cutoff.weights
        cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖)) :
    let ST := torusEntropyPatches_quotientPatchSupport T u v P patch hB hW
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let δ := firstBalanceBlackCentre patch j - torusFirstStepModeCoordinates (-x)
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let mass (γ : Γ) := firstIntegrationSpatialWeight c (δ + (torusFirstStep_periodModeEquiv T γ).val) *
      ‖∑ i, K i j * lastMode_movingFastPairImage T F z y (patch.black i) x (torusFirstStep_periodModeEquiv T γ)‖
    let B := ∑' γ : Γm, firstIntegrationTreeSpatialWeight C.rowExponent (δ + γ.val) * D.envelope (δ + γ.val)
    let external (o : Bool) (x : HexCoord) :=
      if o then ((rW * Real.sqrt cut.cutoff.d.1 : ℝ) : ℂ) *
        lastModeUltravioletPlanarExternal cut y (patch.white j) x
      else ∑ i, K i j * (-(rB / Real.sqrt cut.cutoff.d.1 : ℝ) : ℂ) *
        lastModeUltravioletPlanarExternal cut y x (patch.black i)
    let R := torusFirstStepModeCoordinates
    let base (o : Bool) := if o then R (-patch.white j) else firstBalanceBlackCentre patch j
    let weighted (o : Bool) (x : HexCoord) :=
      Real.exp (2 * cD * Real.sqrt (1 + ‖jetShellSite (base o - R (-x))‖)) * ‖external o x‖
    let E (o : Bool) :=
      Real.exp (2 * cD) *
        (if o then firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) rW
        else firstNodeBlackExternalCost patch cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) rB j)
    Summable mass ∧ (∑' γ, mass γ) ≤ B ∧
      ∀ o, Summable (weighted o) ∧ (∑' x, weighted o x) ≤ E o := by
  intro ST K δ Γ Γm mass B external R base weighted E
  obtain ⟨hs, hbound⟩ := lastMode_movingSelectedColumn_weightedMass_le_of_familyEnvelope T u v P patch
    hB hW D a F z hkernel y hy₀ hy₁ hy₂ j x V hchart hmem c hc
  simp only [hw] at hs hbound
  refine ⟨(torusFirstStep_periodModeEquiv T).summable_iff.mpr hs,
    ((torusFirstStep_periodModeEquiv T).tsum_eq _).le.trans hbound, ?_⟩
  intro o
  have h := lastMode_ultravioletLiftedExterior_weightedRows_le cut u v P patch hB hW
    y hy₀ hy₁ hy₂ j V hchart hmem (2 * cD) (by positivity) rB rW hrB hrW hExt o (!o)
  have hsite (x : HexCoord) : ‖jetShellSite x‖ = momentumNorm (x.1, x.2) := by
    simp [jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
  have hrev (u v : HexCoord) :
      momentumNorm (-u.1 + v.1, -u.2 + v.2) = momentumNorm (u.1 - v.1, u.2 - v.2) := by
    unfold momentumNorm
    congr 1
    ring
  cases o <;> simpa [weighted, external, base, E, R, K, ST, hsite, hrev, map_sub,
    map_neg, sub_neg_eq_add, neg_sub] using And.intro h.1 h.2.1

end TiltedIsing.Impl.Transfer

end
