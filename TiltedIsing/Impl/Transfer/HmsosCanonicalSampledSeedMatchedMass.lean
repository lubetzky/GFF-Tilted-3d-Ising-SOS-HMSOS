-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedSelectedMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalChoiceSignedMass
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalChart
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletJointWinding
import Mathlib.Tactic

/-! # Absolute mass on a regular positive-degree matched fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- The principal row uses the same all-output Gram, line and exterior
budgets as the signed winding comparison on the matched covariance.
The spatial reserve also pays for translating the physical source and
excluding colliding input lifts (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSelectedPrincipal_sourcePathMass_le_of_matchedKernel
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : RGTorusShape) (hT : T ∈ A.tori) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r k d q : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (physical : Fin (r + 1) → TorusFirstTreesPlanarInput)
    (hphysical : ∀ v, (physical v).support = rgPlanarPatternSupportFinset (p v).1)
    (root : Fin (r + 1)) (c cD : ℝ) (hc : 0 ≤ c) (hcD : 0 ≤ cD)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (a₁ : ι)
    (hweights : D.weights = cut.cutoff.weights)
    (hkernel : ∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x)
    (hExponent : c + 2 * cD ≤ C.rowExponent)
    (rB rW : ℝ) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (hf : Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
      ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖))
    (c₀ Cg : ℝ) (hc₀ : 0 < c₀)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (hout : Function.Injective out) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let cB := rB / Real.sqrt cut.cutoff.d.1
    let cW := rW * Real.sqrt cut.cutoff.d.1
    ∀ (rows cols : Fin q → Σ v, Fin (n v))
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
    let B i := ∑' γ : torusFirstStepModePeriodLattice T,
      let z := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
        torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
      firstIntegrationTreeSpatialWeight C.rowExponent z * D.envelope z
    let E i := Real.exp (2 * cD) *
      (if (slot i).2 then
        firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) rW
      else firstNodeBlackExternalCost (patch (slot i).1.1) cut.cutoff.weights cut.profile.toFun
        cut.cutoff.d.1 (2 * cD) rB (slot i).1.2)
    let entry (Z : Fin (r + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T F z y
        (b (cols j).1 l + (Z (cols j).1).val) (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let residual Z := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex (entry Z) s h).det
    let G := (∏ _ : Fin (q - S.toList.length), Real.sqrt (1 + c₀ ^ 2)) *
      ∏ j : Fin (q - S.toList.length),
        let col := cols (contractionResidualWhite h j)
        if (patch col.1).IsWhiteInterior col.2 then 1
        else max 1 (max (3 * C.ordinaryMass) Cg / c₀)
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
            ∏ j, lastModeUltravioletLiftedExternalEntry K cut y cB cW b w (slot j)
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
  intro n patch K cB cW rows cols slot occ S hS h row col hends Γ b w B E entry residual G
    support enum henum hU pin I rep principal site cost weight
  let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
  choose u v hB hW hpatch using fun i =>
    lastMode_movingVacuum_canonicalPatch_eq_cutOpen_of_small A hT L M (p i) (hi i) (hsmall i)
  let V i := (rgPlanarPatternSupportFinset (p i).1).image Prod.fst
  have hchart i := torusFirstStep_planarPattern_neighbourChart_injOn A hT (p i).1 (hsmall i)
  have hb i j : blackVertex ((patch i).black j) ∈ rgPlanarPatternSupportFinset (p i).1 := by
    have hmem : firstTreePatchVertexEquiv (blackVertex ((patch i).black j)) ∈
        firstTreePatchSupport (patch i) :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [show patch i = (firstTreeCanonicalInputData L M (p i)).2.2 from rfl,
      firstTreeCanonicalInputData_support] at hmem
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hmem
    exact (firstTreePatchVertexEquiv.injective he) ▸ hx
  have hw i j : whiteVertex ((patch i).white j) ∈ rgPlanarPatternSupportFinset (p i).1 := by
    have hmem : firstTreePatchVertexEquiv (whiteVertex ((patch i).white j)) ∈
        firstTreePatchSupport (patch i) :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    rw [show patch i = (firstTreeCanonicalInputData L M (p i)).2.2 from rfl,
      firstTreeCanonicalInputData_support] at hmem
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hmem
    exact (firstTreePatchVertexEquiv.injective he) ▸ hx
  have hmem i j : (patch i).black j ∈ V i ∧ (patch i).white j ∈ V i :=
    ⟨Finset.mem_image.mpr ⟨_, hb i j, rfl⟩, Finset.mem_image.mpr ⟨_, hw i j, rfl⟩⟩
  have hST i : torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i)
      (patch i) (hB i) (hW i) = torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i) :=
    (hpatch i).symm
  have hG : 0 ≤ G := by
    unfold G
    apply mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.prod_nonneg fun j _ => ?_)
    dsimp only
    split
    · exact zero_le_one
    · exact zero_le_one.trans (le_max_left _ _)
  have hres (Z) : ‖residual Z‖ ≤ G := by
    have H := hmsosSampledUVSelectedPrincipal_residual_le_of_familyKernel P u v patch hB hW
      (fun i _ => V i) (fun i _ => hchart i) (fun i _ _ _ j _ => hmem i j)
      F z D a₁ hkernel y hy₀ hy₁ hy₂ c₀ Cg hc₀ rows cols occ.blackVertex occ.whiteVertex S h Z
    simpa only [hST, hweights, residual, entry, K, b, w, G] using H
  have hdisp i : hmsosSampledUVSelectedDisplacement patch 0 (row i) (col i) =
      firstBalanceBlackCentre (patch (col i).1) (col i).2 -
        torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) := by
    rw [sampledUVSelectedDisplacement_eq]
    simp only [Pi.zero_apply, sub_self, map_zero, add_zero, map_neg]
    unfold firstBalanceBlackCentre
    have hneg (x : HexCoord) : selectedPatchFourierCoord (-x) = -torusFirstStepModeCoordinates x := by
      ext <;> simp [selectedPatchFourierCoord, torusFirstStepModeCoordinates]
    split <;> simp only [hneg] <;> abel
  let W i (γ : Γ) := firstIntegrationSpatialWeight (c + 2 * cD)
    (hmsosSampledUVSelectedDisplacement patch 0 (row i) (col i) + torusFirstStepModeCoordinates γ.val)
  let tree i (γ : Γ) := W i γ * ‖∑ j, K (col i).1 j (col i).2 *
    lastMode_movingFastPairImage T F z y (b (col i).1 j) (w (row i).1 (row i).2)
      (torusFirstStep_periodModeEquiv T γ)‖
  have hRow i : Summable (tree i) ∧ (∑' γ, tree i γ) ≤ B i := by
    have H := hmsosSampledUVSelectedPrincipal_columnRows_le_of_matchedKernel (P (col i).1)
      (u (col i).1) (v (col i).1) (patch (col i).1) (hB _) (hW _) (V _) (hchart _)
      (col i).2 (fun _ _ j _ => hmem _ j) F z D a₁ hkernel cut hweights y hy₀ hy₁ hy₂
      (w (row i).1 (row i).2) (c + 2 * cD) cD hExponent hcD rB rW hrB hrW hf
    have hcoe (γ : Γ) : (torusFirstStep_periodModeEquiv T γ).val =
        torusFirstStepModeCoordinates γ.val := rfl
    simpa only [hST, tree, W, hdisp, K, b, w, B, hcoe] using And.intro H.1 H.2.1
  let R := torusFirstStepModeCoordinates
  let base i := if (slot i).2 then R (-w (slot i).1.1 (slot i).1.2)
    else firstBalanceBlackCentre (patch (slot i).1.1) (slot i).1.2
  let leg i (x : HexCoord) := Real.exp (2 * cD * Real.sqrt (1 + ‖jetShellSite (base i - R (-x))‖)) *
    ‖lastModeUltravioletLiftedExternalEntry (T := T) K cut y cB cW b w (slot i) (!(slot i).2) x 0 0‖
  have hLeg i : Summable (leg i) ∧ (∑' x, leg i x) ≤ E i := by
    have H := hmsosSampledUVSelectedPrincipal_columnRows_le_of_matchedKernel (P (slot i).1.1)
      (u (slot i).1.1) (v (slot i).1.1) (patch (slot i).1.1) (hB _) (hW _) (V _) (hchart _)
      (slot i).1.2 (fun _ _ j _ => hmem _ j) F z D a₁ hkernel cut hweights y hy₀ hy₁ hy₂
      0 (c + 2 * cD) cD hExponent hcD rB rW hrB hrW hf
    cases hi : (slot i).2 <;>
      simpa [leg, R, base, E, b, w, K, hST, hi, lastModeUltravioletLiftedExternalEntry, cB, cW, mul_assoc] using H.2.2 ((slot i).2)
  exact hmsosSampledUVSelectedPrincipal_sourcePathMass_le_of_rows T L M p physical hphysical root
    c cD hc hcD F z cut y cB cW out hout K rows cols slot occ S hS h hends B E
    (fun i => (hRow i).1) (fun i => (hRow i).2) (fun i => (hLeg i).1) (fun i => (hLeg i).2)
    G hG hres enum henum hU pin

end TiltedIsing.Impl.Transfer

end
