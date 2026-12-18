-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularBound
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAllOutputMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWeightedExterior
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularOutputWeight
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRowEnvelope
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory
open scoped Classical

/-- Weighted absolute summability and mass for the lifted regular residual. -/
abbrev LastModeMovingWeightedAllOutputBound
    (F : DressedDispersionSourceFastFamily) (a₀ C₀ Cg : ℝ) : Prop :=
    ∀ a cD : ℝ, 0 < a → a ≤ a₀ → 0 ≤ cD →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {m : ℕ} {n t : Fin (m + 1) → ℕ}
      (P : Fin (m + 1) → RGTorusPattern T) (p : Fin (m + 1) → RGPlanarPattern)
      (u v : Fin (m + 1) → ℝ)
      (patch : ∀ i, SelectedPatchSupport (n i) (t i))
      (hB : ∀ i, Set.range (patch i).black = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).black)
      (hW : ∀ i, Set.range (patch i).white = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).white),
      (∀ i j, (blackVertex ((patch i).black j)) ∈ rgPlanarPatternSupportFinset (p i)) →
      (∀ i j, (whiteVertex ((patch i).white j)) ∈ rgPlanarPatternSupportFinset (p i)) →
    ∀ (V : (i : Fin (m + 1)) → Fin (n i) → Finset HexCoord),
      (∀ i j, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V i j : Set HexCoord) ∪ ((V i j).biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord))) →
      (∀ i j h, (patch i).patch j = some h →
        ∀ l, (patch i).patch l = some h → (patch i).black l ∈ V i j ∧ (patch i).white l ∈ V i j) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * (a + cD) ≤ C₁.rowExponent →
    ∀ {q k : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length),
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    (∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2)) →
    let ST i := torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (Z : Fin (m + 1) → rgPeriodLattice T.basis)
        (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          ((patch (columns j).1).black l + (Z (columns j).1).val)
          ((patch (rows i).1).white (rows i).2 + (Z (rows i).1).val) γ
    let c j := contractionResidualWhite h (finCongr hk j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let det X := ∫ s in cube,
      (wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) X s h).det
    let line Z i := entry Z 0
      ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
      ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
    ∀ (root : Fin (m + 1)) (_j₀ : Fin (n root)) (c₀ η : ℝ), 0 < c₀ → 0 < η →
      (k + 1 : ℝ) ≤ ∑ i, (rgPlanarPatternSize (p i) : ℝ) →
    ∀ {e : ℕ} (l : Fin (e + 1) → FirstTreePatchLabel n) (o : Fin (e + 1) → Bool)
      (rB rW : ℝ), 0 ≤ rB → 0 ≤ rW →
      Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
        ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖) →
      let Γ := rgPeriodLattice T.basis
      let R : Fin (k + 1) → ℝ := fun _ => Real.sqrt (1 + c₀ ^ 2)
      let B (j : Fin (k + 1)) :=
        if (patch (columns (c j)).1).IsWhiteInterior (columns (c j)).2 then 1
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      let rowMass (i : Fin S.toList.length) :=
        ∑' γ : torusFirstStepModePeriodLattice T,
          let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
            torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
          firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
      let legMass (i : Fin (e + 1)) := Real.exp (2 * cD) *
        (if (l i).2 then
          firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) rW
        else firstNodeBlackExternalCost (patch (l i).1.1) cut.cutoff.weights cut.profile.toFun
          cut.cutoff.d.1 (2 * cD) rB (l i).1.2)
      let Q := HexCoord ⧸ Γ
      let output (p : ((Fin (m + 1) → Γ) × Q) × (Fin e → HexCoord)) :=
        Fin.cons (α := fun _ => HexCoord) (infraredTorusImageEquiv Γ (p.1.2, 0)) p.2
      let err (p : ((Fin (m + 1) → Γ) × Q) × (Fin e → HexCoord)) :=
        ((∏ i, line p.1.1 i) * (det C - det (entry p.1.1 0))) *
        ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y
          (rB / Real.sqrt cut.cutoff.d.1) (rW * Real.sqrt cut.cutoff.d.1)
          (fun v j => (patch v).black j) (fun v j => (patch v).white j)
          (l i) (o i) (output p i) (p.1.1 (l i).1.1) 0
      let weight (q₀ : Q) (q : Fin e → Q) := Real.exp (cD * Real.sqrt
        (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T)
          (fun i => -torusFirstStepModeQuotientEquiv T
            (Fin.cons (α := fun _ => Q) q₀ q i))))
      Summable (fun p => weight p.1.2 (fun i => p.2 i) * ‖err p‖) ∧
        (∑' p, weight p.1.2 (fun i => p.2 i) * ‖err p‖) ≤
          ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
            ∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i) : ℝ))) *
          (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j) * ∏ i, legMass i

/-- The regular winding defect is summable in the diameter-weighted
output chart, including the quotient site of the first leg. Split the spatial
reserve between winding and output diameter on each actual lifted line, then
apply the balanced exterior
row budgets (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingRegularForest_weightedAllOutputResidualMass_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    LastModeMovingWeightedAllOutputBound F a₀ C₀ (3 * (Cfast + 1)) := by
  have hC₀ := hfast.column_pos
  have hForest :=
    lastMode_movingRegularForest_residualIntegral_le_of_matchedKernel_and_fastBounds F hfast
  intro a cD ha haa hcD Ξ _ A T hT m n t P p u v patch hB hW hb hw V hchart hmem cut y hy₀ hy₁ hy₂
    z hbare ι C₁ D a₁ hweights hkernel hExponent q k rows columns S hS h hk row col hends ST K C entry
    c cube det line root j₀ c₀ η hc₀ hη hcount e l o rB rW hrB hrW hf Γ R B rowMass legMass Q output err weight
  let b i := fun j => (patch i).black j
  let w i := fun j => (patch i).white j
  let b₀ i := firstBalanceBlackCentre (patch i)
  let w₀ i := fun j => torusFirstStepModeCoordinates (-w i j)
  let wt := firstIntegrationSpatialWeight (2 * (a + cD))
  let W i (γ : Γ) := wt (b₀ (col i).1 (col i).2 - w₀ (row i).1 (row i).2 +
    (torusFirstStep_periodModeEquiv T γ).val)
  let tree i (γ : Γ) := W i γ *
    ‖∑ j, K (col i).1 j (col i).2 * lastMode_movingFastPairImage T F z y
      (b (col i).1 j) (w (row i).1 (row i).2) (torusFirstStep_periodModeEquiv T γ)‖
  have htree i : Summable (tree i) ∧ (∑' γ, tree i γ) ≤ rowMass i := by
    have hrow := lastMode_movingSelectedColumn_weightedMass_le_of_familyEnvelope T
      (u (col i).1) (v (col i).1) (P (col i).1) (patch (col i).1) (hB _) (hW _)
      D a₁ F z hkernel y hy₀ hy₁ hy₂ (col i).2 (w (row i).1 (row i).2)
      (V _ _) (hchart _ _) (hmem _ _) (2 * (a + cD)) hExponent
    simp only [hweights] at hrow
    refine ⟨(torusFirstStep_periodModeEquiv T).summable_iff.mpr hrow.1, ?_⟩
    exact ((torusFirstStep_periodModeEquiv T).tsum_eq _).le.trans hrow.2
  let ext i x (γ : Γ) := lastModeUltravioletLiftedExternalEntry (T := T) K cut y
    (rB / Real.sqrt cut.cutoff.d.1) (rW * Real.sqrt cut.cutoff.d.1) b w (l i) (o i) x γ 0
  let M := torusFirstStepModeCoordinates
  let base (i : Fin (e + 1)) :=
    if (l i).2 then M (-w (l i).1.1 (l i).1.2) else b₀ (l i).1.1 (l i).1.2
  let U (i : Fin (e + 1)) (x : HexCoord) :=
    Real.exp (2 * cD * Real.sqrt (1 + ‖jetShellSite (base i - M (-x))‖))
  have hleg i :
      Summable (fun x => U i x * ‖ext i x 0‖) ∧ (∑' x, U i x * ‖ext i x 0‖) ≤ legMass i ∧
      Summable (fun γ : Γ => U i γ.val * ‖ext i γ.val 0‖) ∧ (∑' γ : Γ, U i γ.val * ‖ext i γ.val 0‖) ≤ legMass i := by
    have hrow := lastMode_ultravioletLiftedExterior_weightedRows_le cut (u (l i).1.1)
      (v (l i).1.1) (P (l i).1.1) (patch (l i).1.1) (hB _) (hW _) y hy₀ hy₁ hy₂
      (l i).1.2 (V _ _) (hchart _ _) (hmem _ _) (2 * cD) (by positivity) rB rW hrB hrW hf (l i).2 (o i)
    have hsite (x : HexCoord) : ‖jetShellSite x‖ = momentumNorm (x.1, x.2) := by
      simp [jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
    have hrev (u v : HexCoord) :
        momentumNorm (-u.1 + v.1, -u.2 + v.2) = momentumNorm (u.1 - v.1, u.2 - v.2) := by
      unfold momentumNorm
      congr 1
      ring
    cases hi : (l i).2 <;> cases ho : o i <;>
      simpa [ext, U, base, lastModeUltravioletLiftedExternalEntry, hi, ho, hsite, hrev,
        map_sub, map_neg, sub_neg_eq_add, neg_sub, mul_assoc, b, b₀, w, legMass, K, ST, M] using hrow
  obtain ⟨hmass, hsum⟩ := lastMode_movingLiftedLines_allOutputMass_le_of_rows S hS row col hends
    K F z cut y (rB / Real.sqrt cut.cutoff.d.1) (rW * Real.sqrt cut.cutoff.d.1) b w l o
    W U (fun _ _ => Real.exp_nonneg _) (fun _ _ => Real.exp_nonneg _)
    rowMass (fun i => legMass i.succ) (legMass 0)
    (fun i => (htree i).1) (fun i => (htree i).2)
    (hleg 0).1
    (hleg 0).2.1
    (fun i => (hleg i.succ).1)
    (fun i => (hleg i.succ).2.1)
  let mass (p : ((Fin (m + 1) → Γ) × Q) × (Fin e → HexCoord)) :=
    (∏ i, W i (p.1.1 (row i).1 - p.1.1 (col i).1) * ‖line p.1.1 i‖) *
      ∏ i, U i (output p i - (p.1.1 (l i).1.1).val) *
        ‖ext i (output p i) (p.1.1 (l i).1.1)‖
  have hmass' : Summable mass := hmass
  have hsum' : (∑' p, mass p) ≤ (∏ i, rowMass i) * ∏ i, legMass i := by
    rw [Fin.prod_univ_succ, ← mul_assoc]
    exact hsum
  let rate := (C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
    ∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i) : ℝ))
  let sizeReserve := ∏ i, Real.exp (2 * cD * (rgPlanarPatternSize (p i) : ℝ))
  let G := (∏ i, R i) * ∏ j, B j
  have hG : 0 ≤ G := by
    apply mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.prod_nonneg fun i _ => ?_)
    dsimp only [B]
    split
    · exact zero_le_one
    · exact zero_le_one.trans (le_max_left _ _)
  have hrate : 0 ≤ rate * G * sizeReserve := by dsimp only [rate, sizeReserve]; positivity
  have hwt (b : ℝ) (d : HexCoord) :
      firstIntegrationSpatialWeight b d = Real.exp (b * Real.sqrt ‖jetShellSite d‖) := by
    unfold firstIntegrationSpatialWeight
    simp [jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
  let delta (Z : Fin (m + 1) → Γ) i :=
    (b₀ (col i).1 (col i).2 - M (Z (col i).1).val) -
      (w₀ (row i).1 (row i).2 - M (Z (row i).1).val)
  have hW' (Z : Fin (m + 1) → Γ) i :
      W i (Z (row i).1 - Z (col i).1) =
        wt (delta Z i) := by
    dsimp only [W]
    congr 1
    change _ + torusFirstStepModeCoordinates ((Z (row i).1).val - (Z (col i).1).val) = _
    rw [map_sub]
    dsimp only [delta, M]
    abel
  have hpoint (x : ((Fin (m + 1) → Γ) × Q) × (Fin e → HexCoord)) :
      weight x.1.2 (fun i => x.2 i) * ‖err x‖ ≤ (rate * G * sizeReserve) * mass x := by
    have hbound := hForest a ha haa A hT P p u v patch hB hW hb hw V hchart hmem
      cut y hy₀ hy₁ hy₂ z hbare D a₁ hweights hkernel x.1.1 rows columns S hS h hk hends root j₀
      c₀ η hc₀ hη hcount
    change ‖(∏ i, line x.1.1 i) * (det C - det (entry x.1.1 0))‖ ≤
      rate * (∏ i, Real.exp (2 * a * Real.sqrt ‖jetShellSite (delta x.1.1 i)‖) *
        ‖line x.1.1 i‖) * G at hbound
    simp only [← hwt] at hbound
    have hdiam := lastMode_movingRegularForest_outputDiameterWeight_le (T := T)
      p patch hb hw x.1.1 S hS row col hends root j₀ l (output x) cD hcD
    have hq : (fun i => (output x i : HexCoord ⧸ Γ)) =
        Fin.cons (α := fun _ => Q) x.1.2 (fun i => x.2 i) := by
      funext i
      refine Fin.cases ?_ (fun j => by simp [output]) i
      simpa only [output, Fin.cons_zero] using infraredTorusImageEquiv_quotient Γ x.1.2 0
    let port (i : Fin (e + 1)) :=
      if (l i).2 then w₀ (l i).1.1 (l i).1.2 - M (x.1.1 (l i).1.1).val
      else b₀ (l i).1.1 (l i).1.2 - M (x.1.1 (l i).1.1).val
    have hport (i : Fin (e + 1)) :
        port i - M (-output x i) = base i - M (-(output x i - (x.1.1 (l i).1.1).val)) := by
      dsimp only [port, base, w₀]
      split <;> simp only [map_sub, map_neg] <;> abel
    have hsite (u v : HexCoord) : jetShellSite (u - v) = jetShellSite u - jetShellSite v := by
      apply Complex.ext <;> simp [jetShellSite]
    dsimp only at hdiam
    simp only [congrFun hq, ← hsite] at hdiam
    change weight x.1.2 (fun i => x.2 i) ≤
      (sizeReserve * ∏ i, firstIntegrationSpatialWeight (2 * cD) (delta x.1.1 i)) *
        ∏ i, Real.exp (2 * cD * Real.sqrt (1 + ‖jetShellSite (port i - M (-output x i))‖)) at hdiam
    simp only [hport] at hdiam
    change weight x.1.2 (fun i => x.2 i) ≤
      (sizeReserve * ∏ i, firstIntegrationSpatialWeight (2 * cD) (delta x.1.1 i)) *
        ∏ i, U i (output x i - (x.1.1 (l i).1.1).val) at hdiam
    have hfast : ‖err x‖ =
        ‖(∏ i, line x.1.1 i) * (det C - det (entry x.1.1 0))‖ *
          ∏ i, ‖ext i (output x i) (x.1.1 (l i).1.1)‖ := by
      dsimp only [err, ext]
      rw [norm_mul, norm_prod]
    rw [hfast]
    have hext₀ : 0 ≤ ∏ i, ‖ext i (output x i) (x.1.1 (l i).1.1)‖ :=
      Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hfast₀ : 0 ≤ ‖(∏ i, line x.1.1 i) * (det C - det (entry x.1.1 0))‖ :=
      norm_nonneg _
    have hcombined := mul_le_mul hdiam
      (mul_le_mul_of_nonneg_right hbound hext₀) (mul_nonneg hfast₀ hext₀)
      (by
        simp only [sizeReserve, hwt, U]
        exact mul_nonneg
          (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
            (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
          (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _))
    have hsplitWt (d : HexCoord) :
        firstIntegrationSpatialWeight (2 * cD) d * firstIntegrationSpatialWeight (2 * a) d = wt d := by
      simp only [wt, hwt, ← Real.exp_add]
      congr 1
      ring
    have htreeProd :
        (∏ i, firstIntegrationSpatialWeight (2 * cD) (delta x.1.1 i)) *
          (∏ i, firstIntegrationSpatialWeight (2 * a) (delta x.1.1 i) * ‖line x.1.1 i‖) =
        ∏ i, W i (x.1.1 (row i).1 - x.1.1 (col i).1) * ‖line x.1.1 i‖ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [hW', ← mul_assoc, hsplitWt]
    have hlegProd :
        (∏ i, U i (output x i - (x.1.1 (l i).1.1).val)) *
          (∏ i, ‖ext i (output x i) (x.1.1 (l i).1.1)‖) =
        ∏ i, U i (output x i - (x.1.1 (l i).1.1).val) *
          ‖ext i (output x i) (x.1.1 (l i).1.1)‖ :=
      Finset.prod_mul_distrib.symm
    refine hcombined.trans_eq ?_
    dsimp only [mass]
    rw [← htreeProd, ← hlegProd]
    ring
  have hmajor := hmass'.mul_left (rate * G * sizeReserve)
  have he := hmajor.of_nonneg_of_le
    (fun x => mul_nonneg (Real.exp_nonneg _) (norm_nonneg (err x))) hpoint
  refine ⟨he, (he.tsum_le_tsum hpoint hmajor).trans ?_⟩
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hsum' hrate).trans_eq ?_
  have hsize :
      (∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i) : ℝ))) * sizeReserve =
        ∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i) : ℝ)) := by
    dsimp only [sizeReserve]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.exp_add]
    congr 1
    ring
  dsimp only [rate]
  rw [← hsize]
  ring
/-- The estimate with constants chosen for one fast family. -/
theorem lastMode_movingRegularForest_weightedAllOutputResidualMass_le_of_matchedKernel
    (F : DressedDispersionSourceFastFamily) :
    ∃ a₀ C₀ Cg : ℝ, 0 < a₀ ∧ 0 < C₀ ∧ 0 < Cg ∧
      LastModeMovingWeightedAllOutputBound F a₀ C₀ Cg := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  exact ⟨a₀, C₀, 3 * (Cfast + 1), hfast.exponent_pos, hfast.column_pos,
    by positivity [hfast.multiplier_nonneg],
    lastMode_movingRegularForest_weightedAllOutputResidualMass_le_of_matchedKernel_and_fastBounds F hfast⟩

end TiltedIsing.Impl.Transfer
