-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedHistoryDegree
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedLabelledActivity
import TiltedIsing.Impl.RG.TorusFirstStepImageLabelReduction
import TiltedIsing.Impl.RG.TorusFirstStepImageWindowChart
import Mathlib.Tactic

/-! # The signed positive-degree mass at one labelled mixed ultraviolet tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- Compare the signed positive-degree rows of a matched tuple after
summing every balanced choice and compatible contraction history.
The planar row evaluates the source on each absolute input lift.
The one connected factorial and the shared patch prefactor are
inserted after expanding both histories on their common chart
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVMatchedTuple_regularMass_le_of_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a cD : ℝ, 0 < a → a ≤ a₀ → 0 ≤ cD →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p i).1 : Set HexVertex)),
      (∀ i, (rgPlanarPatternSize (p i).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * (a + cD) ≤ C₁.rowExponent →
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    ∀ (ε r : ℝ), 0 ≤ ε → 0 ≤ r →
      r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ ε →
      C₁.scale = cut.cutoff.d.1 →
      (∀ k, D.externalMultiplier a₁ k = firstStepFamilyPeriodicExternal
        cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
      2 * cD ≤ C₁.externalExponent →
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)),
      Function.Injective out →
    let n i := (firstTreeCanonicalInputData L M (p i)).1
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    let ST i := torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i)
    let K i := rgTorusPatchMatrix (ST i)
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let Γ := rgPeriodLattice T.basis
    let Γm := torusFirstStepModePeriodLattice T
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let colour j := (label j).2
    let choice := {Q : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
      firstTreeRoleCount (firstTreeChoiceRole colour Q) .fastWhite =
        firstTreeRoleCount (firstTreeChoiceRole colour Q) .fastBlack}
    let role (Q : choice) := firstTreeChoiceRole colour Q.val
    let q (Q : choice) := firstTreeRoleCount (role Q) .fastBlack
    let e (Q : choice) := firstTreeRoleCount (role Q) .external
    let occ (Q : choice) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum (role Q) Q.property)
    let rows (Q : choice) (i : Fin (q Q)) := (label (firstTreeRoleBlackSlot (role Q) Q.property i)).1
    let cols (Q : choice) (i : Fin (q Q)) := (label (firstTreeRoleWhiteSlot (role Q) Q.property i)).1
    let slot (Q : choice) := label ∘ firstTreeRoleExternalSlot (role Q) Q.property
    let cB := r / Real.sqrt cut.cutoff.d.1
    let cW := r * Real.sqrt cut.cutoff.d.1
    let b i j := (patch i).black j
    let w i j := (patch i).white j
    let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
    let entry (Q : choice) (Z : Fin (m + 1) → Γ) : Matrix (Fin (q Q)) (Fin (q Q)) ℂ :=
      fun i j => ∑ l, K (cols Q j).1 l (cols Q j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols Q j).1 l + (Z (cols Q j).1).val)
          (w (rows Q i).1 (rows Q i).2 + (Z (rows Q i).1).val) 0
    let pin (Q : choice) (he : 2 ≤ e Q) : Fin (e Q) := ⟨0, by omega⟩
    let principal (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (he : 2 ≤ e Q)
        (U : {U : Finset (Fin (2 * d)) // U.card = e Q})
        (u : (Fin (m + 1) → Γ) × {δ : Fin (e Q) → Γ // δ (pin Q he) = 0}) :=
      let enum : Fin (e Q) ≃ U.val :=
        (finCongr ((Fintype.card_coe U.val).trans U.property).symm).trans (Fintype.equivFin U.val).symm
      let v (i : Fin (e Q)) := (enum i).val
      let det := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S (occ Q).blackVertex (occ Q).whiteVertex (entry Q u.1) s h).det
      ∑ σ : Equiv.Perm (Fin (e Q)),
        (((occ Q).wickSign * (contractionHistorySign h : ℂ)) *
          (monomialBasis d).coord U.val
            (ExteriorAlgebra.ιMulti ℂ (e Q) (fun i => Pi.single (v (σ i)) 1))) *
        (contractionCovarianceProduct (entry Q u.1) h *
          ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y cB cW b w
            (slot Q i) (out (v (σ i))).2 (x (v (σ i))) (u.1 (slot Q i).1.1) (u.2.val (σ i))) * det
    let C := torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y)
    let exterior := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST cut y cB cW out)
    let actual (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (U : Finset (Fin (2 * d))) :=
      ∑ j, torusFirstStepBBFCoordinateSummand (occ Q)
        (C.submatrix ((firstTreePatchEnum n).symm ∘ rows Q) ((firstTreePatchEnum n).symm ∘ cols Q))
        (exterior ∘ slot Q) U S h j
    let W (U : Finset (Fin (2 * d))) := Real.exp (cD *
      Real.sqrt (lastModeOutputDiameter Γm ((fun p => -torusFirstStepModeQuotientEquiv T p) ∘ Prod.fst ∘ out) U))
    let histories (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList (occ Q).blackVertex (occ Q).whiteVertex
    ∀ (physical : Fin (m + 1) → TorusFirstTreesPlanarInput)
        (hphysical : ∀ i, (physical i).support = rgPlanarPatternSupportFinset (p i).1)
        (E : Finset CoefficientRgEdge) (Aₑ : CoefficientRgFiniteSource E),
        finsetDiam torusFirstStepHexNorm ((hmsosSampledUVSourceSupport E).image Prod.fst) ≤
          (T.scale : ℝ) / (12 * A.shapeConstant) →
    ∀ (root : Fin (m + 1)) (f : E), torusFirstStepSourceEdge f.val ∈ (physical root).edges →
    ∀ (ρ : ℝ), 0 ≤ ρ → ‖Aₑ‖ ≤ ρ →
    let hiₚ (i : Fin (m + 1)) :
        Set.InjOn (quotientHex Γ) ((physical i).support : Set HexVertex) := by simpa only [hphysical i] using hi i
    let qₜ i := (physical i).project T (hiₚ i)
    let source (B : CoefficientRgFiniteSource E) i := (qₜ i).elim
      (fun P => rgTorusPatternSourceMultiplier P (torusFirstStepProjectSources T E B))
      (fun e => Complex.exp (torusFirstStepProjectSources T E B e) - 1)
    let Δ := (∏ v, source Aₑ v) - ∏ v, source 0 v
    let torus (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (U : Finset (Fin (2 * d))) :=
      if 2 ≤ e Q ∧ U.card = e Q then Δ * actual Q S h U else 0
    let planeLift (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (he : 2 ≤ e Q)
        (U : {U : Finset (Fin (2 * d)) // U.card = e Q})
        (d : (Fin (m + 1) → Γ) × (Fin (e Q) → Γ)) :=
      let P v := hmsosSampledUVTranslateInput (d.1 v).val (physical v)
      if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
        hmsosSampledUVPlanarSourceIncrement E Aₑ P *
          principal Q S h he U (fun v => d.1 v - d.2 (pin Q he),
            ⟨fun j => d.2 j - d.2 (pin Q he), sub_self _⟩)
      else 0
    let plane (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (U : Finset (Fin (2 * d))) :=
      if he : 2 ≤ e Q ∧ U.card = e Q then ∑' d, planeLift Q S h he.1 ⟨U, he.2⟩ d else 0
    let reserve := 2 * a + η + 2 * cD
    let rate := ((C₀ * (2 / η ^ 2) + 1) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (24 * A.shapeConstant)))) *
      (((m + 1 : ℕ) : ℝ) * E.card + 2)
    let sourceCost v := ‖source (fun _ => (ρ : ℂ)) v‖
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let support i := (firstTreePatchSupport (patch i)).image (quotientHex Γm)
    let edge := lastMode_movingVacuumSupportEdge D Γm
    let tree := ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
      ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
        (support (firstTreeLabelledParent S j)) (support j.succ)
    ∀ (bare : Fin (m + 1) → ℂ) (phase : Fin (m + 1) → ℂ), (∀ v, ‖phase v‖ = 1) →
    let prefactor := (↑((m + 1).factorial) : ℂ)⁻¹ * ∏ v, phase v * (bare v / (K v).det)
    (∀ U : Finset (Fin (2 * d)), 2 ≤ U.card →
      (∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, torus Q S h U) =
        Δ * torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words) colour
          (firstTreePatchSlotIndex n) (firstTreePatchSlotIndex n) (exterior ∘ label) U) ∧
    (∀ Q S, S ∈ wickSpanningTrees → ∀ h ∈ histories Q S, ∀ he U,
      Summable (fun d => ‖planeLift Q S h he U d‖)) ∧
    ENNReal.ofReal (∑ U, W U *
      ‖prefactor * (∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, torus Q S h U) -
        prefactor * (∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, plane Q S h U)‖) ≤
      ENNReal.ofReal rate * ((ENNReal.ofReal (∏ v, sourceCost v *
        lastMode_movingVacuumNodeBudget (patch v) (bare v) (K v).det c₀
          (B₀ + lastMode_ultravioletBoundaryCost C₁ r) (reserve + 2 * ε)) * tree) /
          ((m + 1).factorial : ℝ≥0∞)) := by
  intro Cg a cD ha haa hcD Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweights hkernel hExponent c₀ η hc₀ hη ε r hε hr hre hd hm hExt d out hout
    n patch ST K Γ Γm words label colour choice role q e occ rows cols slot cB cW b w x entry
    pin principal C exterior actual W histories physical hphysical E Aₑ hE root f hsource ρ hρ hA
    hiₚ qₜ source Δ torus planeLift plane reserve rate sourceCost B₀ support edge tree bare phase hphase prefactor
  have hf := (lastMode_movingUltravioletTupleCosts_le_reserve D ε r hε hr hre a₁ cut
    hweights hd hm cD hExt).1
  let rowMass (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
      (h : ContractionHistory (q Q) S.toList.length) :=
    let row i := rows Q ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := cols Q ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
    ∏ i : Fin S.toList.length, ∑' γ : Γm,
      let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
        torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
      firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
  let leg (i : FirstTreePatchLabel n) := Real.exp (2 * cD) *
    (if i.2 then
      firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r
    else firstNodeBlackExternalCost (patch i.1.1) cut.cutoff.weights cut.profile.toFun
      cut.cutoff.d.1 (2 * cD) r i.1.2)
  let mass (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
      (h : ContractionHistory (q Q) S.toList.length) :=
    rowMass Q S h * (((∏ _ : Fin (q Q - S.toList.length), Real.sqrt (1 + c₀ ^ 2)) *
      ∏ j, if (patch (cols Q (contractionResidualWhite h j)).1).IsWhiteInterior
        (cols Q (contractionResidualWhite h j)).2 then 1 else B₀) * ∏ i, leg (slot Q i))
  let size := ∏ v, Real.exp (reserve * (rgPlanarPatternSize (p v).1 : ℝ))
  let M₀ := hmsosSampledUVProjectedSourceMajorant T E ρ physical hiₚ
  let hrate := (C₀ * (2 / η ^ 2) + 1) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (24 * A.shapeConstant)))
  let inc := (((m + 1 : ℕ) : ℝ) * E.card + 2)
  have hrate' : 0 ≤ rate := by dsimp only [rate]; positivity [hfast.column_pos]
  have hM : M₀ ≤ ∏ v, sourceCost v := sub_le_self _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hweight (U : Finset (Fin (2 * d))) : 0 ≤ W U := Real.exp_nonneg _
  have hhistory (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
      (h : ContractionHistory (q Q) S.toList.length) (hh : h ∈ histories Q S) (he : 2 ≤ e Q) :
      (∀ U, Summable (fun d => ‖planeLift Q S h he U d‖)) ∧
      (∑ U : {U : Finset (Fin (2 * d)) // U.card = e Q}, W U.val *
        ‖Δ * actual Q S h U.val - ∑' d, planeLift Q S h he U d‖) ≤
        hrate * (inc * M₀ * (size * mass Q S h)) := by
    have hrow (j : Fin (q Q)) : (rows Q j).1 = (occ Q).blackVertex j :=
      firstTreePatchSlotLabel_owner n (firstTreeRoleBlackSlot (role Q) Q.property j)
    have hcol (j : Fin (q Q)) : (cols Q j).1 = (occ Q).whiteVertex j :=
      firstTreePatchSlotLabel_owner n (firstTreeRoleWhiteSlot (role Q) Q.property j)
    let bslot := firstTreeRoleBlackSlot (role Q) Q.property
    have hblack (j : Fin (q Q)) : colour (bslot j) = true :=
      firstTreeChoiceRole_black_colour _ _ _ (firstTreeRoleBlackSlot_role (role Q) Q.property j)
    have hrows : Function.Injective (rows Q) := by
      intro i j hij
      have hl : label (bslot i) = label (bslot j) :=
        Prod.ext hij ((hblack i).trans (hblack j).symm)
      apply firstTreeRoleBlackSlot_injective (role Q) Q.property
      apply firstTreePatchSlotPosition_injOn patch true (hblack i) (hblack j)
      have hvertex := congrArg (fun v : Σ u, Fin (n u) => v.1) hij
      exact Prod.ext ((firstTreePatchSlotLabel_owner n (bslot i)).symm.trans
        (hvertex.trans (firstTreePatchSlotLabel_owner n (bslot j))))
        (congrArg (firstTreePatchLabelPosition patch) hl)
    have hcompat : ContractionHistoryCompatible S.toList (occ Q).blackVertex (occ Q).whiteVertex h :=
      (Finset.mem_filter.mp hh).2
    exact hmsosSampledUVMatchedHistory_regularMass_le_of_externalDegree
      F hfast a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
      D a₁ hweights hkernel hExponent (rows Q) (cols Q) hrows S hS h c₀ η hc₀ hη he
      (slot Q) (occ Q) hrow hcol hcompat out hout r r hr hr hf
      physical hphysical E Aₑ hE root f hsource ρ hρ hA
  have hmass (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
      (h : ContractionHistory (q Q) S.toList.length) : 0 ≤ mass Q S h := by
    unfold mass rowMass leg
    apply mul_nonneg
    · exact Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ =>
        mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _)
    · apply mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) ?_)
      · exact Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_nonneg _) (by
          split
          · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hr
          · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hr _)
      · exact Finset.prod_nonneg fun j _ => by
          split
          · exact zero_le_one
          · exact zero_le_one.trans (le_max_left _ _)
  have hsize : 0 ≤ size := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hprod : 0 ≤ ∏ v, sourceCost v := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨?_, fun Q S hS h hh he U => (hhistory Q S hS h hh he).1 U, ?_⟩
  · intro U hU
    change (∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, torus Q S h U) =
      Δ * ∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, actual Q S h U
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Q _
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro h _
    by_cases hk : U.card = e Q
    · exact ite_eq_left ⟨hk ▸ hU, hk⟩
    · rw [show torus Q S h U = 0 from ite_eq_right (fun hv => hk hv.2)]
      suffices actual Q S h U = 0 by rw [this, mul_zero]
      apply Finset.sum_eq_zero
      intro v _
      apply torusFirstStepBBFCoordinateSummand_eq_zero_of_coord
      by_cases hv : Function.Injective v
      · apply torusFirstStep_monomialWord_coord_eq_zero v hv U
        intro he
        apply hk
        rw [← he, Finset.card_image_of_injective _ hv, Finset.card_fin]
      · rw [ExteriorAlgebra.ιMulti_eq_zero_of_not_inj (fun he =>
          hv (fun i j hij => he (congrArg (fun x => Pi.single x (1 : ℂ)) hij)))]
        exact map_zero _
  apply hmsosSampledUVLabelledHistorySum_le_nodeBudgets_of_selectedMass T L M p hi D cut a₁
    hweights hd hm cD c₀ Cg ε r reserve hε hr hre hExt bare (fun v => (K v).det) phase hphase
    sourceCost (fun _ => norm_nonneg _) Finset.univ W (fun U _ => hweight U) torus plane rate hrate'
  intro Q S hS h hh
  change (∑ U, W U * ‖torus Q S h U - plane Q S h U‖) ≤
    (rate * (∏ v, sourceCost v) * size) * mass Q S h
  by_cases he : 2 ≤ e Q
  · have hl := (hhistory Q S hS h hh he).2
    calc
      _ = ∑ U : {U : Finset (Fin (2 * d)) // U.card = e Q}, W U.val *
          ‖Δ * actual Q S h U.val - ∑' d, planeLift Q S h he U d‖ := by
        rw [← Finset.sum_filter_of_ne (p := fun U => U.card = e Q) (fun U _ hU => by
          by_contra hn
          exact hU (by simp [torus, plane, he, hn]))]
        rw [Finset.sum_subtype (p := fun U => U.card = e Q) _ (by simp)]
        exact Finset.sum_congr rfl fun U _ => by
          rw [show torus Q S h U.val = Δ * actual Q S h U.val from ite_eq_left ⟨he, U.property⟩,
            show plane Q S h U.val = _ from dite_eq_left ⟨he, U.property⟩]
      _ ≤ _ := hl
      _ = (rate * M₀ * size) * mass Q S h := by unfold rate hrate inc; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM hrate') hsize) (hmass Q S h)
  · have ht (U : Finset (Fin (2 * d))) : torus Q S h U = 0 :=
      ite_eq_right (fun hU => he hU.1)
    have hp (U : Finset (Fin (2 * d))) : plane Q S h U = 0 :=
      dite_eq_right (fun hU => he hU.1)
    simp only [ht, hp, sub_self, norm_zero, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hrate' hprod) hsize) (hmass Q S h)

end TiltedIsing.Impl.Transfer

end
