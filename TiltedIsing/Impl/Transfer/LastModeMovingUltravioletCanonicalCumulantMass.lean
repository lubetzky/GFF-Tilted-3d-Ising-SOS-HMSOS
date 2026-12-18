-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalChoiceSignedMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChoiceGramBudget
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedSupport
import Mathlib.Tactic

/-! # Signed ultraviolet error of a regular canonical cumulant -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers MeasureTheory
open scoped BigOperators Classical ENNReal

/-- The positive-degree signed ultraviolet error of a regular canonical
tuple is bounded by the completed independent slot costs and a common
support-tree sum. The reference is assembled from the principal
contractions at their physical output pins (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalCumulant_diameterWeightedError_le_supportTrees_of_fastBounds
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
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)),
      Function.Injective out →
    ∀ (rB rW : ℝ), 0 ≤ rB → 0 ≤ rW →
      Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
        ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖) →
    ∀ (coef : Fin (m + 1) → ℂ),
    let n i := (firstTreeCanonicalInputData L M (p i)).1
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    let P i := torusFirstTrees_projectPlanarPattern T (p i).1 (hi i)
    let ST i := torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i)
    let K i := rgTorusPatchMatrix (ST i)
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    (∀ i, coef i ≠ 0 → (K i).det ≠ 0) →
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
    let cB := rB / Real.sqrt cut.cutoff.d.1
    let cW := rW * Real.sqrt cut.cutoff.d.1
    let b i j := (patch i).black j
    let w i j := (patch i).white j
    let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
    let entry (Q : choice) (Z : Fin (m + 1) → Γ) : Matrix (Fin (q Q)) (Fin (q Q)) ℂ :=
      fun i j => ∑ l, K (cols Q j).1 l (cols Q j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols Q j).1 l + (Z (cols Q j).1).val)
          (w (rows Q i).1 (rows Q i).2 + (Z (rows Q i).1).val) 0
    let principal (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (pin : Fin (e Q))
        (U : {U : Finset (Fin (2 * d)) // U.card = e Q})
        (u : (Fin (m + 1) → Γ) × {δ : Fin (e Q) → Γ // δ pin = 0}) :=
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
    let reference (Q : choice) (S) (h : ContractionHistory (q Q) S.toList.length)
        (U : Finset (Fin (2 * d))) :=
      if he : 0 < e Q then
        if hU : U.card = e Q then ∑' u, principal Q S h ⟨0, he⟩ ⟨U, hU⟩ u else 0
      else 0
    let W (U : Finset (Fin (2 * d))) := Real.exp (cD *
      Real.sqrt (lastModeOutputDiameter Γm ((fun p => -torusFirstStepModeQuotientEquiv T p) ∘ Prod.fst ∘ out) U))
    let posWeight (U : Finset (Fin (2 * d))) := if 2 ≤ U.card then W U else 0
    let phase := ∏ i, ((-1 : ℂ) ^ n i * firstTreeCanonicalWordPhase L M (p i)) * (coef i / (K i).det)
    let torus := gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
      (fun i => torusFirstTreesPhysicalSiteInput cut y cB cW out (P i) (coef i))
    let histories (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
      compatibleContractionHistories S.toList (occ Q).blackVertex (occ Q).whiteVertex
    let wind := (C₀ * (2 / η ^ 2)) *
      Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
        ∏ i, Real.exp ((2 * a + η + 2 * cD) * (rgPlanarPatternSize (p i).1 : ℝ))
    let R := Real.sqrt (1 + c₀ ^ 2)
    let B (i : Σ v, Fin (n v)) :=
      if (patch i.1).IsWhiteInterior i.2 then 1 else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let leg (i : FirstTreePatchLabel n) := Real.exp (2 * cD) *
      (if i.2 then
        firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) rW
      else firstNodeBlackExternalCost (patch i.1.1) cut.cutoff.weights cut.profile.toFun
        cut.cutoff.d.1 (2 * cD) rB i.1.2)
    let fast j := if colour j then R else B (label j).1
    let support i := (firstTreePatchSupport (patch i)).image (quotientHex Γm)
    let edge := lastMode_movingVacuumSupportEdge D Γm
    (∀ (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))), S ∈ wickSpanningTrees →
      ∀ (h : ContractionHistory (q Q) S.toList.length), h ∈ histories Q S →
        ∀ (pin : Fin (e Q)) U, Summable (principal Q S h pin U)) ∧
    ENNReal.ofReal (∑ U, posWeight U * ‖(monomialBasis d).coord U torus -
        phase * (∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, reference Q S h U)‖) ≤
      ENNReal.ofReal (‖phase‖ * wind) * (ENNReal.ofReal (∏ j, (fast j + leg (label j))) *
        ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
            (support (firstTreeLabelledParent S j)) (support j.succ)) := by
  intro Cg
  have hbound :=
    lastMode_movingCanonicalChoice_signedCoordinate_le_of_matchedKernel_and_fastBounds F hfast
  intro a cD ha haa hcD Ξ _ A T hT m L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweights hkernel hExponent c₀ η hc₀ hη d out hout rB rW hrB hrW hf coef
    n patch P ST K hdet Γ Γm words label colour choice role q e occ rows cols slot cB cW b w x
    entry principal reference W posWeight phase torus histories wind R B leg fast support edge
  refine ⟨?_, ?_⟩
  · intro Q S hS h hh pin
    have hcompat : ContractionHistoryCompatible S.toList (occ Q).blackVertex (occ Q).whiteVertex h :=
      (Finset.mem_filter.mp hh).2
    with_reducible
      exact (hbound a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁
        hweights hkernel hExponent Q.val Q.property S hS h hcompat c₀ η hc₀ hη out hout
        rB rW hrB hrW hf pin).1
  · let C := torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y)
    let ext := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST cut y cB cW out)
    let mat (Q : choice) := C.submatrix ((firstTreePatchEnum n).symm ∘ rows Q)
      ((firstTreePatchEnum n).symm ∘ cols Q)
    let actual (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) (U : Finset (Fin (2 * d))) :=
      ∑ v, torusFirstStepBBFCoordinateSummand (occ Q) (mat Q) (ext ∘ slot Q) U S h v
    let lineCost (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) :=
      let row i := rows Q ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
      let col i := cols Q ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
      let mass i := ∑' γ : Γm,
        let z := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
          torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
        firstIntegrationTreeSpatialWeight C₁.rowExponent z * D.envelope z
      ∏ i, mass i
    let gramCost (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) :=
      (∏ _ : Fin (q Q - S.toList.length), R) * ∏ j, B (cols Q (contractionResidualWhite h j))
    let exteriorCost (Q : choice) := ∏ i, leg (slot Q i)
    let cost (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
        (h : ContractionHistory (q Q) S.toList.length) :=
      lineCost Q S h * (gramCost Q S h * exteriorCost Q)
    have hweight (U) : 0 ≤ posWeight U := by unfold posWeight W; split <;> positivity
    have hwind : 0 ≤ wind := by unfold wind; positivity [hfast.column_pos]
    have hleg (i : FirstTreePatchLabel n) : 0 ≤ leg i := by
      unfold leg
      apply mul_nonneg (Real.exp_nonneg _)
      split
      · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hrW
      · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hrB _
    have hB (i) : 0 ≤ B i := by
      unfold B
      split
      · exact zero_le_one
      · exact zero_le_one.trans (le_max_left _ _)
    have hcost (Q : choice) (S) (h : ContractionHistory (q Q) S.toList.length) : 0 ≤ cost Q S h := by
      unfold cost lineCost gramCost exteriorCost
      dsimp only
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ =>
        mul_nonneg (Real.exp_nonneg _) (D.envelope_nonneg _))
        (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
          (Finset.prod_nonneg fun j _ => hB _)) (Finset.prod_nonneg fun i _ => hleg _))
    have hsingle (Q : choice) (S) (hS : S ∈ wickSpanningTrees) (h : ContractionHistory (q Q) S.toList.length)
        (hh : h ∈ histories Q S) :
        (∑ U, posWeight U * ‖actual Q S h U - reference Q S h U‖) ≤ wind * cost Q S h := by
      by_cases he : 0 < e Q
      · have hcompat : ContractionHistoryCompatible S.toList (occ Q).blackVertex (occ Q).whiteVertex h :=
          (Finset.mem_filter.mp hh).2
        have hterm := (hbound a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁
          hweights hkernel hExponent Q.val Q.property S hS h hcompat c₀ η hc₀ hη out hout
          rB rW hrB hrW hf ⟨0, he⟩).2
        have hRef (U : Finset (Fin (2 * d))) : reference Q S h U =
            if hU : U.card = e Q then ∑' u, principal Q S h ⟨0, he⟩ ⟨U, hU⟩ u else 0 := by
          unfold reference
          rw [dite_eq_left he]
        refine (Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_right
          (show posWeight U ≤ W U by unfold posWeight; split; exact le_rfl; exact Real.exp_nonneg _)
          (norm_nonneg _)).trans ?_
        have hb :
            (∑ U, W U * ‖actual Q S h U - reference Q S h U‖) ≤
              wind * lineCost Q S h * gramCost Q S h * exteriorCost Q := by
          simp only [hRef]
          with_reducible exact hterm
        change _ ≤ wind * (lineCost Q S h * (gramCost Q S h * exteriorCost Q))
        rw [← mul_assoc, ← mul_assoc]
        exact hb
      · have he0 : e Q = 0 := Nat.eq_zero_of_not_pos he
        have hRef (U : Finset (Fin (2 * d))) : reference Q S h U = 0 := dite_eq_right he
        rw [lastMode_movingBBFHistory_weightedError_eq_supportSum (occ Q) (mat Q) (ext ∘ slot Q)
          S h (reference Q S h) posWeight (fun U _ => hRef U)]
        have hz (U : {U : Finset (Fin (2 * d)) // U.card = e Q}) : posWeight U.val = 0 := by
          have hcard : U.val.card = 0 := U.property.trans he0
          exact ite_eq_right (by omega)
        simp only [hz, zero_mul, Finset.sum_const_zero]
        exact mul_nonneg hwind (hcost Q S h)
    have hsum := lastMode_movingCanonicalCumulant_weightedSupportError_le_historySums
      T L M cut F z y cB cW out p coef hi reference posWeight hweight hdet
    refine (ENNReal.ofReal_le_ofReal hsum).trans ?_
    have hsums :
        (∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S,
          ∑ U, posWeight U * ‖actual Q S h U - reference Q S h U‖) ≤
        wind * (∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, cost Q S h) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun Q _ => Finset.sum_le_sum fun S hS =>
        Finset.sum_le_sum fun h hh => hsingle Q S hS h hh
    have htrees := lastMode_movingCanonicalChoice_gramAndExteriorBudget_le_supportTrees
      T L M p hi D cut cD c₀ Cg rB rW hrB hrW
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsums (norm_nonneg phase))).trans ?_
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hwind)]
    exact mul_le_mul_of_nonneg_left htrees bot_le

end TiltedIsing.Impl.Transfer
