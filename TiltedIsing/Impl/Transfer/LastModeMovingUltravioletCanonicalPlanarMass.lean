-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExteriorReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalCumulantMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarLabel
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletNodeBudget
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletEngineeringError
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExternalScale
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTupleReserve
import Mathlib.Tactic

/-! # Planar comparison for a regular canonical cumulant -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers MeasureTheory
open scoped BigOperators Classical ENNReal

/-- Compare the positive-degree coordinates of a regular canonical tuple
with its lifted planar BBF expansion. The planar terms carry the physical
output phase and the ordered exterior-coordinate signs. The error has a
common support-tree majorant with the completed input costs absorbed into
the vacuum node budgets at a shared representative weight. The radius in
the engineering sum is measured in these representative coordinates
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalCumulant_diameterWeightedError_le_planar_of_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hreserve : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ ε) :
    let Cg := 3 * (Cfast + 1)
    ∀ a cD : ℝ, 0 < a → a ≤ a₀ → 0 ≤ cD →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
      (cert : RGCoefficientSplitCertificate A β hβ ξ hξ),
    ∀ {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p i).1 : Set HexVertex)),
      (∀ i, (rgPlanarPatternSize (p i).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff), cut.profile = firstParametersProfile →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      C₁.scale = cut.cutoff.d.1 →
      (∀ k, D.externalMultiplier a₁ k = firstStepFamilyPeriodicExternal
        cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
      2 * (a + cD) ≤ C₁.rowExponent → 2 * cD ≤ C₁.externalExponent →
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)),
      Function.Injective out →
    ∀ (sites : ℕ ≃ HexCoord),
    let coef i := (-1 : ℂ) ^ rgPlanarPatternSize (p i).1 *
      firstTreeCanonicalInputCoefficient cert cut.cutoff.weights y (p i)
    let n i := (firstTreeCanonicalInputData L M (p i)).1
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    let P i := torusFirstTrees_projectPlanarPattern T (p i).1 (hi i)
    let ST i := torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i)
    let K i := rgTorusPatchMatrix (ST i)
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    (∀ i, coef i ≠ 0 → (K i).det ≠ 0) →
    let Γm := torusFirstStepModePeriodLattice T
    let cB := r / Real.sqrt cut.cutoff.d.1
    let cW := r * Real.sqrt cut.cutoff.d.1
    let W (U : Finset (Fin (2 * d))) := Real.exp (cD *
      Real.sqrt (lastModeOutputDiameter Γm ((fun p => -torusFirstStepModeQuotientEquiv T p) ∘ Prod.fst ∘ out) U))
    let posWeight (U : Finset (Fin (2 * d))) := if 2 ≤ U.card then W U else 0
    let torus := gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
      (fun i => torusFirstTreesPhysicalSiteInput cut y cB cW out (P i) (coef i))
    let rate := (C₀ * (2 / η ^ 2)) *
      Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let reserve := 2 * a + η + 2 * cD
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let support i := (firstTreePatchSupport (patch i)).image (quotientHex Γm)
    let edge := lastMode_movingVacuumSupportEdge D Γm
    ∃ value : Finset (Fin (2 * d)) → ℂ,
    LastModeMovingPlanarLabelCoefficient cert L M p cut y D a₁ r out sites value ∧
    let err U := (monomialBasis d).coord U torus - value U
    let majorant := ENNReal.ofReal rate *
      (ENNReal.ofReal (∏ v, lastMode_movingVacuumNodeBudget (patch v)
        (coef v) (K v).det c₀ (B₀ + lastMode_ultravioletBoundaryCost C₁ r) (reserve + 2 * ε)) *
        ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
            (support (firstTreeLabelledParent S j)) (support j.succ))
    ENNReal.ofReal (∑ U, posWeight U * ‖err U‖) ≤ majorant ∧
    ∀ (fac κ ρ s : ℝ), 0 ≤ fac → 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ 1 →
      cD = κ * Real.sqrt s →
      let position := (fun q => -torusFirstStepModeQuotientEquiv T q) ∘ Prod.fst ∘ out
      (∑' k : ℕ, ENNReal.ofReal (fac *
        ∑ U : Finset (Fin (2 * d)),
          if h : U.card = k + 2 then
            (2 : ℝ) ^ (k + 2) *
              ((ρ ^ (k + 2) * s ^ ((k + 2 : ℝ) / 2 - 2)) *
                Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γm
                  (position ∘ U.orderEmbOfFin h)))) * ‖err U‖
          else 0)) ≤ ENNReal.ofReal (fac * (s ^ 2)⁻¹) * majorant := by
  intro Cg
  have hbound :=
    lastMode_movingCanonicalCumulant_diameterWeightedError_le_supportTrees_of_fastBounds F hfast
  intro a cD ha haa hcD Ξ _ A T hT β hβ ξ hξ cert m L M p hi hsmall cut hprofile
    y hy₀ hy₁ hy₂ z hbare a₁ hw hf hd hm hExponent hExtExponent c₀ η hc₀ hη d out hout
    sites coef n patch P ST K hdet Γm cB cW W posWeight torus rate reserve B₀ support edge
  let Γ := rgPeriodLattice T.basis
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
  let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
  let histories (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
    compatibleContractionHistories S.toList (occ Q).blackVertex (occ Q).whiteVertex
  let index (Q : choice) (pin : Fin (e Q)) :=
    (Fin (m + 1) → Γ) × {δ : Fin (e Q) → Γ // δ pin = 0}
  let enum (Q : choice) (U : Finset (Fin (2 * d))) (hU : U.card = e Q) : Fin (e Q) ≃ U :=
    (finCongr ((Fintype.card_coe U).trans hU).symm).trans (Fintype.equivFin U).symm
  let vertex (Q : choice) (U : Finset (Fin (2 * d))) (hU : U.card = e Q) (j : Fin (e Q)) :
      HexVertex :=
    let i := (enum Q U hU j).val
    (x i, (out i).2)
  let outputPhase (Q : choice) (U : Finset (Fin (2 * d))) (hU : U.card = e Q) :=
    ∏ j, torusFirstStepImageVertexPhase y (vertex Q U hU j)
  obtain ⟨hExternal, htuple⟩ :=
    lastMode_movingUltravioletTupleCosts_le_reserve D ε r hε.le hr.le hreserve a₁ cut hw hd hm cD hExtExponent
  let phase := ∏ i, ((-1 : ℂ) ^ n i * firstTreeCanonicalWordPhase L M (p i)) * (coef i / (K i).det)
  let wind := rate * ∏ i, Real.exp (reserve * (rgPlanarPatternSize (p i).1 : ℝ))
  let R := Real.sqrt (1 + c₀ ^ 2)
  let B (i : Σ v, Fin (n v)) :=
    if (patch i.1).IsWhiteInterior i.2 then 1 else B₀
  let leg (i : FirstTreePatchLabel n) := Real.exp (2 * cD) *
    (if i.2 then
      firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r
    else firstNodeBlackExternalCost (patch i.1.1) cut.cutoff.weights cut.profile.toFun
      cut.cutoff.d.1 (2 * cD) r i.1.2)
  let fast j := if colour j then R else B (label j).1
  let b i j := (patch i).black j
  let w i j := (patch i).white j
  let entry (Q : choice) (rr cc : Fin (q Q) → Σ v, Fin (n v)) (Z : Fin (m + 1) → Γ) :
      Matrix (Fin (q Q)) (Fin (q Q)) ℂ :=
    fun i j => ∑ l, K (cc j).1 l (cc j).2 *
      lastMode_movingFastPairImage T F z y
        (b (cc j).1 l + (Z (cc j).1).val)
        (w (rr i).1 (rr i).2 + (Z (rr i).1).val) 0
  let principal (Q : choice) (rr cc : Fin (q Q) → Σ v, Fin (n v)) (cb cw : ℝ)
      (S : Finset (ForestPair (Fin (m + 1))))
      (h : ContractionHistory (q Q) S.toList.length) (pin : Fin (e Q))
      (U : {U : Finset (Fin (2 * d)) // U.card = e Q})
      (u : (Fin (m + 1) → Γ) × {δ : Fin (e Q) → Γ // δ pin = 0}) :=
    let enum : Fin (e Q) ≃ U.val :=
      (finCongr ((Fintype.card_coe U.val).trans U.property).symm).trans (Fintype.equivFin U.val).symm
    let v (i : Fin (e Q)) := (enum i).val
    let det := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S (occ Q).blackVertex (occ Q).whiteVertex (entry Q rr cc u.1) s h).det
    ∑ σ : Equiv.Perm (Fin (e Q)),
      (((occ Q).wickSign * (contractionHistorySign h : ℂ)) *
        (monomialBasis d).coord U.val
          (ExteriorAlgebra.ιMulti ℂ (e Q) (fun i => Pi.single (v (σ i)) 1))) *
        (contractionCovarianceProduct (entry Q rr cc u.1) h *
          ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y cb cw b w
            (slot Q i) (out (v (σ i))).2 (x (v (σ i))) (u.1 (slot Q i).1.1) (u.2.val (σ i))) * det
  let principalReference (Q : choice) (S) (h : ContractionHistory (q Q) S.toList.length)
      (U : Finset (Fin (2 * d))) :=
    if he : 0 < e Q then
      if hU : U.card = e Q then ∑' u, principal Q (rows Q) (cols Q) cB cW S h ⟨0, he⟩ ⟨U, hU⟩ u else 0
    else 0
  have hunit := (hbound a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁
    hw hf hExponent c₀ η hc₀ hη out hout 1 1 zero_le_one zero_le_one hExternal coef hdet).1
  have herror := (hbound a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare D a₁
    hw hf hExponent c₀ η hc₀ hη out hout r r hr.le hr.le hExternal coef hdet).2
  let reference (Q : choice) (S) (h : ContractionHistory (q Q) S.toList.length)
      (U : Finset (Fin (2 * d))) := phase * principalReference Q S h U
  let value (U : Finset (Fin (2 * d))) :=
    ∑ Q : choice, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, reference Q S h U
  refine ⟨value, ?_, ?_⟩
  · unfold LastModeMovingPlanarLabelCoefficient
    refine ⟨reference, ?_, ?_, fun _ => rfl⟩
    · intro Q S hS h hh U he hU pin
      have hplanar := lastMode_movingBBF_supportReference_hasSum_planarAtPhysicalPin
        A T hT cert L M p hi hsmall cut hprofile F z D a₁ hw hd hm hf y hy₀ hy₁ hy₂ sites
        Q.val Q.property (occ Q) S h out U hU hout pin
      obtain ⟨g, hg, hloc, hplanar⟩ := hplanar
      refine ⟨g, hg, ?_, ?_⟩
      · intro u j
        simpa only [vertex, enum, x, Function.comp_def] using hloc u j
      · let rr i := firstTreePatchEnum n
          (firstTreePatchSlotIndex n (firstTreeRoleBlackSlot (role Q) Q.property i))
        let cc i := firstTreePatchEnum n
          (firstTreePatchSlotIndex n (firstTreeRoleWhiteSlot (role Q) Q.property i))
        have hrr : rr = rows Q := funext fun i => (firstTreePatchEnum n).apply_symm_apply _
        have hcc : cc = cols Q := funext fun i => (firstTreePatchEnum n).apply_symm_apply _
        let cb₁ := 1 / Real.sqrt cut.cutoff.d.1
        let cw₁ := Real.sqrt cut.cutoff.d.1
        have hsumQ : Summable (principal Q rr cc cb₁ cw₁ S h pin ⟨U, hU⟩) := by
          have hcw₁ : cw₁ = 1 * Real.sqrt cut.cutoff.d.1 := (one_mul _).symm
          rw [hrr, hcc, hcw₁]
          exact hunit Q S hS h hh pin ⟨U, hU⟩
        have hplanarQ := (hplanar hsumQ).mul_left ((r : ℂ) ^ e Q)
        have hphase : outputPhase Q U hU ≠ 0 := by
          unfold outputPhase
          apply Finset.prod_ne_zero_iff.mpr
          intro j _
          unfold torusFirstStepImageVertexPhase
          apply mul_ne_zero _ (torusFirstStepLocalGauge_ne_zero _ _)
          cases (vertex Q U hU j).2 <;> simp [torusFirstStepImageColourSign]
        have hRef : principalReference Q S h U =
            ∑' u, principal Q (rows Q) (cols Q) cB cW S h pin ⟨U, hU⟩ u := by
          unfold principalReference
          rw [dite_eq_left he, dite_eq_left hU]
        change HasSum _ (phase * principalReference Q S h U)
        conv =>
          arg 2
          rw [hRef]
        have hscaled := hplanarQ.mul_left (outputPhase Q U hU)⁻¹
        have hcb : cB = r * cb₁ := by
          simp only [cB, cb₁, div_eq_mul_inv, one_mul]
        have hcw : cW = r * cw₁ := rfl
        have hprincipal (u : index Q pin) :
            principal Q (rows Q) (cols Q) cB cW S h pin ⟨U, hU⟩ u =
              (r : ℂ) ^ e Q * principal Q rr cc cb₁ cw₁ S h pin ⟨U, hU⟩ u := by
          rw [hrr, hcc, hcb, hcw]
          simp only [principal, lastModeUltravioletLiftedExternalEntry_scale,
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          ring
        have hsumScale : (∑' u, principal Q (rows Q) (cols Q) cB cW S h pin ⟨U, hU⟩ u) =
            (r : ℂ) ^ e Q * ∑' u, principal Q rr cc cb₁ cw₁ S h pin ⟨U, hU⟩ u := by
          rw [tsum_congr hprincipal, tsum_mul_left]
        change HasSum _ ((outputPhase Q U hU)⁻¹ *
          ((r : ℂ) ^ e Q * (outputPhase Q U hU * phase *
            ∑' u, principal Q rr cc cb₁ cw₁ S h pin ⟨U, hU⟩ u))) at hscaled
        have hlimit :
            (outputPhase Q U hU)⁻¹ * ((r : ℂ) ^ e Q * (outputPhase Q U hU * phase *
              ∑' u, principal Q rr cc cb₁ cw₁ S h pin ⟨U, hU⟩ u)) =
            phase * ∑' u, principal Q (rows Q) (cols Q) cB cW S h pin ⟨U, hU⟩ u := by
          rw [hsumScale]
          calc
            _ = ((outputPhase Q U hU)⁻¹ * outputPhase Q U hU) *
                (phase * ((r : ℂ) ^ e Q * ∑' u, principal Q rr cc cb₁ cw₁ S h pin ⟨U, hU⟩ u)) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hphase, one_mul]
        conv at hscaled =>
          arg 2
          rw [hlimit]
        refine hscaled.congr_fun ?_
        intro u
        dsimp only [vertex, enum, x, Function.comp_def, patch, slot, Γ, rr, cc,
          rows, cols, occ, e, role, label, colour, words, n]
        simp only [Equiv.symm_apply_apply, firstTreePatchSlotIndex,
          lastMode_planarBBFCoordinateSummand_scale (r := r), ← Finset.mul_sum]
        ring
    · intro Q S h U hzero
      change phase * principalReference Q S h U = 0
      unfold principalReference
      rcases hzero with he | hU
      · have he' : e Q = 0 := he
        rw [dite_eq_right (by simp [he'] : ¬ 0 < e Q), mul_zero]
      · by_cases he : 0 < e Q
        · rw [dite_eq_left he, dite_eq_right hU, mul_zero]
        · rw [dite_eq_right he, mul_zero]
  · intro err majorant
    let tree := ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
      ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
        (support (firstTreeLabelledParent S j)) (support j.succ)
    let budget := ∏ v, lastMode_movingVacuumNodeBudget (patch v)
      (coef v) (K v).det c₀ (B₀ + lastMode_ultravioletBoundaryCost C₁ r) (reserve + 2 * ε)
    have hraw : ENNReal.ofReal (∑ U, posWeight U * ‖err U‖) ≤
        ENNReal.ofReal (‖phase‖ * wind) * (ENNReal.ofReal (∏ j, (fast j + leg (label j))) * tree) := by
      dsimp only [err, value, reference]
      simp only [← Finset.mul_sum]
      exact herror
    have hfold : ‖phase‖ * (∏ i, Real.exp (reserve * (rgPlanarPatternSize (p i).1 : ℝ))) *
        (∏ j, (fast j + leg (label j))) ≤ budget :=
      htuple L M p coef (fun v => (K v).det) c₀ B₀ reserve (le_max_left _ _)
    have hrate : 0 ≤ rate := by unfold rate; positivity [hfast.column_pos]
    have hwind : 0 ≤ wind := mul_nonneg hrate (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    have hmass : ENNReal.ofReal (‖phase‖ * wind) * ENNReal.ofReal (∏ j, (fast j + leg (label j))) ≤
        ENNReal.ofReal rate * ENNReal.ofReal budget := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hwind), ← ENNReal.ofReal_mul hrate]
      apply ENNReal.ofReal_le_ofReal
      rw [show ‖phase‖ * wind * (∏ j, (fast j + leg (label j))) =
        rate * (‖phase‖ * (∏ i, Real.exp (reserve * (rgPlanarPatternSize (p i).1 : ℝ))) *
          (∏ j, (fast j + leg (label j)))) by unfold wind; ring]
      exact mul_le_mul_of_nonneg_left hfold hrate
    have hdiam : ENNReal.ofReal (∑ U, posWeight U * ‖err U‖) ≤ majorant := by
      refine hraw.trans ?_
      change _ ≤ ENNReal.ofReal rate * (ENNReal.ofReal budget * tree)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmass (show 0 ≤ tree from bot_le)
    refine ⟨hdiam, ?_⟩
    intro fac κ ρ s hfac hρ hs hscale hcD' position
    have heng := lastMode_ultravioletEngineeringError_le_diameterMass Γm position err fac κ ρ s
      hfac hρ hs hscale
    refine heng.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    simpa only [posWeight, W, hcD'] using hdiam

end TiltedIsing.Impl.Transfer
