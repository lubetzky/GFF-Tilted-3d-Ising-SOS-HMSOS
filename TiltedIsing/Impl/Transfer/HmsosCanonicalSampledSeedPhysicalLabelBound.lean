-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalMatchedSum
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTorusLift
import Mathlib.Tactic

/-! # The physical regular UV comparison at one input label -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The signed torus and planar coefficients at one physical input label
obey the matched diameter-weighted bound after summing all positive-degree
outputs. The planar row admits the physical window readout on every
enumeration of its absolute periods. Its source is evaluated on the
physical lifts before the external coordinates are grouped.
Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalLabel_regularMass_le_of_fastBounds
    [LinearOrder FieldOccurrence]
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a cD : ℝ, 0 < a → a ≤ a₀ → 0 ≤ cD →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (input : Fin (m + 1) → FirstSourceCombinedInput),
      let p v := hmsosSampledUVSourceChart (input v)
      ∀ (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p i).1 : Set HexVertex)),
      (∀ i, (rgPlanarPatternSize (p i).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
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
    let d := torusFirstStepSiteCount T
    let out := torusFirstStepImageSiteEquiv T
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
    let cB := r / Real.sqrt cut.cutoff.d.1
    let cW := r * Real.sqrt cut.cutoff.d.1
    let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
    let W (U : Finset (Fin (2 * d))) := Real.exp (cD *
      Real.sqrt (lastModeOutputDiameter Γm ((fun p => -torusFirstStepModeQuotientEquiv T p) ∘ Prod.fst ∘ out) U))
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
    ∀ (bare : Fin (m + 1) → ℂ),
    let phase v := hmsosSampledUVSourceWordPhase L M (input v)
    let prefactor := (↑((m + 1).factorial) : ℂ)⁻¹ * ∏ v, phase v * (bare v / (K v).det)
    ∀ (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y)),
      prefactors.torus = prefactor →
    ∀ (_hprofile : cut.profile = firstParametersProfile) (sites : ℕ ≃ HexCoord)
      (outputs : Finset (Finset (Fin (2 * d)))) (_houtputs : ∀ U ∈ outputs, 2 ≤ U.card),
    ∃ planar : Finset (Fin (2 * d)) → ℂ,
    (∀ (U : Finset (Fin (2 * d))) {degree : ℕ} (hU : U.card = degree + 2),
    let enum := hmsosSampledUVRetainedSupportEnumeration U hU
    let o (j : Fin (degree + 2)) : HexVertex := (x (enum j).val, (out (enum j).val).2)
    let I := (Fin (m + 1) → Γ) × (Fin (degree + 2) → Γ)
    let word (δ : Fin (degree + 2) → Γ) j :=
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2)
    let X δ := Finset.univ.image (word δ)
    let window δ := firstTreeSupportWindowSize sites (X δ)
    ∀ (gen : (δ : Fin (degree + 2) → Γ) → Fin (degree + 2) → Fin (2 * window δ)),
      (∀ δ, Function.Injective (gen δ)) →
      (∀ δ j, firstTreeWindowOutput sites (window δ) (gen δ j) = word δ j) →
      (∀ δ, Finset.univ.image (gen δ) = firstTreeWindowLabels sites (window δ) (X δ)) →
    let idx := firstTreePatchSlotIndex n
    let H := HmsosSampledUVBBFHistoryIndex (firstTreeInputWordFamily words) colour
    let actual (hist : H) (d : I) :=
      let P v := hmsosSampledUVTranslateInput (d.1 v).val (physical v)
      let Sz v := (patch v).translate (d.1 v).val
      let Cv := firstStepFamilyPatchCovariance Sz D a₁
      let external := firstStepFamilyPatchConvolutionVector Sz D a₁ 1 (firstTreeWindowSite sites (window d.2))
      if Set.InjOn (QuotientAddGroup.mk' Γ) (hmsosSampledUVInputCells P : Set HexCoord) then
        hmsosSampledUVPlanarProjectionPhase out y r (X d.2) *
          hmsosSampledUVPlanarSourceIncrement E Aₑ P *
          initialEndpoint_supportSign sites (X d.2) * prefactors.plane *
            hmsosSampledUVBBFHistoryEntry Cv (firstTreeInputWordFamily words) colour idx idx
              (external ∘ label) (gen d.2) hist
      else 0
    (∀ hist, Summable (fun d => ‖actual hist d‖)) ∧
      (planar U = ∑ hist, ∑' d, actual hist d)) ∧
      (∑ U ∈ outputs, ENNReal.ofReal (W U) * ENNReal.ofReal
        ‖Δ * hmsosSampledUVSelectedTorusCoordinate T L M cut F z y out U cB cW input bare hi -
          planar U‖) ≤
      ENNReal.ofReal rate * ((ENNReal.ofReal (∏ v, sourceCost v *
        lastMode_movingVacuumNodeBudget (patch v) (bare v) (K v).det c₀
          (B₀ + lastMode_ultravioletBoundaryCost C₁ r) (reserve + 2 * ε)) * tree) /
          ((m + 1).factorial : ℝ≥0∞)) := by
  intro Cg a cD ha haa hcD Ξ _ A T hT m L M input p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    ι C₁ D a₁ hweights hkernel hExponent c₀ η hc₀ hη ε r hε hr hre hd hm hExt d out
    n patch ST K Γ Γm words label colour cB cW x W
    physical hphysical E Aₑ hE root f hsource ρ hρ hA hiₚ qₜ source Δ
    reserve rate sourceCost B₀ support edge tree bare phase prefactor prefactors hpref
    hprofile sites outputs houtputs
  have hphase (v : Fin (m + 1)) : ‖phase v‖ = 1 := by
    change ‖hmsosSampledUVSourceWordPhase L M (input v)‖ = 1
    cases input v with
    | inl q => exact firstTreeCanonicalWordPhase_norm L M q
    | inr e => exact norm_one
  have H := hmsosSampledUVMatchedTuple_regularMass_le_of_fastBounds
    F hfast a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    D a₁ hweights hkernel hExponent c₀ η hc₀ hη ε r hε hr hre hd hm hExt out out.injective
    physical hphysical E Aₑ hE root f hsource ρ hρ hA bare phase hphase
  have Hread := hmsosSampledUVPhysicalRegularHistorySum_eq_matched_of_fastBounds
    F hfast a cD ha haa hcD A hT L M p hi hsmall cut y hy₀ hy₁ hy₂ z hbare
    D a₁ hweights hkernel hExponent c₀ η hc₀ hη ε r hε hr hre hd hm hExt
    physical hphysical E Aₑ hE root f hsource ρ hρ hA bare phase hphase prefactors hpref hprofile sites
  let b i j := (patch i).black j
  let w i j := (patch i).white j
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
  let C := torusFirstTreesSelectedCovariance K (witnessMovingPhysicalPatchCovariance ST F z y)
  let ext := torusFirstTreesTransformExternal K (torusFirstTreesPhysicalExternalVector ST cut y cB cW out)
  let histories (Q : choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
    compatibleContractionHistories S.toList (occ Q).blackVertex (occ Q).whiteVertex
  let actual (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
      (h : ContractionHistory (q Q) S.toList.length) (U : Finset (Fin (2 * d))) :=
    ∑ j, torusFirstStepBBFCoordinateSummand (occ Q)
      (C.submatrix ((firstTreePatchEnum n).symm ∘ rows Q) ((firstTreePatchEnum n).symm ∘ cols Q))
      (ext ∘ slot Q) U S h j
  let torus (Q : choice) (S : Finset (ForestPair (Fin (m + 1))))
      (h : ContractionHistory (q Q) S.toList.length) (U : Finset (Fin (2 * d))) :=
    if 2 ≤ e Q ∧ U.card = e Q then Δ * actual Q S h U else 0
  let torusRow (U : Finset (Fin (2 * d))) :=
    prefactor * ∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, torus Q S h U
  let planar (U : Finset (Fin (2 * d))) :=
    prefactor * ∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, plane Q S h U
  have hT (U : Finset (Fin (2 * d))) (hU : 2 ≤ U.card) :
      torusRow U = Δ * hmsosSampledUVSelectedTorusCoordinate T L M cut F z y
        out U cB cW input bare hi := by
    let idx := firstTreePatchSlotIndex n
    let coefficient := torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words)
      colour idx idx (ext ∘ label) U
    have h := H.1 U hU
    change (∑ Q, ∑ S ∈ wickSpanningTrees, ∑ h ∈ histories Q S, torus Q S h U) =
      Δ * coefficient at h
    unfold torusRow
    rw [h]
    change prefactor * (Δ * coefficient) = Δ *
      (((m + 1).factorial : ℂ)⁻¹ *
        ((∏ v, phase v * (bare v / (K v).det)) * coefficient))
    unfold prefactor
    ring
  have hM := H.2.2
  change ENNReal.ofReal (∑ U, W U * ‖torusRow U - planar U‖) ≤ _ at hM
  refine ⟨planar, ?_, ?_⟩
  · intro U degree hU enum o I word X window gen hgen hloc hlabels idx choices body
    exact ⟨(Hread U hU gen hgen hloc hlabels).1, (Hread U hU gen hgen hloc hlabels).2.symm⟩
  · calc
      _ = ENNReal.ofReal (∑ U ∈ outputs, W U * ‖torusRow U - planar U‖) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun U _ =>
          mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
        apply Finset.sum_congr rfl
        intro U hU
        rw [hT U (houtputs U hU), ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ ENNReal.ofReal (∑ U, W U * ‖torusRow U - planar U‖) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun U _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)))
      _ ≤ _ := hM

end TiltedIsing.Impl.Transfer

end
