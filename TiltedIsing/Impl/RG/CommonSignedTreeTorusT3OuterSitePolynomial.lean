-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSiteEmission
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterChildCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates

/-! # Pointwise UV input on the original histories at a primitive cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Balance removes the same number of black and white slots. Each
primitive endpoint has even degree, so every emitted UV word has even degree. -/
theorem physicalT3OuterEmittedDegree_even
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n) :
    Even (physicalT3OuterEmittedDegree h) := by
  let word := physicalTorusOuterWords h.1
  let role := firstTreeChoiceRole (fun j => (firstTreeInputSlotLabel word j).2 != 0) h.2.1.val
  have hcard := Fintype.card_congr (firstTreeBalancedRoleEnum role h.2.1.property)
  simp only [Fintype.card_fin] at hcard
  have he : Even (Fintype.card (FirstTreeInputSlot word)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hw (i : Fin k) : Even (word i).length :=
      torusFirstTreesPatternWord_length_even (torusFirstTreesInputPattern (h.1 i))
    choose half hh using hw
    refine ⟨∑ i, half i, ?_⟩
    simp only [hh, Finset.sum_add_distrib]
  obtain ⟨d, hd⟩ := he
  change Even (firstTreeRoleCount role .external)
  exact Nat.even_iff.mpr (by omega)

/-- The existing UV coordinate summand with its exterior coordinate
left unevaluated. The channel uses the original assignments, compatible
deletion and grouped residual determinant. -/
@[expose] noncomputable def physicalT3OuterEmissionAmplitude
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    {k n : ℕ}
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (h : PhysicalTorusOuterHistory J k n) : ℂ :=
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
  let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
  let ext := L ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role h.2.1.property
  let hist := h.2.2.2.1.val
  let P := h.2.2.1.val
  outerBBFProduct P f.blackVertex f.whiteVertex hist
    ((k.factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ) *
      ∏ j, ext j (h.2.2.2.2 j))
    (fun j => physicalTorusOuterAmplitude D β ξ hT cut y X (h.1 j)) (C.submatrix b v)

private theorem outerHistoryRow_coord
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    {k n : ℕ}
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (I : Finset (Fin (2 * n))) (h : PhysicalTorusOuterHistory J k n) :
    physicalTorusOuterHistoryRow D β ξ hT cut y X C L I h =
      (monomialBasis n).coord I
        (physicalT3OuterEmissionAmplitude D β ξ hT cut y X C L h •
          physicalT3OuterEmittedWord h) := by
  rw [map_smul, smul_eq_mul]
  unfold physicalTorusOuterHistoryRow torusFirstStepBBFCoordinateEntry
    torusFirstStepBBFCoordinateSummand physicalT3OuterEmissionAmplitude physicalT3OuterEmittedWord
    outerBBFProduct outerResidualIntegral
  simp only [Function.comp_def]
  ring

/-- The labelled source coefficient of an original UV multiplier is
its allocated derivative sum before evaluation of any emitted generator. -/
theorem physicalT3OuterEmissionAmplitude_eq_allocatedSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n) :
    coefficientRgSourceTaylorReadout (fun X => physicalT3OuterEmissionAmplitude D β ξ hT cut y
        (torusFirstStepProjectSources T E X) C L h) w =
      ∑ owner : Fin m → Fin k, physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L h owner := by
  let endpoint (v : Fin k) (X : CoefficientRgFiniteSource E) :=
    physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (h.1 v)
  let f (X : CoefficientRgFiniteSource E) := ∏ v, endpoint v X
  have ha (v : Fin k) : AnalyticAt ℂ (endpoint v) 0 :=
    outerSourceAmplitude_analyticAt D β ξ hT cut y E (h.1 v) 0
  have hf : AnalyticAt ℂ f 0 := Finset.univ.analyticAt_fun_prod (fun v _ => ha v)
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.2.1.val
  let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
  let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
  let ext := L ∘ physicalTorusOuterWordVector ∘ label ∘ firstTreeRoleExternalSlot role h.2.1.property
  let hist := h.2.2.2.1.val
  let P := h.2.2.1.val
  let channel : ℂ := (k.factorial : ℂ)⁻¹ *
    (a.wickSign * (contractionHistorySign hist : ℂ) *
      contractionCovarianceProduct (C.submatrix b v) hist *
      (∫ s in Set.Icc (fun _ : P => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix P a.blackVertex a.whiteVertex (C.submatrix b v) s hist).det)) *
    ∏ j, ext j (h.2.2.2.2 j)
  have hfun : (fun X => physicalT3OuterEmissionAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E X) C L h) = fun X => channel • f X := by
    funext X
    rw [smul_eq_mul]
    unfold physicalT3OuterEmissionAmplitude channel f endpoint outerBBFProduct outerResidualIntegral
    ring
  unfold coefficientRgSourceTaylorReadout
  rw [hfun, iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  change _ * (_ * iteratedFDeriv ℂ m (fun X => ∏ v, endpoint v X) 0 (fun j => Pi.single (w j) 1)) = _
  rw [iteratedFDeriv_prod_eq_sourceAllocations endpoint ha, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  unfold physicalT3OuterAllocatedAmplitude outerBBFProduct outerResidualIntegral channel
  dsimp only [endpoint, a, word, label, role, hist, ext, P, b, v]
  ring

/-- The pointwise UV logarithm after primitive truncation. Keeping the
source argument free allows the next independent moment to consume this
word presentation before its own source derivative is taken. -/
theorem physicalT3OuterLogOrderAtInputs_eq_sitePolynomial
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (inputs : Finset (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace G.modes)
    (k : ℕ) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := {h : PhysicalTorusOuterHistory J (k + 1) G.modes // ∀ v, h.1 v ∈ inputs}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1) =
      ∑ h : H, physicalT3OuterSiteEmission G A h.val
        (physicalT3OuterEmissionAmplitude F β ξ hT cut y
          (torusFirstStepProjectSources T E X) C L h.val) := by
  intro J H
  let _ : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let Xq := torusFirstStepProjectSources T E X
  let M := ExteriorAlgebra.map (LinearMap.id.prod L)
  let Y (p : ↥inputs) := physicalTorusOuterSiteInput F β ξ hT cut y Xq p.val
  let V := ∑ p, Y p
  have hseries : firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, M (Y p)) =
      firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp M.toLinearMap) V := by
    rw [← map_sum M Y Finset.univ]
    ext j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_pow, V]
  have hlog : physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1) =
      ∑ p : Fin (k + 1) → ↥inputs, (((k + 1).factorial : ℂ)⁻¹) •
        gaussianCovarianceJointCumulant C (fun i => M (Y (p i))) := by
    rw [firstSourceGaussianTupleCumulant_log_coefficient (m := k+1) C (fun p => M (Y p)), hseries]
    rfl
  have hout : physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1) =
      ∑ h : H, physicalT3OuterEmissionAmplitude F β ξ hT cut y Xq C L h.val •
        physicalT3OuterEmittedWord h.val := by
    apply (monomialBasis G.modes).ext_elem
    intro I
    change (monomialBasis G.modes).coord I _ = (monomialBasis G.modes).coord I _
    let row (h : H) := physicalTorusOuterHistoryRow F β ξ hT cut y Xq C L I h.val
    rw [hlog, map_sum, map_sum, ← (show ∑ h : H, row h = _ from
      Finset.sum_congr rfl (fun h _ => outerHistoryRow_coord F β ξ hT cut y Xq C L I h.val)),
      ← (physicalT3OuterInputHistoryEquiv (k := k + 1) (n := G.modes) inputs).sum_comp row,
      Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    exact outerInputTuple_coord_eq_sum F β ξ hT cut y Xq C L I (Subtype.val ∘ p)
  simp only [physicalT3OuterSiteEmission_eq_emittedWord]
  exact hout

end TiltedIsing.Impl.RG.Packet3

