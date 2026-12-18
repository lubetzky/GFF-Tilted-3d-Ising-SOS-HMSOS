-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightEndpoint
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence
import TiltedIsing.Impl.RG.FirstStepFamilyDomination
import TiltedIsing.Impl.RG.MovingFirstIntegrationCoefficientBounds
import Mathlib.Tactic

/-! # The signed first-step norm at a prescribed spatial reserve -/

public section

namespace TiltedIsing.Impl.RG

open Classical Dimers Filter Grassmann Lozenge
open scoped ENNReal BigOperators

/-- Thin and fat node estimates for the chosen spatial exponent.
The edge and pressure reserves are checked on this same exponent. -/
private theorem canonicalDomination_at_exponent_of_externalInputs
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (c a : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) *
      Real.sqrt C.scale ≤ freeDimerPressure D.weights / 32)
    (hares : 12 * a ≤ freeDimerPressure D.weights / 4) :
    ∃ u K : ℝ, 0 < u ∧ 0 < K ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching,
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
      ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
      ∀ member : ι,
      ∀ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      FirstStepFamilyGramRepresentation D.covariance D.weights member (3 * C.ordinaryMass) u W B →
      ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P, false) ≤
        firstTreeThinPatternActivity F β K P) ∧
      (∀ P, firstStepFamilyCanonicalNodeActivity Q L T D member twist a c W B (P, true) ≤
        firstTreeFatPatternActivity F β ξ (freeDimerPressure D.weights / 2) P) := by
  obtain ⟨u,hu,L,T,hfat⟩ := firstStepFamilyCanonicalParameters_of_smallScale_and_externalInputs
    hexistence hparity D F (2*Real.exp 1*c) (by positivity) hsmall
  let K := firstStepFamilyThinConstant C (2*Real.exp 1*c) u
  have hK : 0 < K := by
    dsimp [K,firstStepFamilyThinConstant]
    have := C.externalMass_pos
    have := C.ordinaryMass_pos
    have := C.scale_pos
    positivity
  refine ⟨u, K * Real.exp (6 * a), hu, by positivity, L, T, ?_⟩
  filter_upwards [hfat] with β hβfat
  intro hβ ξ hξ Q member W B hgram twist htwist
  have hfat' := hβfat hβ ξ hξ Q member W B hgram twist htwist
  refine ⟨?_,?_,?_⟩
  · rintro ⟨P,label⟩ hcoef
    cases label
    · rw [firstTreeCanonicalInputData_thin_matrix]; simp
    · have hactive : Q.planarFatPart P ≠ 0 := by
        intro he
        apply hcoef
        simp [firstTreeCanonicalInputCoefficient,he]
      exact (hfat' P hactive).1
  · intro P
    exact firstStepFamilyCanonicalThinActivity_le_of_envelope Q L T D member twist a c K W B P
      (firstStepFamilyCanonicalThinEnvelope D F L T (2*Real.exp 1*c) u (by positivity) hu member W B
        hgram β hβ ξ hξ Q twist htwist P)
  · intro P
    exact firstStepFamilyCanonicalFatActivity_le_of_envelope Q L T D member twist a c
      (freeDimerPressure D.weights) W B hares P (fun hactive => (hfat' P hactive).2)

/-- Bound the marked positive series at a prescribed exponent. This
keeps the actual signed coefficient and the same packing across all
degrees. Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
private theorem canonicalMarkedRate_at_exponent_of_externalInputs
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (c a : {u : ℝ // 0 < u})
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val) *
      Real.sqrt C.scale ≤ freeDimerPressure D.weights / 32)
    (hae : 2 * a.val ≤ C.rowExponent) (hab : 2 * a.val ≤ C.externalExponent)
    (hares : 12 * a.val ≤ freeDimerPressure D.weights / 4) (haone : 2 * a.val ≤ 1) :
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching, ∃ C₀ q : ℝ, 0 < C₀ ∧ 0 < q ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
    ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
    ∀ (d : ℕ) (site : Fin d → ℤ × ℤ), Function.Injective site →
      ∀ (y : ι) (colour : Fin (2 * d) → Fin 4) (root : Fin (2 * d)),
        (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i)
            (fun j => (colour j, firstTreeOutputCoordinate site j)) a root) ≤
          ENNReal.ofReal (C₀ * Real.exp (-q * Real.rpow β (2 / 5))) := by
  obtain ⟨u, K, hu, _, L, T, hdom⟩ :=
    canonicalDomination_at_exponent_of_externalInputs hexistence hparity D F c a
      c.property.le hsmall hares
  have hc := c.property.le
  let P := freeDimerPressure D.weights / 2
  have hP : 0 < P := half_pos (fatPatternPositivePressure D.weights).2
  obtain ⟨C₁,q,hC₁,hq,hrate⟩ := firstTreeAdmissiblePatternSeries_rate_of_row F K P hP
    (firstStepFamilyEndpointEdges D (2*a)) (8*C.rowMass)
    (by positivity [C.rowMass_pos]) (firstStepFamilyEndpointEdges_row_le D (2 * a.val) hae)
  refine ⟨L, T, 36 * Real.exp (2 * a.val) * C₁, q, by positivity, hq, ?_⟩
  filter_upwards [hdom,hrate] with β hdom hrate
  intro hβ ξ hξ Q twist htwist d site hinj
  let δ := ENNReal.ofReal (C₁ * Real.exp (-q * Real.rpow β (2/5)))
  let support := fun p : FirstTreeCanonicalInput =>
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let k := firstStepFamilyEndpointEdges D (2*a)
  let A (p : FirstTreeCanonicalInput) :=
    if p.2 then firstTreeFatPatternActivity F β ξ P p.1 else firstTreeThinPatternActivity F β K p.1
  have hA (x : HexVertex) : firstTreePatternSeries support A k x ≤ δ :=
    (firstTreeCanonicalPatternSeries_le A F β K ξ P (by intro p; rfl) (by intro p; rfl) k x).trans
      (hrate hβ ξ hξ x)
  have hdata (y : ι) : ∃ W B,
      FirstStepFamilyGramRepresentation D.covariance D.weights y (3*C.ordinaryMass) u W B ∧
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      ∀ p, firstStepFamilyCanonicalNodeActivity Q L T D y twist a c W B p ≤ A p := by
    obtain ⟨W,B,hgram,_⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
    obtain ⟨hdet,ht,hf⟩ := hdom hβ ξ hξ Q y W B hgram twist htwist
    refine ⟨W,B,hgram,hdet,?_⟩
    rintro ⟨p, b⟩
    cases b
    · exact ht p
    · exact hf p
  have hbudget : 2*(δ*(18*ENNReal.ofReal (Real.exp (2*a)))) =
      ENNReal.ofReal ((36 * Real.exp (2*a) * C₁) * Real.exp (-q * Real.rpow β (2/5))) := by
    let t := Real.exp (-q * Real.rpow β (2/5))
    have ht : 0 ≤ C₁ * t := mul_nonneg hC₁.le (Real.exp_pos _).le
    change 2*(ENNReal.ofReal (C₁*t)*(18*ENNReal.ofReal (Real.exp (2*a)))) =
      ENNReal.ofReal ((36 * Real.exp (2*a) * C₁) * t)
    calc
      _ = ENNReal.ofReal (2 * ((C₁*t)*(18*Real.exp (2*a)))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul ht,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18)]
        norm_num only [ENNReal.ofReal_ofNat]
      _ = _ := congrArg ENNReal.ofReal (by ring)
  intro y colour root
  obtain ⟨W,B,hgram,hdet,hactivity⟩ := hdata y
  have hroot (x : HexVertex) :=
    (firstTreeCanonicalPatternSeries_le
      (firstStepFamilyCanonicalNodeActivity Q L T D y twist a c W B)
      F β K ξ P (fun p => hactivity (p,false)) (fun p => hactivity (p,true)) k x).trans
      (hrate hβ ξ hξ x)
  rw [← hbudget]
  exact (ENNReal.tsum_le_tsum (fun i =>
    (firstStepFamilySourceSeries_markedNorm_eq Q L T D y twist a c site
      (fun j => (colour j, firstTreeOutputCoordinate site j)) root hdet i).le)).trans
    (firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L T D y twist a c a.property.le
      C.externalExponent_pos.le hab haone hc (D.external_summable y) site hinj colour root
      (3*C.ordinaryMass) u W B hgram δ hroot)

/-- For the actual physical first step, a prescribed anchored exponent
supplies its temperature rate before the chart point and the packing.
The four numerical reserves are the edge, fat-node and tree bounds
at this exponent (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosEqualWeight_anchoredRate_at_exponent_of_externalInputs
    [LinearOrder FieldOccurrence] {c : ℝ} (hc : 0 < c)
    (A : HmsosEqualWeightMovingSourceClass c) (a : {u : ℝ // 0 < u})
    (hae : 2 * a.val ≤ A.constants.rowExponent) (hab : 2 * a.val ≤ A.constants.externalExponent)
    (hares : 12 * a.val ≤ freeDimerPressure A.data.weights / 4) (haone : 2 * a.val ≤ 1)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ Cd cd : ℝ, 0 < Cd ∧ 0 < cd ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (hmsosEqualWeightFamily.slice β).betaRange)
          (Q : RGCoefficientSplitCertificate (hmsosEqualWeightFamily.slice β) β hβ () trivial)
          (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        ∀ y, anchoredKernelNorm (movingFirstStepSignedKernel Q A.data L T 1 sites y) a ⟨c, hc⟩ ≤
          ENNReal.ofReal (Cd * Real.exp (-cd * Real.rpow β (2 / 5))) := by
  have hsmall : firstStepFamilyExternalCostConstant A.constants (2 * Real.exp 1 * c) *
      Real.sqrt A.constants.scale ≤ freeDimerPressure A.data.weights / 32 := by
    rw [A.weight]
    exact A.exterior_margin
  obtain ⟨L₀, T₀, Cd, cd, hCd, hcd, hrate⟩ :=
    canonicalMarkedRate_at_exponent_of_externalInputs hexistence hparity A.data
      (hmsosEqualWeightFamily.slice 0) ⟨c, hc⟩ a hsmall hae hab hares haone
  refine ⟨Cd, cd, hCd, hcd, hrate.mono ?_⟩
  intro β hrate hβ Q L T sites y
  rw [movingFirstStepSignedKernel_packing_independent Q A.data L₀ L T₀ T 1 sites y]
  apply movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L₀ T₀ A.data y sites a ⟨c, hc⟩ _
    ENNReal.ofReal_ne_top
  intro n root
  let site := firstTreeWindowSite sites n
  have hn := hrate hβ () trivial Q (fun _ => 1) (by simp) n site
    (sites.injective.comp Fin.val_injective) y (fun j => (firstTreeWindowOutput sites n j).1) root
  have he : (fun j => ((firstTreeWindowOutput sites n j).1, firstTreeOutputCoordinate site j)) =
      firstTreeWindowOutput sites n := by
    funext j
    exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
  rwa [he] at hn

end TiltedIsing.Impl.RG
