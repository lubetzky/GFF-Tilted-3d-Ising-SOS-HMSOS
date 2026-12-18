-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyCompactStaticClass
public import TiltedIsing.Impl.RG.GeneralFamilySourcePlaneProducer
public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalWindow
import TiltedIsing.Impl.RG.GeneralFamilyStaticEvaluatedSources
import TiltedIsing.Impl.RG.GeneralFamilyCompactSpatialRates
import Mathlib.Tactic

/-! # Compact Taylor majorants at the fixed first-step cutoff

Theorem 5.13 [`thm:bulk-first-step`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The absolute Taylor estimate is for
the original static cumulants, including marks that alone contain the root.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers
open scoped ENNReal NNReal

local instance generalFamilyStaticSourceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem staticGram_of_familyGram {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData Unit C) (D : FirstIntegrationCutoff) (hw : K.weights = D.weights)
    (hfast : ∀ x, K.covariance.kernel () x = firstIntegrationFastKernel D x)
    (hinter : ∀ x, K.covariance.interior () x = correctFastCovarianceKernel D x 0)
    {Cg u : ℝ} {W : (ℤ × ℤ) → CorrectGramSpace} {B : CorrectGramBlackForm → CorrectGramSpace}
    (h : FirstStepFamilyGramRepresentation K.covariance K.weights () Cg u W B) :
    CorrectGramRepresentation D Cg u W B := by
  refine ⟨fun form y => ?_,h.2.1,h.2.2⟩
  rw [← h.1 form y]
  cases form <;> simp only [correctGramCovariance, firstStepFamilyCovariance, hw, hfast, hinter,
    correctFastCovarianceKernel, sub_zero]

private theorem staticSourceActivity_eq {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData Unit C) (D : FirstIntegrationCutoff)
    (hw : K.weights = D.weights) (hd : C.scale = D.d.val)
    (hext : ∀ x, K.externalKernel () x =
      firstIntegrationExternalKernel D.weights firstParametersProfile.toFun (2*D.d.val) 0 x)
    {P : Type*} (input : P → FirstSourceCombinedInput) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (a c : ℝ) (coefficient : P → ℂ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace) (p : P) :
    firstSourceCombinedSpatialActivity input L T D firstParametersProfile.toFun D.d.val
        C.externalExponent a c coefficient W B p =
      firstStepFamilySourceCombinedSpatialActivity input L T K () a c coefficient W B p := by
  unfold firstSourceCombinedSpatialActivity firstStepFamilySourceCombinedSpatialActivity
    firstTreePaddedPatchEnvelope firstStepFamilyPaddedPatchEnvelope
  let S := (firstSourceCombinedData L T (input p)).2.2
  have hwhite :
      firstStepFamilyWhiteCost K () (2*Real.exp 1*c) =
        firstNodeWhiteExternalCost D.weights firstParametersProfile.toFun D.d.val
          C.externalExponent (2*Real.exp 1*c) := by
    unfold firstStepFamilyWhiteCost firstNodeWhiteExternalCost
    rw [funext hext, hd]
  have hblack :
      firstStepFamilyBlackCost K () S (2*Real.exp 1*c) =
        firstNodeBlackExternalCost S D.weights firstParametersProfile.toFun D.d.val
          C.externalExponent (2*Real.exp 1*c) := by
    funext j
    unfold firstStepFamilyBlackCost firstNodeBlackExternalCost firstStepFamilyBlackKernel
      firstBalanceBlackKernel
    simp only [hw,hd,hext]
  rw [hw,hwhite,hblack]

private theorem firstTreePatternSeries_mono_edges {P X : Type*}
    (support : P → Finset X) (act : P → ℝ≥0∞) {k₁ k₂ : X → X → ℝ≥0∞}
    (hk : ∀ x y, k₁ x y ≤ k₂ x y) (x : X) :
    firstTreePatternSeries support act k₁ x ≤ firstTreePatternSeries support act k₂ x := by
  unfold firstTreePatternSeries firstTreePatternParentTerm firstTreeSupportEdge
  gcongr
  exact hk _ _

private theorem staticEndpointEdges_le {C : FirstStepFamilyConstants} (K : FirstStepFamilyData Unit C)
    (D : FirstIntegrationCutoff) (hmajor : ∀ x, firstIntegrationFastMajorant D x ≤ K.envelope x)
    (a : ℝ) (x y : HexVertex) :
    firstTreeFastEndpointEdges D a x y ≤ firstStepFamilyEndpointEdges K a x y := by
  unfold firstTreeFastEndpointEdges firstTreeFastWeightedEdges firstStepFamilyEndpointEdges
    firstStepFamilyPatchEdges
  have h (u : ℤ × ℤ) :
      firstIntegrationTreeSpatialWeight a u * firstIntegrationFastMajorant D u ≤
        firstIntegrationTreeSpatialWeight a u * K.envelope u :=
    mul_le_mul_of_nonneg_left (hmajor u) (Real.exp_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add (ENNReal.ofReal_le_ofReal (h _))
    (ENNReal.ofReal_le_ofReal (h _))) bot_le

/-- The original window Taylor series has a single absolute majorant
on the compact static class. The real source radius and both decay
constants precede temperature, chart weight, sector, and twist. -/
theorem staticFirstStepJointSource_uniform_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet) (c : {x : ℝ // 0 < x}) {cap : ℝ} (hcap : 0 < cap)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ (d : ℝ) (hd : 0 < d), d ≤ cap ∧
    ∃ hangle : ∀ w ∈ W.weights, d ≤ liquidRootAngle₁ w / 4,
    (∀ i : W.weights,
      6*d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ ∧
      4*d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi) ∧
    ∃ (L : ℕ+) (T : W.weights → Dimers.PlaneHoneycombMatching)
      (a : {x : ℝ // 0 < x}) (R C q : ℝ),
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < q ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (family.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (family.slice β).parameterRange,
      ∀ (Q : RGCoefficientSplitCertificate (family.slice β) β hβ ξ hξ)
        (i : W.weights) (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) →
      ∀ (ρ : ℝ≥0), (ρ : ℝ) ≤ R →
        let D := firstParametersCutoff i.val d hd (hangle i.val i.property)
        let δ := C*Real.exp (-q*Real.rpow β (2/5))
        let b := ENNReal.ofReal (C*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ)))
        FirstSourcesAt Q L (T i) D firstParametersProfile.toFun d c a ρ b twist ∧
        FirstBulkSourceCardinalityAt Q L (T i) D firstParametersProfile.toFun d c.val ρ δ C twist ∧
        FirstBulkAbsoluteTaylorAt Q L (T i) D firstParametersProfile.toFun d c a ρ b twist ∧
          FirstBulkMarkedNormAt Q L (T i) D firstParametersProfile.toFun d c a ρ b twist := by
  obtain ⟨d,hd,hdcap,hangle,Kc,K,P₀,E,a₀,hscale,hspatial,hactual⟩ :=
    staticFirstStepClass_uniform W c.property.le hcap
  obtain ⟨u,a,R,hu,ha,haa,ha₁,hR,hR₁,hradius,L,T,C₀,q,H,hC₀,hq,hH,row,hrow,hrowBound,hcost,hbounds⟩ :=
    sourceCombinedSpatialRate_slice_uniform_of_inputs_and_externalInputs hexistence hparity
      K family hspatial
  let C := (1+36*Real.exp (2*a))*2*(C₀+H)
  have hC : 0 < C := by dsimp [C]; positivity
  let A : {x : ℝ // 0 < x} := ⟨a,ha⟩
  refine ⟨d,hd,hdcap,hangle,fun i => ⟨(hactual i).2.1,(hactual i).2.2.1⟩,
    L,T,A,R,C,q,hR,hR₁,hC,hq,?_⟩
  filter_upwards [hbounds] with β hβbounds
  intro hβ ξ hξ Q i twist htwist ρ hρ
  let D := firstParametersCutoff i.val d hd (hangle i.val i.property)
  obtain ⟨hw,_,_,hfast,hext,hinter,hmajor⟩ := hactual i
  change (K i).weights = D.weights at hw
  change (∀ x, (K i).externalKernel () x =
      firstIntegrationExternalKernel D.weights firstParametersProfile.toFun (2*d) 0 x) at hext
  obtain ⟨V,B,hgram,_⟩ := firstStepFamily_uniformGram (K i).covariance (K i).weights u hu ()
  have hgram' := staticGram_of_familyGram (K i) D hw hfast hinter hgram
  obtain ⟨hdet,hinteraction,hseries⟩ := hβbounds hβ ξ hξ Q i () V B hgram twist htwist
  let δ := C₀*Real.exp (-q*Real.rpow β (2/5))
  let N := ENNReal.ofReal (2*(δ+H*(ρ : ℝ)))
  let budget := ENNReal.ofReal (C*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ)))
  have houter : 2*a ≤ Kc.externalExponent := haa.trans (hspatial.external_exponent i)
  have hs : Summable (fun x => firstIntegrationSpatialWeight Kc.externalExponent x *
      ‖firstIntegrationExternalKernel D.weights firstParametersProfile.toFun (2*d) 0 x‖) := by
    simpa only [hext] using (K i).external_summable ()
  obtain ⟨hsmall,hseries⟩ := hseries ρ ρ.property hρ
  have hdet' : ∀ p : FirstTreeCanonicalInput,
      firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L (T i) p).2.2 D.weights).det ≠ 0 := by
    simpa only [hw] using hdet
  have hroot (J : Finset FirstSourceEdge) (A₀ : (HexVertex × HexVertex) → ℂ)
      (Afree : FirstSourceEdge → ℂ) (hA₀ : ∀ e, ‖A₀ e‖ ≤ (ρ : ℝ))
      (hfree : ∀ e ∈ J, ‖Afree e‖ ≤ (ρ : ℝ)) (z : HexVertex) :
      firstTreePatternSeries
        (fun p => firstTreePatchSupport (firstSourceCombinedData L (T i)
          (firstSourceFiniteInputMap J p)).2.2)
        (firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L (T i) D
          firstParametersProfile.toFun d Kc.externalExponent a c.val
          (firstSourceCombinedCoefficient Q D.weights twist A₀ J Afree ∘ firstSourceFiniteInputMap J) V B)
        (firstTreeFastEndpointEdges D (2*a)) z ≤ N := by
    rw [show firstSourceCombinedSpatialActivity (firstSourceFiniteInputMap J) L (T i) D
          firstParametersProfile.toFun d Kc.externalExponent a c.val
          (firstSourceCombinedCoefficient Q D.weights twist A₀ J Afree ∘ firstSourceFiniteInputMap J) V B =
        _ from funext (staticSourceActivity_eq (K i) D hw hscale hext _ L (T i) a c.val _ V B)]
    apply le_trans (firstTreePatternSeries_mono_edges _ _ (staticEndpointEdges_le (K i) D hmajor _) z)
    simpa only [hw] using hseries J A₀ Afree hA₀ hfree z
  have hcompare : ENNReal.ofReal ((1+36*Real.exp (2*a))* (2*(δ+H*(ρ : ℝ)))) ≤ budget := by
    apply ENNReal.ofReal_le_ofReal
    dsimp only [δ,C,budget]
    have h := mul_nonneg hH (Real.exp_nonneg (-q*Real.rpow β (2/5)))
    have h' := mul_nonneg hC₀.le ρ.property
    have hl : C₀*Real.exp (-q*Real.rpow β (2/5))+H*(ρ : ℝ) ≤
        (C₀+H)*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hl
      (by positivity : 0 ≤ (1+36*Real.exp (2*a))*2)]
  have hN : 0 ≤ δ+H*(ρ : ℝ) := by dsimp only [δ]; positivity
  have hsource := firstBulkSourcesAt_of_spatialRooted_gramMass Q L (T i) D
    firstParametersProfile.toFun d Kc.externalExponent a (3*Kc.ordinaryMass) u ρ c ha
    Kc.externalExponent_pos houter ha₁ ρ.property V B hgram' hs twist hdet' N
    ENNReal.ofReal_ne_top hroot
  change FirstSourcesAt Q L (T i) D firstParametersProfile.toFun d c A ρ
    (ENNReal.ofReal (2*(δ+H*(ρ : ℝ))) + _) twist at hsource
  rw [firstSourceAssemblyConstant_ofReal a (δ+H*(ρ : ℝ)) hN] at hsource
  refine ⟨firstSourcesAt_mono_bound Q L (T i) D firstParametersProfile.toFun d c A ρ _ _ twist
    (by
      convert hcompare using 2
      ring) hsource,?_,?_⟩
  · intro J A₀ Afree hA₀ hfree dout site hinj window
    let v := P₀/32
    let H₁ := Real.exp (12*a)*(6*Real.exp (2*v)*firstSourceFreeCost D firstParametersProfile.toFun
      d Kc.externalExponent (2*Real.exp 1*c.val) (3*Kc.ordinaryMass) u)
    have hv : 0 < v := by dsimp [v]; positivity [hspatial.numerical.pressure_pos]
    have hH₁ : 0 ≤ H₁ := by
      dsimp only [H₁]
      positivity [firstSourceFreeCost_nonneg D firstParametersProfile.toFun d Kc.externalExponent
        (2*Real.exp 1*c.val) (3*Kc.ordinaryMass) u (by positivity [c.property])]
    have hcap : H₁ ≤ H := by
      unfold H₁ firstSourceFreeCost firstNodeWhiteExternalCost firstNodeOrdinaryBlackCost
      have h := hcost i ()
      unfold firstStepFamilySourceFreeCost firstStepFamilyWhiteCost firstStepFamilyOrdinaryBlackCost at h
      rw [funext hext, hscale] at h
      exact h
    have hrow' (z : HexVertex) :
        (∑' y, firstTreeFastEndpointEdges D (2*a) z y) ≤ ENNReal.ofReal row :=
      (ENNReal.tsum_le_tsum (staticEndpointEdges_le (K i) D hmajor (2*a) z)).trans (hrowBound i z)
    have hhalf : 4*(ENNReal.ofReal row*ENNReal.ofReal (δ+H₁*(ρ : ℝ))/ENNReal.ofReal v) ≤
        (1/2 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_mul hrow.le, ← ENNReal.ofReal_div_of_pos hv,
        ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply ENNReal.ofReal_le_ofReal
      have hb : 8*row*(δ+H₁*(ρ : ℝ)) ≤ v := by
        apply le_trans _ hsmall
        gcongr
      rw [← mul_div_assoc, div_le_iff₀ hv]
      linarith
    have hden : (1/2 : ℝ≥0∞) ≤
        1-4*(ENNReal.ofReal row*ENNReal.ofReal (δ+H₁*(ρ : ℝ))/ENNReal.ofReal v) := by
      have hh := tsub_le_tsub_left hhalf (1 : ℝ≥0∞)
      norm_num at hh ⊢
      exact hh
    have hi := (firstBulkCanonicalWindow_split_bound Q L (T i) D firstParametersProfile.toFun
      d Kc.externalExponent a c.val (3*Kc.ordinaryMass) u v δ ρ row c.property.le hv
      (by dsimp [δ]; positivity) ρ.property (hρ.trans hR₁)
      V B hgram' twist htwist J A₀ Afree hfree hrow' (by
        intro root
        rw [show firstSourceCombinedSpatialActivity (fun p => Sum.inl p) L (T i) D
              firstParametersProfile.toFun d Kc.externalExponent a c.val
              (fun p => rgPlanarPatternSourceMultiplier p.1 A₀ *
                firstTreeCanonicalInputCoefficient Q D.weights twist p) V B =
            _ from funext (staticSourceActivity_eq (K i) D hw hscale hext _ L (T i) a c.val _ V B)]
        simpa only [hw] using hinteraction A₀ (fun e => by
          apply (hA₀ e).trans (hρ.trans _)
          exact hradius) root)
      site hinj window ha.le Kc.externalExponent_pos.le hs hdet'
      (hhalf.trans_lt (by norm_num))).1
    change _ ≤ (window.card : ℝ≥0∞)*ENNReal.ofReal (C*Real.exp (-q*Real.rpow β (2/5))) +
      (J.card : ℝ≥0∞)*ENNReal.ofReal (C*(ρ : ℝ))
    have hC₄ : 4*(C₀+H) ≤ C := by
      dsimp only [C]
      have he : 1 ≤ Real.exp (2*a) := Real.one_le_exp (by positivity)
      nlinarith [mul_nonneg (show 0 ≤ Real.exp (2*a)-1 by linarith) (by positivity : 0 ≤ C₀+H)]
    apply hi.trans
    change _ / (1-4*(ENNReal.ofReal row*ENNReal.ofReal (δ+H₁*(ρ : ℝ))/ENNReal.ofReal v)) ≤ _
    refine (ENNReal.div_le_div_left hden _).trans ?_
    calc
      _ = (window.card : ℝ≥0∞)*ENNReal.ofReal (2*δ) +
          (J.card : ℝ≥0∞)*ENNReal.ofReal (4*(H₁*(ρ : ℝ))) := by
        rw [div_eq_mul_inv]
        norm_num only [inv_div,inv_one,div_one]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
        ring
      _ ≤ _ := add_le_add
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
          change 2*(C₀*Real.exp (-q*Real.rpow β (2/5))) ≤ _
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))))
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) ρ.property)))
  have hraw (J : Finset FirstSourceEdge) (sites : ℕ ≃ HexCoord) (n : ℕ) (root : FieldOccurrence) :
      (∑' j : FirstTreeInputTupleIndex (FirstSourceFiniteInput J), ∑' m : FirstBulkSourceMultiIndex,
        ENNReal.ofReal ((ρ : ℝ)^firstBulkSourceDegree m) *
        firstBulkMarkedPolynomialNorm
          ((firstBulkTupleTaylorCoefficient (firstSourceFiniteInputMap J ∘ j.2) m : ℂ) •
            firstSourceCombinedSeriesTerm (firstSourceFiniteInputMap J)
              (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J)
              L (T i) D firstParametersProfile.toFun d c.val (firstTreeWindowSite sites n) j)
          (firstTreeWindowOutput sites n)
          (m.support.biUnion firstBulkSourceEdgeOccurrences) a root) ≤ budget := by
    have hbare (p : FirstSourceFiniteInput J)
        (hp : (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) p ≠ 0) :
        (selectedPatchMatrix (firstSourceCombinedData L (T i) (firstSourceFiniteInputMap J p)).2.2 D.weights).det ≠ 0 := by
      cases p with
      | inl p =>
        rw [← hw]
        exact hdet p (by simpa only [hw, Function.comp_apply, firstSourceFiniteInputMap,
          firstSourceBareCoefficient, Sum.map_inl, id_eq] using hp)
      | inr e => simp [firstSourceFiniteInputMap,firstSourceCombinedData,firstSourceFreePatch_matrix]
    have he : (fun p : FirstSourceFiniteInput J =>
        (firstSourceInputMajorant ρ (firstSourceFiniteInputMap J p) : ℂ) *
          (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) p) =
        firstSourceCombinedCoefficient Q D.weights twist (fun _ => (ρ : ℂ)) J
          (fun _ => (ρ : ℂ)) ∘ firstSourceFiniteInputMap J := by
      funext p
      dsimp only [Function.comp_apply]
      rw [firstSourceCombinedCoefficient_eq_bare,firstSourceInputFactor_constant]
    have hcoord : (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) = firstTreeWindowOutput sites n := by
      funext j
      exact Prod.ext rfl (firstTreeWindowOutput_coordinate sites n j).symm
    have hinj : Function.Injective (fun j => ((firstTreeWindowOutput sites n j).1,
        firstTreeOutputCoordinate (firstTreeWindowSite sites n) j)) := by
      rw [hcoord]
      exact firstTreeWindowOutput_injective sites n
    have happ := firstBulkTaylorSeries_bound_of_rooted (firstSourceFiniteInputMap J)
      L (T i) D firstParametersProfile.toFun d Kc.externalExponent a c.val ha.le
      Kc.externalExponent_pos.le houter ha₁ c.property.le hs (firstTreeWindowSite sites n)
      (sites.injective.comp Fin.val_injective) (fun j => (firstTreeWindowOutput sites n j).1) root
      hinj (3*Kc.ordinaryMass) u V B hgram'
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) hbare
      ρ ρ.property N (by
        intro z
        rw [he]
        simp_rw [← firstSourceCombinedPattern_support L (T i)]
        exact hroot J (fun _ => (ρ : ℂ)) (fun _ => (ρ : ℂ))
          (fun _ => by simp [Complex.norm_real]) (fun _ _ => by simp [Complex.norm_real]) z)
    rw [hcoord] at happ
    refine happ.trans ?_
    rw [← ENNReal.ofReal_ofNat 36, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    dsimp only [N,budget]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(δ+H*(ρ : ℝ)))]
    simpa only [mul_comm (2*(δ+H*(ρ : ℝ))) _] using hcompare
  constructor
  · intro J sites
    unfold firstBulkSourceMarkedAbsoluteSeries
    refine iSup_le fun root => ?_
    refine (firstBulkGlobalTaylorCoefficient_absolute_bound _ _ L (T i) D
      firstParametersProfile.toFun d c.val a sites ρ _ root (fun n => hraw J sites n root)).trans_eq' ?_
    apply tsum_congr
    intro j
    apply tsum_congr
    intro S
    apply tsum_congr
    intro μ
    by_cases hz : root ∈ firstBulkSourceMarkedSupport S μ
    · simp only [hz, ite_true, firstBulkGlobalTaylorCoefficient_norm_scale]
      rfl
    · simp only [hz, ite_false]
  · intro J sites window
    apply firstBulkWindowTaylorKernel_bound_of_marked _ _ L (T i) D firstParametersProfile.toFun d sites window A c ρ _
    exact fun n root => hraw J sites n root

/-- The absolute Taylor and input-window marked estimates at the compact
static cutoff, projected from the joint static estimate. -/
theorem staticFirstStepAbsoluteTaylor_uniform_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (W : CoefficientRgCompactLiquidWeightSet) (c : {x : ℝ // 0 < x}) {cap : ℝ} (hcap : 0 < cap)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ (d : ℝ) (hd : 0 < d), d ≤ cap ∧
    ∃ hangle : ∀ w ∈ W.weights, d ≤ liquidRootAngle₁ w / 4,
    ∃ (L : ℕ+) (T : W.weights → Dimers.PlaneHoneycombMatching)
      (a : {x : ℝ // 0 < x}) (R C q : ℝ),
      0 < R ∧ R ≤ 1 ∧ 0 < C ∧ 0 < q ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (family.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (family.slice β).parameterRange,
      ∀ (Q : RGCoefficientSplitCertificate (family.slice β) β hβ ξ hξ)
        (i : W.weights) (twist : Fin 3 → ℂ), (∀ r, ‖twist r‖ = 1) →
      ∀ (ρ : ℝ≥0), (ρ : ℝ) ≤ R →
        let D := firstParametersCutoff i.val d hd (hangle i.val i.property)
        let b := ENNReal.ofReal (C*(Real.exp (-q*Real.rpow β (2/5))+(ρ : ℝ)))
        FirstBulkAbsoluteTaylorAt Q L (T i) D firstParametersProfile.toFun d c a ρ b twist ∧
          FirstBulkMarkedNormAt Q L (T i) D firstParametersProfile.toFun d c a ρ b twist := by
  obtain ⟨d,hd,hdcap,hangle,_,L,T,a,R,C,q,hR,hR₁,hC,hq,h⟩ :=
    staticFirstStepJointSource_uniform_of_externalInputs family W c hcap hexistence hparity
  refine ⟨d,hd,hdcap,hangle,L,T,a,R,C,q,hR,hR₁,hC,hq,?_⟩
  filter_upwards [h] with β hβ
  intro hmem ξ hξ Q i twist htwist ρ hρ
  exact (hβ hmem ξ hξ Q i twist htwist ρ hρ).2.2

end TiltedIsing.Impl.RG.Weak51

