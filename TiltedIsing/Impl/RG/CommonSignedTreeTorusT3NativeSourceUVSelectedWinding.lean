-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVMemberBareLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVMemberMarked
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSelectedSiteAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVFastRooted
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSupportReadout

/-! # The finite cutoff-zero estimate against the tuned native UV source -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach Topology

local instance uvSelectedWindingFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The finite scalar is compared with the selected bulk source on the
same tuned native member. The finite-size rate and the geometric
source-order bound are independent of temperature, twists and windows.
The remaining inputs control the compensated correction sections. -/
theorem physicalT3_nativeUV_selectedTaylor_le_of_correctionSections
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (E : Finset CoefficientRgEdge) {support lo : ℝ} (hSupport : 0 < support) (hlo : 0 < lo) :
    ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
      s.val ≤ cap →
      ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∀ (hb : β ∈ D.betaRange), ∃ N : ℕ,
      ∀ {x y : ℝ} (hx : (x,y) ∈ F.K) (i : W.weights) (d : ℝ) (sites : ℕ ≃ HexCoord)
        (a : {u : ℝ // 0 < u}) (ε : ConditionalRGDegreeParameter)
        (z : DressedSourceParameter s.val b)
        (hm : firstBulkSourceMarkedNorm
          (movingFirstStepBulkKernel
            (Classical.choice (propFermionInputCoefficientSplitting D β hb (x,y)
              (coefficientRgSlopeMemSlice F.range hx β)))
            (P.K i) P.packingSize (P.packing i) sites z) a
            ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩ 0 ≤ ENNReal.ofReal d)
        (coordinates : SourceCriticalCoordinates),
      let T : Packet8NativeTrajectoryAt hb hx i.val d :=
        ⟨W, support, s, b, P, i, rfl, sites, a, ε, z, hm, coordinates⟩
      ∀ (torus : RGTorusShape) (hT : torus ∈ D.tori),
        N ≤ torus.scale → lo ≤ (torus.scale : ℝ) * (s.val / 2) →
      ∀ (G : CoefficientRgSampledPhysicalGrid torus), IsUnitTwist G.twist →
      ∀ (S : LastModeMovingCoordinates torus G.twist) (hS : S.family = P.fast i),
        (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
      ∀ (r : ℝ), r ≠ 0 → ∀ {q : ℕ} (e : Fin (q+1) → E)
        (n : Finset HexVertex → ℕ) (loc : (W : Finset HexVertex) → HexVertex → Fin (n W))
        (site : (W : Finset HexVertex) → Fin (n W) → Pt),
        (∀ W x, x ∈ W → site W (loc W x) = torusFirstStepModeCoordinates x.1) →
      ∀ (σ : NNReal), 0 < σ → ∀ (B₀ : ℝ≥0∞), B₀ < ⊤ →
      ∀ (B : SourceWord → Raw) (s₁ A L₁ : ℝ), 0 < A → 0 < L₁ →
          let K := T.packetOne.K T.weight
          let F₀ := T.packetOne.fast T.weight
          let setup := sourceFastSetup F₀ T.parameter
          let Q := T.split
          let ℓ := T.packetOne.packingSize
          let M := T.packetOne.packing T.weight
          let gc := sourceRGShellPairing T.outer (movingNativeCorrectionSymbol T.outer)
          let J := JetKernel.localize T.outer.shell.p setup.s0.val (coefficientRgCompensatingJet setup.y)
          let U : SourceWord → Raw := fun
            | [] => T.outerInput.value
            | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f,fs)
          let marked (W : Finset HexVertex) S m := movingFirstStepMarkedWindowCoefficient Q K ℓ M T.sites T.parameter S m
            (W.image firstTreePatchVertexEquiv)
          let outerWindow (W : Finset HexVertex) := vacuumPlanarSpatial_outerWindowRaw
            (fun S => vacuumPlanarOuterOrdinaryWindow Q K ℓ M T.sites T.parameter S (W.image firstTreePatchVertexEquiv))
            (marked W) J
          ∀ (M₀ : ℝ), 0 ≤ M₀ → VacuumPlanarMemberInverseReserves setup T.outer M₀ →
          ∀ (D₀ : ℝ≥0∞), D₀ ≠ ⊤ →
          (∀ f (root : Fin (2*f)),
            (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
              firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q ℓ M K T.parameter 1
                T.fieldWeight.val (firstTreeWindowSite T.sites f) i)
                (firstTreeWindowOutput T.sites f) T.spatialWeight.val root) ≤ D₀) →
          ∀ {R : ℝ}, 0 < R →
          (∀ J, MovingFirstStepSourceDoubleSummable Q K ℓ M T.sites T.parameter R J) →
          firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q K ℓ M T.sites T.parameter)
            T.spatialWeight T.fieldWeight σ ≤ B₀ →
          AllWordPlanarEnvelopeAt gc B s₁ A L₁ →
          (∀ W w n a z, ‖outerWindow W w n a z‖ ≤ ‖B w n a z‖) →
          (∀ w n a z, ‖U w n a z‖ ≤ ‖B w n a z‖) →
          (∀ w n a z, Tendsto (fun W => outerWindow W w n a z) atTop (𝓝 (U w n a z))) →
          (∀ W V u, Summable (fun i =>
            ‖bulkVacuumBBFRow gc (vacuumPlanarSpatialRestrict V (outerWindow W)) u i‖)) →
          let aug X := grassmannScalarPart G.modes
            (physicalTorusCompensatedUVPolynomial D β (x,y) hT G S T.outer
              (P.cut i) r G.sites E X)
          ‖coefficientRgSourceTaylorReadout (fun X => Complex.log (aug X / aug 0)) e -
            coefficientRgSourceTaylorReadout (T.uvSource (E := E)) e‖ ≤
            L^(q+1) * Real.exp (-c * Real.sqrt ((torus.scale : ℝ) * (s.val / 2))) := by
  obtain ⟨cap1,hcap1,hFinite⟩ :=
    physicalT3_nativeUV_principalTaylor_le_of_memberCaps F W hexistence hparity E hSupport hlo
  obtain ⟨cap2,hcap2,hBare⟩ :=
    physicalT3_nativeUV_bareWindowTaylor_tendsto_of_memberCaps F W hexistence hparity hSupport
  obtain ⟨p,hp,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  refine ⟨min cap1 cap2, lt_min hcap1 hcap2, ?_⟩
  intro s b P hs
  obtain ⟨R,hR,L,c,hL,hc,hFinite⟩ := hFinite P (hs.trans (min_le_left _ _))
  have hBare := hBare P (hs.trans (min_le_right _ _))
  have hFast := physicalT3_nativeUV_fastWindowTaylor_tendsto_of_externalInputs_and_markedNorm
    F.D hexistence hparity (C := P.C) (fun i : W.weights => i.val) p hp
    (fun i => hpressure i.val i.property)
  refine ⟨L,c,hL,hc,?_⟩
  filter_upwards [hFinite,hBare,hFast] with β hFinite hBare hFast
  intro D hb
  obtain ⟨N,hFinite⟩ := hFinite hb
  refine ⟨N,?_⟩
  intro x y hx i d sites a ε z hm coordinates T torus hT hN hSize G hTw S hS hz r hr
    q e n loc site hSite σ hσ B₀ hB₀ B s₁ A L₁ hA hL₁
  cases S with
  | mk V z' discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    change z' = z at hz
    subst z'
    let S : LastModeMovingCoordinates torus G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    intro K F₀ P₀ Q ℓ M gc J₀ U marked outerWindow M₀ hM₀ hInv D₀ hD₀ hOrd
      Rsrc hRsrc hSum hAbs hEnvelope hDom hU hExhaust hMass aug
    have hξ := coefficientRgSlopeMemSlice F.range hx β
    have hK := P.covariance_eq i z
    have hWeight : (P.cut i).cutoff.weights = K.weights := by rw [P.cut_eq i, P.weight_eq i]; rfl
    obtain ⟨hWin,hMarked⟩ := T.uvSource_markedNorms_le_of_absoluteBudget σ hσ hB₀ hRsrc hAbs hSum
    have hMarked' := hMarked.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hB₀⟩)
    obtain ⟨hFullNZ,hFullLim⟩ := hBare hb (x,y) hξ Q i S rfl (Subtype.val ∘ e) 0 n loc site hSite
    rw [hWeight] at hFullNZ hFullLim
    have hEven : ∀ v, K.externalKernel z (-v) = K.externalKernel z v := by
      apply K.movingExternalKernel_even_of_profile
      · rw [P.scale_eq, P.weight_eq i]
        exact P.small i
      · intro k
        rw [P.weight_eq i]
        exact P.external_eq i z k
    obtain ⟨hFastNZ,hFastLim⟩ := hFast hb (x,y) hξ Q S i K (P.weight_eq i) hK hEven
      ℓ M sites (Subtype.val ∘ e) n loc site hSite hRsrc hSum a T.fieldWeight σ hσ hMarked'
    let E₀ := Finset.univ.image (Subtype.val ∘ e)
    have hSub : E₀ ⊆ E := by
      intro v hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact (e j).property
    let e₀ (j : Fin (q+1)) : E₀ := ⟨(e j).val, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hRead := physicalT3_nativeUV_outerTaylor_eq_of_sourceSubset
      T.bulk a T.fieldWeight σ hσ hMarked' hSub e₀
    have he : (fun j => (⟨(e₀ j).val, hSub (e₀ j).property⟩ : E)) = e := rfl
    rw [he] at hRead
    change Tendsto _ atTop
      (𝓝 (coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource T.bulk E₀) e₀))
      at hFastLim
    rw [hRead] at hFastLim
    have hUV := T.uvSource_taylor_eq_bare_of_memberSites σ hσ hMarked' e torus n loc site hSite
      B hA hL₁ _ M₀ hM₀ hInv D₀ hD₀ hOrd hRsrc hSum
      (fun V => (hWin (V.image firstTreePatchVertexEquiv)).trans_lt hB₀)
      hEnvelope hDom hU hExhaust hMass
      (hFastNZ.mono fun V hV => ⟨hV,hFullNZ V⟩) hFullLim hFastLim
    obtain ⟨_,hBound⟩ := hFinite (x,y) hξ Q i torus hT hN hSize
      G hTw.1 hTw.2.1 hTw.2.2 S rfl r hr e
    rw [hUV]
    have hOuter : T.outer = P.O i S.member := rfl
    simpa only [aug, hOuter, hWeight] using hBound

end TiltedIsing.Impl.RG.Weak51
