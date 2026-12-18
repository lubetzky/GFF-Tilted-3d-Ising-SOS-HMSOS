-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSelectedWinding
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionScaleCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberInverses
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedWindowInputs
import Mathlib.Tactic

/-! # Uniform positive-source UV winding on the native tuning route -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach Topology

local instance uvUniformWindingFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- On a supplied packet chosen under the common outer cap, the
positive-source cutoff-zero finite scalar differs from the selected
native bulk ultraviolet readout by the winding factor (Lemma 5.36 [`lem:finite-size-source-kernels`]).
The correction envelope and section budgets are produced on the supplied
member. The spatial exponent may be any positive exponent below the
common cap, and the auxiliary site windows may use any compatible indexing. -/
theorem physicalT3_nativeUV_selectedTaylor_le_of_memberCaps
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (E : Finset CoefficientRgEdge) {support lo p : ℝ} (hSupport : 0 < support) (hlo : 0 < lo)
    (hp : 0 < p) (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) :
    ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
      s.val ≤ cap → b ≤ 1 →
      let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
      VacuumPlanarMemberOuterCap P.C field.val p →
      ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
      ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∀ (hb : β ∈ D.betaRange), ∃ N : ℕ,
      ∀ {x y : ℝ} (hx : (x,y) ∈ F.K) (i : W.weights) (d : ℝ) (sites : ℕ ≃ HexCoord)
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
      let aug X := grassmannScalarPart G.modes
        (physicalTorusCompensatedUVPolynomial D β (x,y) hT G S T.outer
          (P.cut i) r G.sites E X)
      ‖coefficientRgSourceTaylorReadout (fun X => Complex.log (aug X / aug 0)) e -
        coefficientRgSourceTaylorReadout (T.uvSource (E := E)) e‖ ≤
        L^(q+1) * Real.exp (-c * Real.sqrt ((torus.scale : ℝ) * (s.val / 2))) := by
  obtain ⟨capW,hcapW,hW⟩ :=
    physicalT3_nativeUV_selectedTaylor_le_of_correctionSections F W hexistence hparity E hSupport hlo
  obtain ⟨capI,hcapI,hInv⟩ := vacuumPlanar_memberInverseReserves_of_supportBound support p hSupport hp
  obtain ⟨cap₀,κ,ρ,δ,Ci,Cg,Cp,Cn,Gn,Cp',hcap₀,hcap₀',hκ,hρ,hδ,hCi,hCg,hCp,hCn,hGn,hCp',hCaps,hShell⟩ :=
    vacuumPlanar_memberScaleCaps_of_supportBound ε support hSupport (min capW capI)
      (lt_min hcapW hcapI)
  obtain ⟨cap,budget,hcap,hcap',hBudget,hBudgetδ,hUVScale,hPointSmall⟩ :=
    physicalT3_nativeUV_correctionScaleCaps_of_memberScaleCaps ε (Cp := Cp) hcap₀ hρ hδ hCaps
  refine ⟨cap,hcap,?_⟩
  intro s b P hs hb field hOuterCap
  have hs₀ := hs.trans hcap'
  have hfield : 1 ≤ field.val := (le_div_iff₀ ε.property.1).mpr (by linarith [ε.property.2])
  have hPress (i : W.weights) : p ≤ freeDimerPressure (P.K i).weights := by
    rw [P.weight_eq i]
    exact hpressure i
  obtain ⟨aCap,σ,B,Rsrc,hσ,hB,hRsrc,hOuter⟩ :=
    vacuumPlanar_memberOuterBudgets_of_outerCap P.K F.D hexistence hparity field hfield p hp hPress hOuterCap
  refine ⟨aCap,fun a ha => ?_⟩
  obtain ⟨L,c,hL,hc,hW⟩ := hW (P := P) (hs₀.trans (hcap₀'.trans (min_le_left _ _)))
  refine ⟨L,c,hL,hc,?_⟩
  let dOrd := vacuumPlanarMemberOrdinaryBudget s.val a.val budget
  have hdOrd := vacuumPlanarMemberOrdinaryBudget_pos s.property a.property hBudget
  let k := min κ (a.val/8)
  have hk : 0 < k := lt_min hκ (by positivity [a.property])
  have hkle : k ≤ κ := min_le_left _ _
  have hScaleCaps := hUVScale s.val b s.property hs hb
  obtain ⟨_,_,_,hDegree,_⟩ := hScaleCaps.activities
  filter_upwards [hW,hOuter dOrd hdOrd] with β hW hOuter
  intro D hβ
  obtain ⟨N,hW⟩ := hW hβ
  refine ⟨N,?_⟩
  intro x y hx i d sites z hm coordinates T torus hT hN hSize G hTw S hS hz r hr
    q e n loc site hSite aug
  let Q := T.split
  let O := T.outer
  let K := P.K i
  let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  have hF : (P.fast i).source.chart = kasteleynFamilyChart i.val := rfl
  have hO : S2PhysicalChart (P.fast i) z O := P.chart i z
  have hSupport' := (P.support_eq i).le
  have hK := P.covariance_eq i z
  have hsO : infraredScale O.shell 0 = s.val := T.outerScale_zero_eq
  have hShellAt := hShell i.val (P.fast i) hF hSupport' hs₀ z O hO
  have hBand : firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val ≤ P.d := by
    have hSup : firstStepFamilyMovingSupportConstant (P.fast i).source = support := P.support_eq i
    rw [hSup, show (P.fast i).s₀ = s from rfl, P.d_eq]
  have hInverse := hInv P.C s (hs₀.trans (hcap₀'.trans (min_le_right _ _)))
    i.val (P.fast i) z O K P.d hF hSupport' hBand (P.inside i) rfl hO hK ε κ ρ δ
    Ci Cg Cp Cn Gn Cp' hκ.le hCp.le hCp'.le (hCaps s.val b s.property hs₀ hb) hShellAt
  let H := max 1 (rgTorusShapeNorm torus)
  have hH : 0 < H := one_pos.trans_le (le_max_left _ _)
  have hShape : rgTorusShapeNorm torus ≤ H := le_max_right _ _
  have hξ := coefficientRgSlopeMemSlice F.range hx β
  obtain ⟨hOrd,hAbs,hSum⟩ := hOuter hβ (x,y) hξ Q i z P.packingSize (P.packing i) sites a ha
  have hAct := vacuumPlanar_memberActivitiesAt_of_caps Q (P.fast i) z O hO K
    P.packingSize (P.packing i) sites ε a hκ hρ hBudget hCp'.le hScaleCaps hShellAt σ B Rsrc
    hσ hB hOrd hAbs hSum torus H lo hH hlo hShape (hsO.symm ▸ hSize) (e 0).val
  obtain ⟨hsep,hSigned,hE,hData⟩ := vacuumPlanar_rawWindowInputs_of_selectedActivities Q K
    P.packingSize (P.packing i) sites z O a field k ρ σ B Rsrc dOrd budget torus (e 0).val
    hσ hB hRsrc hAct
  let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet z.val)
  let absInput := vacuumPlanarCompensatedEnvelope
    (vacuumPlanarOuterOrdinaryInteraction Q K P.packingSize (P.packing i) sites z a field
      (movingNativeScale O.shell.dStar) O.shell.p hsep hE).toJetKernel J
  let marked := vacuumPlanarOuterMarkedEnvelope Q K P.packingSize (P.packing i) sites z
  let Bword : SourceWord → Raw := fun w => match w with
    | [] => absInput.value
    | f :: fs => firstStepOrderedSourceEndpoint marked O.shell.p (f,fs)
  let setup := sourceFastSetup (P.fast i) z
  let Jp := JetKernel.localize O.shell.p setup.s0.val (coefficientRgCompensatingJet setup.y)
  have hJ : Jp = J :=
    congrArg (fun scale => JetKernel.localize O.shell.p scale (coefficientRgCompensatingJet z.val))
      (congrArg Subtype.val hO.1).symm
  let window (W : Finset HexVertex) := vacuumPlanarSpatial_outerWindowRaw
    (fun S => vacuumPlanarOuterOrdinaryWindow Q K P.packingSize (P.packing i) sites z S
      (W.image firstTreePatchVertexEquiv))
    (fun S m => movingFirstStepMarkedWindowCoefficient Q K P.packingSize (P.packing i)
      sites z S m (W.image firstTreePatchVertexEquiv)) Jp
  obtain ⟨hLim,hDom,hU,_⟩ := hData
  have hDom' (V : Finset HexVertex) : ∀ w n a x, ‖window V w n a x‖ ≤ ‖Bword w n a x‖ := by
    simp only [window, hJ]
    exact hDom (V.image firstTreePatchVertexEquiv)
  let U : SourceWord → Raw := fun w => match w with
    | [] => T.outerInput.value
    | f :: fs => firstStepOrderedSourceEndpoint T.bulk O.shell.p (f,fs)
  have hLim' (w : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun V => window V w n α x) atTop (𝓝 (U w n α x)) := by
    simp only [window, hJ]
    exact (hLim w n α x).comp
      (tendsto_finset_image_atTop_atTop firstTreePatchVertexEquiv.apply_symm_apply)
  obtain ⟨_,_,_,_,_,_,hNorm,_,_⟩ := hAct
  have hNorm' : absInput.normAt k ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal budget := by
    rw [show infraredScale O.shell 0 = O.shell.dStar.val by simp [infraredScale]]
    exact hNorm
  have hFin : absInput.FiniteAt k ρ (infraredScale O.shell 0) := hNorm'.trans_lt ENNReal.ofReal_lt_top
  have hGap : (absInput.normAt k ρ (infraredScale O.shell 0)).toReal < 2*budget := by
    refine ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm').trans_eq
      (ENNReal.toReal_ofReal hBudget.le)).trans_lt ?_
    linarith
  have hSpace : k * Real.sqrt (infraredScale O.shell 0) ≤ a.val := by
    rw [hsO]
    have hRoot : Real.sqrt s.val ≤ 1 := by simpa using Real.sqrt_le_sqrt hScaleCaps.scale
    exact ((mul_le_of_le_one_right hk.le hRoot).trans (min_le_right _ _)).trans (by linarith [a.property])
  have hAbsMarked := (vacuumPlanarOuterMarkedEnvelope_bounds_of_absoluteSeries Q K P.packingSize
    (P.packing i) sites z a field σ hσ hB.ne hAbs).1
  have hTrans := vacuumPlanarOuterMarkedEnvelope_translate Q K P.packingSize (P.packing i) sites z
  obtain ⟨⟨Gc⟩,_,hpc,_⟩ := hShellAt
  let Gc' := Gc.shrinkSpatialExponent hk.le hkle
  have hpc' (u v) := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkle (Real.sqrt_nonneg _)))
    (norm_nonneg (gc.value u v))).trans (hpc u v)
  have hHalf : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
    have hRoot : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (2 : ℝ)^2 by norm_num)).trans_eq
        (Real.sqrt_sq (by norm_num))
    linarith only [hRoot]
  have hτ : Real.sqrt Cg / ρ ≤ 1/8 := by
    linarith [hScaleCaps.activities.2.2.1]
  have hGram : 8 * Real.sqrt Cg ≤ ρ := by
    linarith [(div_le_iff₀ hρ).mp hτ]
  have hCiSmall : 2 * (Ci/Cg) * (2*budget) < 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (by positivity)).trans_lt hPointSmall
  have hSizeOuter : lo ≤ (torus.scale : ℝ) * infraredScale O.shell 0 := by
    rw [hsO]
    exact hSize.trans (mul_le_mul_of_nonneg_left (by linarith [s.property]) (by positivity))
  obtain ⟨A,L₁,hA,hL₁,hEnvelope⟩ := physicalT3_nativeUV_correctionEnvelope_of_outerCaps
    O absInput marked hTrans a field σ hσ B hB hAbsMarked hk.le hρ hCi.le hCg hτ hCiSmall
    (hsO.symm ▸ hScaleCaps.scale) hSpace hFin hGap (hsO.symm ▸ hDegree)
    (SourceMergerRowBounds.ofRescaled Gc' hpc')
  obtain ⟨_,_,hSections⟩ := physicalT3_nativeUV_correctionReserve_of_outerCaps
    O absInput marked hTrans a field σ hσ B hB hAbsMarked hk hρ hCi.le hCg hCp.le hGram hPointSmall
    (hsO.symm ▸ hScaleCaps.scale) hSpace hFin hGap (hsO.symm ▸ hDegree) hH hlo Gc' hpc'
  have hResult := hW hx i d sites a ε z hm coordinates torus hT hN hSize G hTw S hS hz r hr e
    n loc site hSite σ hσ B hB Bword (infraredScale O.shell 0) A L₁ hA hL₁
    (Cp+Cp'+p/320) (by positivity) hInverse (ENNReal.ofReal dOrd) ENNReal.ofReal_ne_top
    hOrd hRsrc hSum hAbs hEnvelope
  exact hResult hDom' hU hLim'
    (fun W V u => (hSections torus (window W) (hDom' W)).2 hShape hSizeOuter V u)

end TiltedIsing.Impl.RG.Weak51
