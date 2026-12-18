-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVTaylorRowsAllSupports
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVPrincipalBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSelectedBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSelectedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVImageLength
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitJointEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPeriodization
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBareVacuumMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVFastRooted
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSupportReadout
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionScaleCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCorrectionReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberInverses
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberActivities
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedWindowInputs
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeMultiplier
import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import Mathlib.Tactic

/-! # UV scalar Taylor rows with the temperature threshold uniform in the source set

`physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_allSupports` fixes the source set
`E` before the scale cap, the spatial cap, the constants `K, c` and the `∀ᶠ β`. The statement fixes `β₀`
before `E`. The proofs of that theorem and of its inputs use `E` only in the torus threshold `N`
(`physicalT3_nativeUV_nonzeroImage_long_of_largeScale`) and in the source radius
(`R / (|E| + 1)` of the disc mass, `1 / (2(|E| K + 1))`). Here each of the six inputs is restated
with `E` quantified after the temperature filter (suffix `_uniformE`), with the same proofs; the
end result `…_allSupports_uniformE` reads `∃ cap … ∃ aCap, ∀ a ≤ aCap, ∃ K c β₀, ∀ E ρ, ∃ r,
∀ β ≥ β₀, ∃ N, …`.
-/

public section

namespace TiltedIsing.Impl.RG

namespace Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical NNReal

/-- `physicalT3_nativeUV_principalTaylor_le_of_supportBound_and_discMass` with the source set
quantified after the temperature filter (only the torus threshold `N` depends on it). -/
theorem physicalT3_nativeUV_principalTaylor_le_of_supportBound_and_discMass_uniformE
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) {B p lo : ℝ}
    (hB : 0 < B) (hp : 0 < p) (hlo : 0 < lo)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) :
    ∃ cap > 0, ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∀ E : Finset CoefficientRgEdge, ∃ N : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T),
            N ≤ T.scale → lo ≤ (T.scale : ℝ)*(s.val/2) →
            ∀ (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
              (O : AdaptedInfraredCutoffData) (i : W.weights)
              (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
              (d : ℝ) (hd : 0 < d) (hangle : d ≤ liquidRootAngle₁ i.val / 4),
              K.weights = i.val → cut.cutoff = firstParametersCutoff i.val d hd hangle →
              S.family.source.chart = kasteleynFamilyChart i.val →
              (sourceFastSetup S.family S.member).mu = kasteleynSymbol i.val →
              firstStepFamilyMovingSupportConstant S.family.source ≤ B →
              S.family.s₀ = s → S2PhysicalChart S.family S.member O →
              (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
              firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d →
              d + max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ < Real.pi →
              6*d < ‖liquidRootPlus i.val - liquidRootMinus i.val‖ →
              G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
              ∀ (r : ℝ), r ≠ 0 →
              (∀ k, physicalTorusUVJetFactor G S O 0 k ≠ 0) →
              ∀ {R : ℝ≥0}, 0 < R → ∀ M : ℝ,
                let ord (X : CoefficientRgFiniteSource E) :=
                  physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0
                (∀ X, ‖X‖ ≤ (R : ℝ) →
                  Summable (fun k => ‖ord X k‖) ∧ (∑' k, ‖ord X k‖) ≤ M) →
                ∀ {m : ℕ} (e : Fin (m+1) → E),
                  let aug X := grassmannScalarPart G.modes
                    (physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r G.sites E X)
                  let I := Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k
                  let original : Set I := {z | z.2.2.1.val.2 = 0}
                  let row (z : I) := physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
                    (Subtype.val ∘ e) z.2.1 z.2.2.1 z.2.2.2 0
                  ‖coefficientRgSourceTaylorReadout (fun X => Complex.log (aug X / aug 0)) e -
                    ∑' z : original, row z.val‖ ≤
                    L^(m+1) * Real.exp (-c * Real.sqrt ((T.scale : ℝ)*(s.val/2))) := by
  obtain ⟨capV,hcapV,hV⟩ := physicalVacuumTreeSplitCutoff_jointMass_of_supportBound_and_externalInputs
    F hexistence hparity W hB hp hlo hpressure
  obtain ⟨capO,hcapO,hOmit⟩ := physicalT3_nativeUV_omittedCutoff_jointMass_of_supportBound_and_externalInputs
    F hexistence hparity (fun i : W.weights => i.val) B p hB hp hpressure
  obtain ⟨capP,hcapP,hBare⟩ := physicalVacuumBarePlanarCutoff_allWordMass_of_supportBound_and_externalInputs
    F hexistence hparity (fun i : W.weights => i.val) B p hB hp hpressure
  obtain ⟨capI,hcapI,hImages⟩ := physicalVacuumNativeSiteImage_hasSum_of_supportBound B hB
  let H := max 1 F.shapeConstant
  refine ⟨min (min capV capO) (min capP capI), lt_min (lt_min hcapV hcapO) (lt_min hcapP hcapI), ?_⟩
  intro C s hs
  obtain ⟨A,Lv,cv,hA,hLv,hcv,hV⟩ := hV C s (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨Lo,dO,co,hLo,hdO,hco,hOmit⟩ := hOmit C s (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨_,_,_,_,hBare⟩ := hBare C s (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsI := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  let L₀ := max Lv Lo
  let a := 4*A + 2*dO
  let c := min cv co
  let L := max 1 a * L₀
  have hL₀ : 0 < L₀ := hLv.trans_le (le_max_left _ _)
  have hL : 0 < L := mul_pos (one_pos.trans_le (le_max_left _ _)) hL₀
  refine ⟨L,c,hL,lt_min hcv hco,?_⟩
  filter_upwards [hV, hOmit, hBare] with β hV hOmit hBare
  intro D hβ E
  obtain ⟨NE,hNE⟩ := physicalT3_nativeUV_nonzeroImage_long_of_largeScale H
    (one_pos.trans_le (le_max_left _ _)) E
  obtain ⟨NV,hV⟩ := hV hβ
  refine ⟨max NE NV,?_⟩
  intro ξ hξ Q T hT G hN hSize cut S O i K d hd hangle hKW hcut hchart hμ hB' hFs hO hK hscale
    hinside hsep hy₀ hy₁ hy₂ r hr hj R hR M ord hMass m e aug I original row
  have hWcut : cut.cutoff.weights = K.weights := by rw [hcut, hKW]; rfl
  have hImage k x y i₁ i₂ hx hy :=
    hImages s hsI G S O i.val d hd hangle hchart hB' hFs hO hscale hinside cut hcut hsep
      r hr k i₁ i₂ x y hx hy
  let fast := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
  have hFourier : physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0 =
      torusFirstTreesMovingSiteCovariance T G.twist fast := by
    ext k l
    rw [physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S O i.val d hd hangle
      hchart hscale hO hinside cut hcut hsep r hr 0 k l]
    simp only [fast, torusFirstTreesMovingSiteCovariance, torusFirstStepMovingPeriodicRow,
      Matrix.of_apply, Function.comp_apply, map_sub, mul_assoc]
  have hShape : D.shapeConstant ≤ H :=
    (F.shapeConstant_bound β hβ).trans (le_max_right _ _)
  have hShort (k : ℕ) (v : VacuumRegularAllocatedHistory D T (k := k+1) e) (u : v.Lifts hT)
      (h : v.treeLength hT u < vacuumTreeSystole T / 4) : u.val.2 = 0 := by
    by_contra hu
    exact (not_lt_of_ge (hNE hT hShape ((le_max_left _ _).trans hN) v u hu)) h
  have hBare' j := (hBare hβ ξ hξ Q S O i K hKW hchart hB' hFs hO hK (Subtype.val ∘ e) j).1
  have hV := hV ξ hξ Q hT G ((le_max_right _ _).trans hN) hSize cut S O i K d hd hangle
    hKW hcut hchart hμ hB' hFs hO hK hscale hinside hsep hy₀ hy₁ hy₂ r hr e
  have hOmit := hOmit hβ ξ hξ Q hT G cut S O r i K hKW hWcut hchart hB' hFs hO hK e 0
  let x := Real.sqrt ((T.scale : ℝ)*(s.val/2))
  have h := physicalT3_nativeUV_cutoffDefect_le_of_cutoffMass D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂
    S O r hImage e hj fast hFourier hR M hShort (fun j => hWcut.symm ▸ hBare' j) hMass
    ((A*Real.exp (-cv*x))*Lv^(m+1)) ((2*dO)*Lo^(m+1)*Real.exp (-co*x)) hV
    (by simpa only [norm_neg] using hOmit)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hdecV : Real.exp (-cv*x) ≤ Real.exp (-c*x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hx)
  have hdecO : Real.exp (-co*x) ≤ Real.exp (-c*x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hx)
  have hv : A*Real.exp (-cv*x)*Lv^(m+1) ≤ A*Real.exp (-c*x)*L₀^(m+1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hdecV hA.le)
      (pow_le_pow_left₀ hLv.le (le_max_left _ _) _) (by positivity) (by positivity)
  have ho : (2*dO)*Lo^(m+1)*Real.exp (-co*x) ≤ (2*dO)*L₀^(m+1)*Real.exp (-c*x) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLo.le (le_max_right _ _) _) (by positivity))
      hdecO (Real.exp_nonneg _) (by positivity)
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) ho).trans ?_)
  calc
    _ = a * L₀^(m+1) * Real.exp (-c*x) := by dsimp only [a]; ring
    _ ≤ L^(m+1) * Real.exp (-c*x) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [show L = max 1 a * L₀ from rfl, mul_pow]
      have ha : a ≤ (max 1 a)^(m+1) := by
        rw [pow_succ]
        exact (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_max_left _ _)))
      exact mul_le_mul_of_nonneg_right ha (pow_nonneg hL₀.le _)

end Packet3

namespace Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped ENNReal FirstSourceGaussianBanach Topology NNReal

local instance uvTaylorRowsUniformEFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

section
open scoped Classical

/-- `physicalT3_nativeUV_cutoffZeroDiscMass_of_memberCaps` with the source set quantified after
the temperature filter; the disc radius is `R₀ / (|E| + 1)` with `R₀` before temperature. -/
theorem physicalT3_nativeUV_cutoffZeroDiscMass_of_memberCaps_uniformE
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support : ℝ} (hSupport : 0 < support) :
    ∃ cap > (0 : ℝ), ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ (hβ : β ∈ D.betaRange), ∃ N : ℕ,
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (i : W.weights) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (G : CoefficientRgSampledPhysicalGrid T), G.twist 0 = 1 →
          ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 →
        ∀ (E : Finset CoefficientRgEdge) (e : E),
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let O := P.O i z
          let cut := P.cut i
          ∃ B : ℝ, 0 ≤ B ∧ ∀ (X : CoefficientRgFiniteSource E), ‖X‖ ≤ R₀ / ((E.card : ℝ) + 1) →
            Summable (fun k => ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 k‖) ∧
            (∑' k, ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 k‖) ≤ B := by
  obtain ⟨p,hp,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨cap,hCap,hOrders⟩ := physicalTorusNativeRepeatedVacuum_of_commonChart
    F.D hexistence hparity W support p hSupport hp hpressure
  refine ⟨cap,hCap,?_⟩
  intro s b P hs
  obtain ⟨R,q,B,Ksrc,hR,hq,hB,hKsrc,hOrders⟩ := hOrders P.C s hs
  refine ⟨R,hR,?_⟩
  filter_upwards [hOrders] with β hOrders
  intro D hβ
  obtain ⟨N,hOrders⟩ := hOrders hβ
  refine ⟨N,?_⟩
  intro ξ hξ Q i T hT hN G hy₀ hy₁ hy₂ S hS r hr E e
  cases S with
  | mk V z discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    let O := P.O i z
    let cut := P.cut i
    have hSource : S.family.source.chart = kasteleynFamilyChart i.val := rfl
    have hSupp : firstStepFamilyMovingSupportConstant S.family.source = support := P.support_eq i
    have hScale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ P.d :=
      ((congrArg (· * s.val) hSupp).trans P.d_eq.symm).le
    have hμ := kasteleynMovingFastFamilyOf_mu i.val (P.Wt i) s b P.hb (P.hs i) (P.hbScale i) z
    have hO : S2PhysicalChart S.family S.member O := P.chart i z
    have hsmall : 2*P.C.scale < firstIntegrationBoundaryScale i.val := P.scale_eq.symm ▸ P.small i
    have h := hOrders i.val i.property ξ hξ Q T hT hN G hy₀ hy₁ hy₂ S O
      (P.K i) (P.weight_eq i) hSource hSupp.le rfl hO (P.covariance_eq i z) hμ hsmall (P.external_eq i z)
      cut P.d P.d_pos (P.angle i) (P.cut_eq i) hScale (P.inside i) (P.sep i) r hr (0 : JetFlowLocalVector) E e
    refine ⟨B * Real.exp (-q * Real.rpow β (2/5)) *
      Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) + Ksrc * R * E.card, by positivity,?_⟩
    exact fun X hX => h.1 X hX 0

end

/-- `physicalT3_nativeUV_principalTaylor_le_of_memberCaps`, source set after the filter. -/
theorem physicalT3_nativeUV_principalTaylor_le_of_memberCaps_uniformE
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support lo : ℝ} (hSupport : 0 < support) (hlo : 0 < lo) :
    ∃ cap > (0 : ℝ), ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ (hβ : β ∈ D.betaRange), ∀ E : Finset CoefficientRgEdge, ∃ N : ℕ,
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (i : W.weights) (T : RGTorusShape) (hT : T ∈ D.tori),
          N ≤ T.scale → lo ≤ (T.scale : ℝ) * (s.val / 2) →
        ∀ (G : CoefficientRgSampledPhysicalGrid T),
          G.twist 0 = 1 → ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 →
        ∀ {m : ℕ} (e : Fin (m+1) → E),
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let O := P.O i z
          let cut := P.cut i
          let ord (X : CoefficientRgFiniteSource E) :=
            physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0
          let aug X := grassmannScalarPart G.modes
            (physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r G.sites E X)
          let I := Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k
          let original : Set I := {u | u.2.2.1.val.2 = 0}
          let row (u : I) := physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O
            (Subtype.val ∘ e) u.2.1 u.2.2.1 u.2.2.2 0
          (∃ M, ∀ X, ‖X‖ ≤ R₀ / ((E.card : ℝ) + 1) →
            Summable (fun k => ‖ord X k‖) ∧ (∑' k, ‖ord X k‖) ≤ M) ∧
          ‖coefficientRgSourceTaylorReadout (fun X => Complex.log (aug X / aug 0)) e -
            ∑' u : original, row u.val‖ ≤
            L^(m+1) * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * (s.val / 2))) := by
  obtain ⟨p,hp,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨capB, hcapB, hBound⟩ := physicalT3_nativeUV_principalTaylor_le_of_supportBound_and_discMass_uniformE
    F.D hexistence hparity W hSupport hp hlo (fun i => hpressure i.val i.property)
  obtain ⟨capM, hcapM, hMass⟩ := physicalT3_nativeUV_cutoffZeroDiscMass_of_memberCaps_uniformE
    F W hexistence hparity hSupport
  obtain ⟨capJ, hcapJ, hJet⟩ := physicalTorusUVJetFactors_of_supportBound support hSupport
  refine ⟨min capB (min capM capJ), lt_min hcapB (lt_min hcapM hcapJ), ?_⟩
  intro s b P hs
  obtain ⟨L,c,hL,hc,hBound⟩ := hBound P.C s (hs.trans (min_le_left _ _))
  obtain ⟨R,hR,hMass⟩ := hMass P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsJ := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R,hR,L,c,hL,hc,?_⟩
  filter_upwards [hBound,hMass] with β hBound hMass
  intro D hβ E
  obtain ⟨NB,hBound⟩ := hBound hβ E
  obtain ⟨NM,hMass⟩ := hMass hβ
  refine ⟨max NB NM,?_⟩
  intro ξ hξ Q i T hT hN hSize G hy₀ hy₁ hy₂ S hS r hr m e
  obtain ⟨M,_,hDisc⟩ :=
    hMass ξ hξ Q i T hT ((le_max_right _ _).trans hN) G hy₀ hy₁ hy₂ S hS r hr E (e 0)
  refine ⟨⟨M,hDisc⟩,?_⟩
  cases S with
  | mk V z discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    let O := P.O i z
    let cut := P.cut i
    have hChart : S.family.source.chart = kasteleynFamilyChart i.val := rfl
    have hSupp : firstStepFamilyMovingSupportConstant S.family.source = support := P.support_eq i
    have hScale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ P.d :=
      ((congrArg (· * s.val) hSupp).trans P.d_eq.symm).le
    have hμ := kasteleynMovingFastFamilyOf_mu i.val (P.Wt i) s b P.hb (P.hs i) (P.hbScale i) z
    have hO : S2PhysicalChart S.family S.member O := P.chart i z
    have hJ := hJet G S i.val O hChart hSupp.le hsJ hO 0
    let Rn : ℝ≥0 := ⟨R / ((E.card : ℝ) + 1), by positivity⟩
    have hRn : 0 < Rn := NNReal.coe_pos.mp (div_pos hR (by positivity))
    exact hBound ξ hξ Q hT G ((le_max_left _ _).trans hN) hSize cut S O i (P.K i)
      P.d P.d_pos (P.angle i) (P.weight_eq i) (P.cut_eq i) hChart hμ hSupp.le rfl hO
      (P.covariance_eq i z) hScale (P.inside i) (P.sep i) hy₀ hy₁ hy₂ r hr hJ hRn M hDisc e

/-- `physicalT3_nativeUV_selectedTaylor_le_of_correctionSections`, source set after the filter. -/
theorem physicalT3_nativeUV_selectedTaylor_le_of_correctionSections_uniformE
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support lo : ℝ} (hSupport : 0 < support) (hlo : 0 < lo) :
    ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
      s.val ≤ cap →
      ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∀ (hb : β ∈ D.betaRange), ∀ E : Finset CoefficientRgEdge, ∃ N : ℕ,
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
    physicalT3_nativeUV_principalTaylor_le_of_memberCaps_uniformE F W hexistence hparity hSupport hlo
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
  intro D hb E
  obtain ⟨N,hFinite⟩ := hFinite hb E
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

/-- `physicalT3_nativeUV_selectedTaylor_le_of_memberCaps`, source set after the filter. -/
theorem physicalT3_nativeUV_selectedTaylor_le_of_memberCaps_uniformE
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support lo p : ℝ} (hSupport : 0 < support) (hlo : 0 < lo)
    (hp : 0 < p) (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) :
    ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
      s.val ≤ cap → b ≤ 1 →
      let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
      VacuumPlanarMemberOuterCap P.C field.val p →
      ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
      ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
      ∀ (hb : β ∈ D.betaRange), ∀ E : Finset CoefficientRgEdge, ∃ N : ℕ,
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
    physicalT3_nativeUV_selectedTaylor_le_of_correctionSections_uniformE F W hexistence hparity hSupport hlo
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
  intro D hβ E
  obtain ⟨N,hW⟩ := hW hβ E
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

/-- `physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps`, with the temperature threshold
`β₀` chosen before the (nonempty) source set and the analyticity radius `ρ`; the row radius `r`
depends on them, `K` and `c` do not. -/
theorem physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_uniformE
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support lo p : ℝ}
    (hSupport : 0 < support) (hlo : 0 < lo) (hp : 0 < p)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) :
    ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
      s.val ≤ cap → b ≤ 1 →
      let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
      VacuumPlanarMemberOuterCap P.C field.val p →
      ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ β₀ : ℝ,
      ∀ (E : Finset CoefficientRgEdge), E.Nonempty → ∀ {ρ : ℝ}, 0 < ρ →
      ∃ r : ℝ, 0 < r ∧ (E.card : ℝ) * K * r ≤ 1 / 2 ∧
      ∀ β : ℝ, β₀ ≤ β → let D := F.D.slice β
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
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < ρ →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2) →
      ∀ (torus : RGTorusShape) (hT : torus ∈ D.tori),
        N ≤ torus.scale → lo ≤ (torus.scale : ℝ) * (s.val / 2) →
      ∀ (G : CoefficientRgSampledPhysicalGrid torus), IsUnitTwist G.twist →
      ∀ (S : LastModeMovingCoordinates torus G.twist) (hS : S.family = P.fast i),
        (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
      ∀ (r' : ℝ), r' ≠ 0 →
      let aug X := grassmannScalarPart G.modes
        (physicalTorusCompensatedUVPolynomial D β (x,y) hT G S T.outer (P.cut i) r' G.sites E X)
      Nonempty (HmsosSampledScalarTaylorRows E r K
        (Real.exp (-c * Real.sqrt ((torus.scale : ℝ) * (s.val / 2))))
        (fun X => Complex.log (aug X / aug 0) - T.uvSource X)) := by
  classical
  obtain ⟨capW,hcapW,hWind⟩ := physicalT3_nativeUV_selectedTaylor_le_of_memberCaps_uniformE
    F W ε hexistence hparity hSupport hlo hp hpressure
  obtain ⟨capM,hcapM,hMass⟩ := physicalT3_nativeUV_cutoffZeroDiscMass_of_memberCaps_uniformE
    F W hexistence hparity hSupport
  obtain ⟨capJ,hcapJ,hJet⟩ := physicalTorusUVJetFactors_of_supportBound support hSupport
  refine ⟨min capW (min capM capJ), lt_min hcapW (lt_min hcapM hcapJ), ?_⟩
  intro s b P hs hb field hOuter
  obtain ⟨aCap,hAt⟩ := hWind (hs.trans (min_le_left _ _)) hb hOuter
  obtain ⟨R,hR,hMass⟩ := hMass P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsJ := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨aCap, fun a ha => ?_⟩
  obtain ⟨L,c,hL,hc,hWind⟩ := hAt a ha
  obtain ⟨β₀, hβ₀⟩ := Filter.eventually_atTop.mp (hWind.and hMass)
  refine ⟨L, c, hL, hc, β₀, fun E hE ρ hρ => ?_⟩
  have hR' : (0 : ℝ) < R / ((E.card : ℝ) + 1) := div_pos hR (by positivity)
  let r := min ((R / ((E.card : ℝ) + 1)) / 4) (min (ρ / 4) (1 / (2 * ((E.card : ℝ) * L + 1))))
  have hEL : 0 ≤ (E.card : ℝ) * L := by positivity
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hrR : r ≤ (R / ((E.card : ℝ) + 1)) / 4 := min_le_left _ _
  have hrρ : r ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hrE : r ≤ 1 / (2 * ((E.card : ℝ) * L + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hSmall : (E.card : ℝ) * L * r ≤ 1 / 2 := by
    have hpos : 0 < 2 * ((E.card : ℝ) * L + 1) := by positivity
    calc (E.card : ℝ) * L * r ≤ ((E.card : ℝ) * L + 1) * r :=
          mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ ≤ ((E.card : ℝ) * L + 1) * (1 / (2 * ((E.card : ℝ) * L + 1))) :=
          mul_le_mul_of_nonneg_left hrE (by positivity)
      _ = 1 / 2 := by field_simp
  refine ⟨r, hr, hSmall, fun β hβ => ?_⟩
  obtain ⟨hWind, hMass⟩ := hβ₀ β hβ
  intro D hb
  obtain ⟨N₁,hWind⟩ := hWind hb E
  obtain ⟨N₂,hMass⟩ := hMass hb
  refine ⟨max N₁ N₂, ?_⟩
  intro x y hx i d sites z hm coordinates T hUV torus hT hN hSize G hTw S hS hz r' hr'
  let n (V : Finset HexVertex) : ℕ := V.card + 1
  let enum (V : Finset HexVertex) (k : Fin (n V)) : HexVertex :=
    if h : k.val < V.card then (V.equivFin.symm ⟨k.val, h⟩).val else default
  let loc (V : Finset HexVertex) (v : HexVertex) : Fin (n V) :=
    if h : v ∈ V then (V.equivFin ⟨v, h⟩).castSucc else Fin.last _
  let site (V : Finset HexVertex) (k : Fin (n V)) : Pt := torusFirstStepModeCoordinates (enum V k).1
  have hSite : ∀ V v, v ∈ V → site V (loc V v) = torusFirstStepModeCoordinates v.1 := by
    intro V v hv
    have hlt : (V.equivFin ⟨v, hv⟩).val < V.card := (V.equivFin ⟨v, hv⟩).is_lt
    simp only [site, enum, loc, hv, ↓reduceDIte, Fin.val_castSucc, hlt, Fin.eta,
      Equiv.symm_apply_apply]
  have hξ := coefficientRgSlopeMemSlice F.range hx β
  let Q := Classical.choice (propFermionInputCoefficientSplitting D β hb (x,y) hξ)
  obtain ⟨e₀,he₀⟩ := hE
  cases S with
  | mk V z' discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    change z' = z at hz
    subst z'
    let S : LastModeMovingCoordinates torus G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    intro aug
    have hBound (q : ℕ) (e : Fin (q+1) → E) := hWind hx i d sites z hm coordinates torus hT
      ((le_max_left _ _).trans hN) hSize G hTw S rfl rfl r' hr' e n loc site hSite
    obtain ⟨M,_,hDisc⟩ := hMass (x,y) hξ Q i torus hT ((le_max_right _ _).trans hN) G
      hTw.1 hTw.2.1 hTw.2.2 S rfl r' hr' E ⟨e₀,he₀⟩
    have hChart : S.family.source.chart = kasteleynFamilyChart i.val := rfl
    have hScale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ P.d :=
      ((congrArg (· * s.val) (P.support_eq i)).trans P.d_eq.symm).le
    have hO : S2PhysicalChart S.family S.member (P.O i z) := P.chart i z
    let fast := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) (P.O i z) 0
    have hFourier : physicalTorusUVEffectiveSiteCovariance G S (P.O i z) (P.cut i) r' G.sites 0 =
        torusFirstTreesMovingSiteCovariance torus G.twist fast := by
      ext k l
      rw [physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S (P.O i z) i.val P.d P.d_pos
        (P.angle i) hChart hScale hO (P.inside i) (P.cut i) (P.cut_eq i) (P.sep i) r' hr' 0 k l]
      simp only [fast, torusFirstTreesMovingSiteCovariance, torusFirstStepMovingPeriodicRow,
        Matrix.of_apply, Function.comp_apply, map_sub, mul_assoc]
    have hJ := hJet G S i.val (P.O i z) hChart (P.support_eq i).le hsJ hO 0
    have hfactor₁ : Real.exp (-c * Real.sqrt ((torus.scale : ℝ) * (s.val / 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Real.sqrt_nonneg _))
    exact ⟨physicalT3_nativeUVScalarTaylorRows_of_discMass_and_differenceBounds D β (x,y) hT G S
      (P.O i z) (P.cut i) r' fast hFourier (T.uvSource (E := E)) hr.le hL.le
      (Real.exp_pos _).le hfactor₁ hSmall (by linarith) (T.uvSource_zero E)
      (fun X hX => (hUV X hX).1) (fun X hX => (hUV X hX).2) hJ
      (fun X hX => hDisc X (by linarith)) hBound⟩

/-- **E-uniform UV scalar Taylor rows**: as
`physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_allSupports`, with the scale cap, the
spatial cap, `K`, `c` and the temperature threshold `β₀` chosen before the source set `E` and the
radius `ρ`; only the row radius `r` and the torus threshold `N` depend on `E`. -/
theorem physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_allSupports_uniformE
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet) (ε : ConditionalRGDegreeParameter)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support lo p : ℝ}
    (hSupport : 0 < support) (hlo : 0 < lo) (hp : 0 < p)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) :
    ∃ cap > (0 : ℝ), ∀ {s : {v : ℝ // 0 < v}} {b : ℝ} {P : VacuumPacketOneMember W support s b},
      s.val ≤ cap → b ≤ 1 →
      let field : {v : ℝ // 0 < v} := ⟨16 / ε.val, div_pos (by norm_num) ε.property.1⟩
      VacuumPlanarMemberOuterCap P.C field.val p →
      ∃ aCap : {v : ℝ // 0 < v}, ∀ a : {v : ℝ // 0 < v}, a.val ≤ aCap.val →
      ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ β₀ : ℝ,
      ∀ (E : Finset CoefficientRgEdge) {ρ : ℝ}, 0 < ρ →
      ∃ r : ℝ, 0 < r ∧ (E.card : ℝ) * K * r ≤ 1 / 2 ∧
      ∀ β : ℝ, β₀ ≤ β → let D := F.D.slice β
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
      (∀ X : CoefficientRgFiniteSource E, ‖X‖ < ρ →
        AnalyticAt ℂ (T.uvSource (E := E)) X ∧ ‖T.uvSource X‖ ≤ 2) →
      ∀ (torus : RGTorusShape) (hT : torus ∈ D.tori),
        N ≤ torus.scale → lo ≤ (torus.scale : ℝ) * (s.val / 2) →
      ∀ (G : CoefficientRgSampledPhysicalGrid torus), IsUnitTwist G.twist →
      ∀ (S : LastModeMovingCoordinates torus G.twist) (hS : S.family = P.fast i),
        (show DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar from hS ▸ S.member) = z →
      ∀ (r' : ℝ), r' ≠ 0 →
      let aug X := grassmannScalarPart G.modes
        (physicalTorusCompensatedUVPolynomial D β (x,y) hT G S T.outer (P.cut i) r' G.sites E X)
      Nonempty (HmsosSampledScalarTaylorRows E r K
        (Real.exp (-c * Real.sqrt ((torus.scale : ℝ) *
          (movingNativeChart T.outer).shell.dStar.val)))
        (fun X => Complex.log (aug X / aug 0) - T.uvSource X)) := by
  classical
  obtain ⟨cap, hcap, h⟩ := physicalT3_nativeUV_selectedScalarTaylorRows_of_memberCaps_uniformE
    F W ε hexistence hparity hSupport hlo hp hpressure
  refine ⟨cap, hcap, ?_⟩
  intro s b P hs hb field hOuter
  obtain ⟨aCap, h⟩ := h hs hb hOuter
  refine ⟨aCap, fun a ha => ?_⟩
  obtain ⟨K, c, hK, hc, β₀, h⟩ := h a ha
  refine ⟨K, c, hK, hc, β₀, fun E ρ hρ => ?_⟩
  by_cases hE : E.Nonempty
  · obtain ⟨r, hr, hEKr, h⟩ := h E hE hρ
    refine ⟨r, hr, hEKr, fun β hβ => ?_⟩
    intro D hb
    obtain ⟨N, h⟩ := h β hβ hb
    refine ⟨N, ?_⟩
    intro x y hx i d sites z hm coordinates T hUV torus hT hN hSize G hTw S hS hz r' hr' aug
    have hd : (movingNativeChart T.outer).shell.dStar.val = s.val / 2 :=
      T.movingNativeChart_outer_shell_dStar
    rw [hd]
    exact h hx i d sites z hm coordinates hUV torus hT hN hSize G hTw S hS hz r' hr'
  · obtain rfl : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    refine ⟨1, one_pos, by simp, fun β _ => ?_⟩
    intro D hb
    refine ⟨0, ?_⟩
    intro x y hx i d sites z hm coordinates T _ torus hT _ _ G _ S _ _ r' _ aug
    refine ⟨hmsosSampledScalarTaylorRows_empty _ ?_⟩
    show Complex.log (aug 0 / aug 0) - T.uvSource (0 : CoefficientRgFiniteSource ∅) = 0
    rw [complex_log_div_self, T.uvSource_zero, sub_zero]

end Weak51

end TiltedIsing.Impl.RG

