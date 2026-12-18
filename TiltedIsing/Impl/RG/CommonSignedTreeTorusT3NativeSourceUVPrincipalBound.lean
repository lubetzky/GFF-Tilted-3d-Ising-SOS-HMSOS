-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVCutoffMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVOmittedUniform
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVImageLength
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitJointEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPeriodization
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBareVacuumMember
import Mathlib.Tactic

/-! # Uniform cutoff-zero UV comparison against the principal planar rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped Classical NNReal

/-- The cutoff-zero source coefficient on the native grid differs from
the bare planar coefficient at the original labelled source positions
by the UV winding factor of eq. (5.40) [`eq:finite-source-shell-difference`]. The exponential rate and
the geometric source-order constant precede temperature and twist.
The local analytic hypotheses identify the torus vacuum readout. -/
theorem physicalT3_nativeUV_principalTaylor_le_of_supportBound_and_discMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet) {B p lo : ℝ}
    (hB : 0 < B) (hp : 0 < p) (hlo : 0 < lo)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val)
    (E : Finset CoefficientRgEdge) :
    ∃ cap > 0, ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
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
  obtain ⟨NE,hNE⟩ := physicalT3_nativeUV_nonzeroImage_long_of_largeScale H
    (one_pos.trans_le (le_max_left _ _)) E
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
  intro D hβ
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

end TiltedIsing.Impl.RG.Packet3
