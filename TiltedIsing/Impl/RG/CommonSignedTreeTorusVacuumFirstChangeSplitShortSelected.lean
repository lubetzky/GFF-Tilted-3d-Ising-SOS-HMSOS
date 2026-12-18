-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortChartCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLocalCorrection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeInputCaps
import Mathlib.Tactic

/-! # Rooted short vacuum sums on the common moving chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- The absolute mass of the named short slice on the 
small chart follows from both covariance stencils and the regular
projected fat-patch pressure. All cutoffs and twists use one bound. -/
theorem physicalVacuumTreeSplit_short_jointMass_of_supportBound_and_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    {B p lo : ℝ} (hB : 0 < B) (hp : 0 < p) (hlo : 0 < lo)
    (hpressure : ∀ i : W.weights, p ≤ freeDimerPressure i.val) :
    ∃ cap > 0, ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
      ∃ A L c : ℝ, 0 < A ∧ 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T),
            N ≤ T.scale → lo ≤ (T.scale : ℝ)*(s.val/2) →
            ∀ (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
              (O : AdaptedInfraredCutoffData) (i : W.weights)
              (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
              (d : ℝ) (hd : 0 < d) (hangle : d ≤ liquidRootAngle₁ i.val / 4),
              cut.cutoff = firstParametersCutoff i.val d hd hangle →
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
              ∀ {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) (j : Fin 2),
                let I (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) :=
                  PhysicalVacuumRegularShortIndex D hT word owner
                let row (z : Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)), I k owner) :=
                  let u := z.2.2
                  physicalVacuumTreeSplitRow D β ξ hT G cut S O r word
                    (.short j ⟨z.2.1,u.1,u.2.1.val⟩ u.2.1.property u.2.2)
                Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤
                  A * L^(m+1) * Real.exp (-c * Real.sqrt ((T.scale : ℝ)*(s.val/2))) := by
  let η := p/32
  have hη : 0 < η := by dsimp only [η]; positivity
  let H := max 1 F.shapeConstant
  have hH := zero_lt_one.trans_le (le_max_left 1 F.shapeConstant)
  obtain ⟨seam,hseam,hseam'⟩ := firstIntegrationBoundaryScale_uniform_lowerBound W
  obtain ⟨capP,hcapP,hplane⟩ := physicalVacuumPlanarStencil_selectCap_of_supportBound hB hη hseam
  obtain ⟨capT,hcapT,htorus⟩ := physicalVacuumNativeTorus_inputs_of_supportBound hB hH hlo hη
  refine ⟨min 1 (min capP capT),lt_min one_pos (lt_min hcapP hcapT),?_⟩
  intro C s hs
  obtain ⟨M₀,L₀,μ,hM₀,hL₀,hμ,htorus⟩ :=
    htorus C s (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let M := max M₀ L₀
  let G₀ := 32*Real.exp 4*L₀
  have hM : 0 < M := hM₀.trans_le (le_max_left _ _)
  have hG₀ : 0 < G₀ := by dsimp only [G₀]; positivity
  obtain ⟨η',v,b,a,hη',hv,hb,ha,ha₁,hηeq,hbranch,L,Pmatch,hchartCaps⟩ :=
    vacuumRegularShortChartCaps_of_externalInputs F hexistence hparity (fun i : W.weights => i.val)
      hp hM.le hG₀.le hpressure
  change η' = η at hηeq
  subst η'
  let price := 4*Real.exp 4
  let A := 2*(b*(η⁻¹+2*(M*price)/η^2))
  let Λ := 2/a
  let c := μ * Real.sqrt (1/(8*H))
  have hc : 0 < c := by dsimp only [c]; positivity
  refine ⟨A,Λ,c,by dsimp only [A,price]; positivity,by dsimp only [Λ]; positivity,hc,?_⟩
  filter_upwards [hchartCaps] with β hchart
  intro D hβ
  obtain ⟨N,hchart⟩ := hchart hβ
  refine ⟨N,?_⟩
  intro ξ hξ Q T hT G hN hLo cut S O i K d hd hangle hcut hsource hmu hSupport hFs hO hK hscale
    hinside hsep hy₀ hy₁ hy₂ r hr E m word j I row
  have hShape : D.shapeConstant ≤ H :=
    (F.shapeConstant_bound β hβ).trans (le_max_right 1 F.shapeConstant)
  have hshape : rgTorusShapeNorm T ≤ H := (D.bounded_shape T hT).trans hShape
  obtain ⟨hSpec,hImg,hWeighted,_,hline⟩ :=
    htorus G S O i.val d hd hangle K hsource hmu hSupport hFs hO hK hscale hinside cut hcut
      hsep hshape hLo r hr j
  have hseam₀ : max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ + seam ≤ Real.pi := by
    have hv := hseam' i.val i.property
    unfold firstIntegrationBoundaryScale at hv
    rw [(firstIntegration_liquidRoot_norm i.val).1, (firstIntegration_liquidRoot_norm i.val).2,
      max_self]
    linarith only [hv,hseam]
  obtain ⟨U,W₀,hU,hW,hplaneEq⟩ := hplane s
    (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) G.twist S O i.val hsource hmu hSupport
    hFs hO hseam₀ hy₀ hy₁ hy₂ j
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  obtain ⟨activity,hroot,hpact⟩ := hchart ξ hξ Q hT hN i J G.twist hy₀ hy₁ hy₂
  have hact (k : ℕ) (o : Fin (m+1) → Fin (k+1))
      (p : VacuumRegularTorusAllocatedTuple D T word o) (u : Fin (k+1)) :=
    let P := vacuumRegularLiftReference D T hT word o p
    hpact (p.val u) (P.endpoint u) (P.embedded u) (P.projects u)
      (vacuumPlanarEndpoint_small_of_projection D p.val P.endpoint p.property.1
        (fun v => ⟨P.embedded v,P.projects v⟩) u)
  have hwcut : cut.cutoff.weights = i.val := by rw [hcut]; rfl
  let mass (x : HexCoord) := firstIntegrationSpatialWeight μ x *
    ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
  have hrLine x : (∑' y, ENNReal.ofReal price * (2 * vacuumShortSupportLine T mass x y)) ≤
      ENNReal.ofReal G₀ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hline x) bot_le) bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by dsimp only [price]; positivity)]
    congr 1
    dsimp only [price,G₀]
    ring
  have h := physicalVacuumTreeSplit_short_jointMass_of_stencil_and_rootCaps
    (D := D) β ξ Q hT G cut S O i.val d hd hangle hsource hscale hO hinside hcut hsep
    r hr word j L (Pmatch i) hy₀ hy₁ hy₂ hη (sq_nonneg (η/4))
    (by rw [Real.sqrt_sq (div_nonneg hη.le (by norm_num))]) U W₀ hU hW hplaneEq hM.le hμ ha ha₁ (s := s.val/2) (H := H) hv
    (ENNReal.ofReal G₀) hb.le (div_nonneg s.property.le (by norm_num : (0 : ℝ) ≤ 2))
    (by linarith [hs.trans (min_le_left _ _)]) hShape
    (hSpec.1.trans (le_max_left _ _)) hSpec.2 hWeighted.1
    (hWeighted.2.trans (le_max_right _ _)) (fun a b x y hx hy => (hImg a b x y hx hy).2)
    (fun k o p u => by rw [hwcut]; exact (hact k o p u).1)
    activity (fun k o p u => by rw [hwcut]; exact (hact k o p u).2)
    hrLine hroot hbranch
  refine ⟨h.1,h.2.trans_eq ?_⟩
  simp only [A,Λ,price,c,neg_mul]

end TiltedIsing.Impl.RG.Packet3

