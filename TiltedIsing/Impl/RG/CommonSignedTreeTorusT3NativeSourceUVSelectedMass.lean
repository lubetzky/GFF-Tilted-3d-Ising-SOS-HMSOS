-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSelectedScalar
import Mathlib.Tactic

/-! # Cutoff-zero scalar disc mass on a supplied native member -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Transfer Packet3
open scoped Classical Topology NNReal

/-- The supplied native member satisfies the absolute scalar site-order
bound at cutoff zero on a source ball chosen before temperature. The
finite-grid mass supplies convergence of the original connected orders. -/
theorem physicalT3_nativeUV_cutoffZeroDiscMass_of_memberCaps
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (E : Finset CoefficientRgEdge) {support : ℝ} (hSupport : 0 < support) :
    ∃ cap > (0 : ℝ), ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ R : ℝ≥0, 0 < R ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ (hβ : β ∈ D.betaRange), ∃ N : ℕ,
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (i : W.weights) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (G : CoefficientRgSampledPhysicalGrid T), G.twist 0 = 1 →
          ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i)
          (r : ℝ), r ≠ 0 →
        ∀ (e : E),
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let O := P.O i z
          let cut := P.cut i
          ∃ B : ℝ, 0 ≤ B ∧ ∀ (X : CoefficientRgFiniteSource E), ‖X‖ ≤ (R : ℝ) →
            Summable (fun k => ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 k‖) ∧
            (∑' k, ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X 0 k‖) ≤ B := by
  obtain ⟨p,hp,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨cap,hCap,hOrders⟩ := physicalTorusNativeRepeatedVacuum_of_commonChart
    F.D hexistence hparity W support p hSupport hp hpressure
  refine ⟨cap,hCap,?_⟩
  intro s b P hs
  obtain ⟨R,q,B,Ksrc,hR,hq,hB,hKsrc,hOrders⟩ := hOrders P.C s hs
  let ρ : ℝ≥0 := ⟨R / (E.card+1), by positivity⟩
  have hρ : 0 < ρ := by
    change 0 < R / (E.card+1)
    exact div_pos hR (by positivity)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hOrders] with β hOrders
  intro D hβ
  obtain ⟨N,hOrders⟩ := hOrders hβ
  refine ⟨N,?_⟩
  intro ξ hξ Q i T hT hN G hy₀ hy₁ hy₂ S hS r hr e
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

end TiltedIsing.Impl.RG.Weak51

