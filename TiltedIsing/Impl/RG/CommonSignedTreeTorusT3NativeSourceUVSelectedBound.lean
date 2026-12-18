-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVPrincipalBound
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSelectedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import Mathlib.Tactic

/-! # The cutoff-zero source comparison on the supplied native member -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Transfer Packet3
open scoped NNReal

/-- The finite native scalar and the original-position bare planar
scalar have exponentially close positive source coefficients on the
same supplied packet member. The analytic disc and both coefficient
constants are selected before temperature. -/
theorem physicalT3_nativeUV_principalTaylor_le_of_memberCaps
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (E : Finset CoefficientRgEdge) {support lo : ℝ} (hSupport : 0 < support) (hlo : 0 < lo) :
    ∃ cap > (0 : ℝ), ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∃ R : ℝ≥0, 0 < R ∧ ∃ L c : ℝ, 0 < L ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ (hβ : β ∈ D.betaRange), ∃ N : ℕ,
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
          (∃ M, ∀ X, ‖X‖ ≤ (R : ℝ) →
            Summable (fun k => ‖ord X k‖) ∧ (∑' k, ‖ord X k‖) ≤ M) ∧
          ‖coefficientRgSourceTaylorReadout (fun X => Complex.log (aug X / aug 0)) e -
            ∑' u : original, row u.val‖ ≤
            L^(m+1) * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * (s.val / 2))) := by
  obtain ⟨p,hp,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨capB, hcapB, hBound⟩ := physicalT3_nativeUV_principalTaylor_le_of_supportBound_and_discMass
    F.D hexistence hparity W hSupport hp hlo (fun i => hpressure i.val i.property) E
  obtain ⟨capM, hcapM, hMass⟩ := physicalT3_nativeUV_cutoffZeroDiscMass_of_memberCaps
    F W hexistence hparity E hSupport
  obtain ⟨capJ, hcapJ, hJet⟩ := physicalTorusUVJetFactors_of_supportBound support hSupport
  refine ⟨min capB (min capM capJ), lt_min hcapB (lt_min hcapM hcapJ), ?_⟩
  intro s b P hs
  obtain ⟨L,c,hL,hc,hBound⟩ := hBound P.C s (hs.trans (min_le_left _ _))
  obtain ⟨R,hR,hMass⟩ := hMass P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsJ := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R,hR,L,c,hL,hc,?_⟩
  filter_upwards [hBound,hMass] with β hBound hMass
  intro D hβ
  obtain ⟨NB,hBound⟩ := hBound hβ
  obtain ⟨NM,hMass⟩ := hMass hβ
  refine ⟨max NB NM,?_⟩
  intro ξ hξ Q i T hT hN hSize G hy₀ hy₁ hy₂ S hS r hr m e
  obtain ⟨M,_,hDisc⟩ :=
    hMass ξ hξ Q i T hT ((le_max_right _ _).trans hN) G hy₀ hy₁ hy₂ S hS r hr (e 0)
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
    exact hBound ξ hξ Q hT G ((le_max_left _ _).trans hN) hSize cut S O i (P.K i)
      P.d P.d_pos (P.angle i) (P.weight_eq i) (P.cut_eq i) hChart hμ hSupp.le rfl hO
      (P.covariance_eq i z) hScale (P.inside i) (P.sep i) hy₀ hy₁ hy₂ r hr hJ hR M hDisc e

end TiltedIsing.Impl.RG.Weak51
