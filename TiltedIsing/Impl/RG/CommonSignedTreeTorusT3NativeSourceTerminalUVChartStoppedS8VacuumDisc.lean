-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSelectedScalar
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal

/-- The retained UV vacuum cap supplies absolute cutoff-zero log orders
at the actual selected frame and any nonzero receiving radius. -/
theorem s8Stopped_uvVacuumDisc_of_preflight
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {S : S8Selection F W} {lo : ℝ} {hlo : 0 < lo}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (hCap : S8SelectedStoppedPreflightLegacy S hL hP lo hlo) :
    ∃ R > 0, ∀ᶠ β : ℝ in atTop,
    ∀ _ : β ∈ (F.D.slice β).betaRange, ∃ N : ℕ,
    ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β), N ≤ p.T.scale →
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty → ∀ (r : ℝ), r ≠ 0 →
      let vac (X : CoefficientRgFiniteSource E) := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val
        p.hT p.G p.frame (S.P.O p.i p.y) (S.P.cut p.i) r p.G.sites X 0
      ∃ Bvac ≥ 0, ∀ X, ‖X‖ ≤ R / ((E.card : ℝ) + 1) →
        Summable (fun k => ‖vac X k‖) ∧ (∑' k, ‖vac X k‖) ≤ Bvac := by
  classical
  let pressure := freeDimerPressure_uniform_lowerBound W
  let producer := physicalTorusNativeRepeatedVacuum_of_commonChart F.D hL hP W S.support.val
    pressure.choose S.support.property pressure.choose_spec.1 pressure.choose_spec.2
  obtain ⟨R, q, B, Ksrc, hR, _, hB, hKsrc, hOrders⟩ :=
    producer.choose_spec.2 S.P.C S.s hCap.uvVacuum
  refine ⟨R, hR, hOrders.mono ?_⟩
  intro β hβ hb
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, ?_⟩
  intro Nseed p hN₀ E hE r hr vac
  obtain ⟨e, he⟩ := hE
  let O := S.P.O p.i p.y
  have hScale : firstStepFamilyMovingSupportConstant (S.P.fast p.i).source * S.s.val ≤ S.P.d :=
    ((congrArg (· * S.s.val) (S.P.support_eq p.i)).trans S.P.d_eq.symm).le
  have hSmall : 2 * S.P.C.scale < firstIntegrationBoundaryScale p.i.val :=
    S.P.scale_eq.symm ▸ S.P.small p.i
  have hOrdersAt := hN p.i.val p.i.property p.ξ.val (coefficientRgSlopeMemSlice F.range p.ξ.property β)
    p.cert p.T p.hT hN₀ p.G p.unit.1 p.unit.2.1 p.unit.2.2
  have hRead (frame : LastModeMovingCoordinates p.T p.G.twist) (hf : frame.family = S.P.fast p.i)
      (hm : (hf ▸ frame.member : DressedSourceParameter (S.P.fast p.i).s₀.val (S.P.fast p.i).bStar) = p.y) :
      ∃ bound ≥ 0, ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R / ((E.card : ℝ) + 1) →
        let row := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G frame O
          (S.P.cut p.i) r p.G.sites X 0
        Summable (fun k => ‖row k‖) ∧ (∑' k, ‖row k‖) ≤ bound := by
    cases frame with
    | mk family member discarded order J t scale hscale =>
      change family = S.P.fast p.i at hf
      subst family
      change member = p.y at hm
      subst member
      let frame : LastModeMovingCoordinates p.T p.G.twist :=
        ⟨S.P.fast p.i, p.y, discarded, order, J, t, scale, hscale⟩
      have h := hOrdersAt frame O (S.P.K p.i) (S.P.weight_eq p.i) rfl
        (S.P.support_eq p.i).le rfl (S.P.chart p.i p.y) (S.P.covariance_eq p.i p.y)
        (kasteleynMovingFastFamilyOf_mu p.i.val (S.P.Wt p.i) S.s S.b S.P.hb
          (S.P.hs p.i) (S.P.hbScale p.i) p.y)
        hSmall (S.P.external_eq p.i p.y) (S.P.cut p.i) S.P.d S.P.d_pos (S.P.angle p.i)
        (S.P.cut_eq p.i) hScale (S.P.inside p.i) (S.P.sep p.i) r hr (0 : JetFlowLocalVector) E ⟨e, he⟩
      refine ⟨_, ?_, fun X hX => h.1 X hX 0⟩
      positivity
  exact hRead p.frame p.hf p.member_eq

end TiltedIsing.Impl.RG.Packet3

end
