-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVBareWindowLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVSelectedBound
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBareVacuumMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBareWindowControls
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageFibre

/-! # The principal UV window limit on the supplied packet member -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Packet3 Transfer
open scoped FirstSourceGaussianBanach Topology

/-- The original-position planar scalar in the finite-size UV estimate is
also the limit of the physical bare site scalars. The cap is common to the
packet, and the window, source word, and transported parameter are arbitrary. -/
theorem physicalT3_nativeUV_bareWindowTaylor_tendsto_of_memberCaps
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support : ℝ} (hSupport : 0 < support) :
    ∃ cap > (0 : ℝ), ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (i : W.weights) {T : RGTorusShape} {twist : Fin 3 → ℂ}
          (S : LastModeMovingCoordinates T twist) (hS : S.family = P.fast i)
          {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (j : Fin 2)
          (n : Finset HexVertex → ℕ) (loc : (V : Finset HexVertex) → HexVertex → Fin (n V))
          (site : (V : Finset HexVertex) → Fin (n V) → HexCoord),
          (∀ V x, x ∈ V → site V (loc V x) = torusFirstStepModeCoordinates x.1) →
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let O := P.O i z
          let f := physicalVacuumNativeLatticeRow S.family S.member O j
          let C (V : Finset HexVertex) : Matrix (Fin (n V)) (Fin (n V)) ℂ :=
            fun a b => f (site V a - site V b)
          let aug V t := gaussianCovarianceFunctional (C V)
            (allWordPlanarWindowPolynomial D β ξ (P.cut i).cutoff.weights e V (loc V) t)
          let I := Σ k, VacuumPositivePlanarCutoffHistory T e k
          let original : Set I := {v | v.2.2.1.val.2 = 0}
          let row (v : I) := physicalVacuumBarePlanarCutoffRow D β ξ (P.cut i).cutoff.weights S O
            e v.2.1 v.2.2.1 v.2.2.2 j
          (∀ V, aug V 0 ≠ 0) ∧
          Tendsto (fun V => ((m+1).factorial : ℂ)⁻¹ * iteratedFDeriv ℂ (m+1)
            (fun t => Complex.log (aug V t / aug V 0)) 0 (allWordCoordinateDirection (m+1)))
            atTop (𝓝 (∑' v : original, row v.val)) := by
  obtain ⟨p,hp,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨capC,hcapC,hCaps⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound support p hSupport hp
  obtain ⟨capM,hcapM,hMass⟩ := physicalVacuumBarePlanarCutoff_allWordMass_of_supportBound_and_externalInputs
    F.D hexistence hparity (fun i : W.weights => i.val) support p hSupport hp
    (fun i => hpressure i.val i.property)
  refine ⟨min capC capM, lt_min hcapC hcapM, ?_⟩
  intro s b P hs
  obtain ⟨m,G,hm,hm',hG,hCaps⟩ := hCaps P.C s (hs.trans (min_le_left _ _))
  obtain ⟨u,a,hu,ha,L,M,hRoot⟩ := vacuumPlanarBareWindowControls_of_chartMass
    F.D hexistence hparity (C₀ := P.C) (fun i : W.weights => i.val) p G m hp hG hm hm'
    (fun i => hpressure i.val i.property)
  obtain ⟨_,_,_,_,hMass⟩ := hMass P.C s (hs.trans (min_le_right _ _))
  filter_upwards [hRoot, hMass] with β hRoot hMass
  intro D hβ ξ hξ Q i T twist S hS q e j n loc site hsite
  cases S with
  | mk V z discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    let S : LastModeMovingCoordinates T twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    let K := P.K i
    let O := P.O i z
    have hChart : S.family.source.chart = kasteleynFamilyChart i.val := rfl
    have hSupp : firstStepFamilyMovingSupportConstant S.family.source ≤ support := (P.support_eq i).le
    have hO : S2PhysicalChart S.family S.member O := P.chart i z
    have hK := P.covariance_eq i z
    obtain ⟨hl,hmass,hline⟩ := hCaps i.val S.family S.member O K hChart hSupp rfl hO hK
    obtain ⟨white,black,hGram,_⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu z
    obtain ⟨hdet,hroot⟩ := hRoot hβ ξ hξ Q S O i K (P.weight_eq i) white black hGram hline
    have hAbs := (hMass hβ ξ hξ Q S O i K (P.weight_eq i) hChart hSupp rfl hO hK e j).1
    have hRead := physicalT3_nativeUV_bareWindowTaylor_tendsto_of_rootedActivity
      Q S O j K hK u white black hGram L (M i) m a hm ha.le hdet (hl j) (hmass j)
      e ha n site loc hsite (fun _ x _ => hroot j x) hAbs
    have hWeight : (P.cut i).cutoff.weights = K.weights := by rw [P.cut_eq i, P.weight_eq i]; rfl
    simpa only [vacuumLiftedSourceEdge_zero, hWeight] using hRead

end TiltedIsing.Impl.RG.Weak51
