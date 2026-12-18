-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneOrderedSelectedFactorial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitJetFactorReserve
import Mathlib.Tactic

/-! # Original bare field masses on a supplied member -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Transfer Packet3
open scoped Classical Topology

/-- The selected plane covariances and full patch bounds yield an
absolutely summable joint series of bare field histories, including
relative source images and omitted tuples. -/
theorem physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree
    (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {support : ℝ} (hSupport : 0 < support) :
    ∃ cap > (0 : ℝ), ∀ {s : {x : ℝ // 0 < x}} {b : ℝ}
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
      ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange)
          (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (i : W.weights) (T : RGTorusShape) (hT : T ∈ D.tori)
          (G : CoefficientRgSampledPhysicalGrid T)
          (S : LastModeMovingCoordinates T G.twist) (hS : S.family = P.fast i),
          let z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar := hS ▸ S.member
          let O := P.O i z
          let cut := P.cut i
          ∀ {m : ℕ} (word : Fin (m+1) → CoefficientRgEdge) (j : Fin 2)
            (out : Finset (Fin (2*G.modes))), out.Nonempty →
            let I := Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)),
              Σ p : VacuumPlanarTuple T word owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
            Summable (fun z : I => ‖physicalFieldBarePlanarCutoffRow D β ξ cut.cutoff.weights G S O word
              z.2.1 z.2.2.1 z.2.2.2 j out‖) := by
  obtain ⟨p,hp,hpressure⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨cap₁,hCap₁,hChart⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound support p hSupport hp
  obtain ⟨cap₂,hCap₂,hJets⟩ := physicalTorusUVJetFactor_reserve_of_supportBound support hSupport
  refine ⟨min 1 (min cap₁ cap₂),lt_min one_pos (lt_min hCap₁ hCap₂),?_⟩
  intro s b P hs
  obtain ⟨m,M,hm,hmp,hM,hChart⟩ := hChart P.C s (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨u,_,_,_,hu,_,_,_,hBare⟩ := physicalFieldBarePlanar_orderedMass_of_chartMass_with_factorial
    F.D hexistence hparity (C₀ := P.C) (fun i : W.weights => i.val) p M m s.val s.property
    (hs.trans (min_le_left _ _)) hp hM hm hmp (fun i => hpressure i.val i.property)
  filter_upwards [hBare] with β hBare
  intro D hβ ξ hξ Q i T hT G S hS
  cases S with
  | mk V z discarded order J t scale hscale =>
    change V = P.fast i at hS
    subst V
    let S : LastModeMovingCoordinates T G.twist := ⟨P.fast i,z,discarded,order,J,t,scale,hscale⟩
    let O := P.O i z
    let cut := P.cut i
    intro z' O' cut' k word j out hd I
    have hSource : S.family.source.chart = kasteleynFamilyChart i.val := rfl
    have hSupp : firstStepFamilyMovingSupportConstant S.family.source = support := P.support_eq i
    have hO : S2PhysicalChart S.family S.member O := P.chart i z
    have hCov := P.covariance_eq i z
    obtain ⟨W,B,hGram,_⟩ := firstStepFamily_uniformGram (P.K i).covariance (P.K i).weights u hu z
    obtain ⟨hLoc,hM,hLine⟩ := hChart i.val S.family z O (P.K i) hSource hSupp.le rfl hO hCov
    have hJet := hJets G S i.val O hSource hSupp.le
      (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) hO
    have h := (hBare hβ ξ hξ Q hT G S O i (P.K i) (P.weight_eq i) hCov W B hGram hLoc hM hLine
      word j (hJet j) out hd).1
    have hw : cut.cutoff.weights = (P.K i).weights := by rw [P.cut_eq i,P.weight_eq i]; rfl
    exact hw.symm ▸ h

end TiltedIsing.Impl.RG.Weak51

