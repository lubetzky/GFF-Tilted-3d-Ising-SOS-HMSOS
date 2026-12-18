-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass

/-! # Joint absolute domination on the actual charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

/-- Joint domination uses the original planar histories and retains
the first-large-endpoint subfamily at both cutoffs. The common
majorant includes the complete set of relative source images. -/
@[expose] def VacuumBarePlanarJointAbsoluteMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (e : Fin 2 → CoefficientRgEdge) : Prop :=
  let I := Σ r, VacuumFullPlanarCutoffHistory T e r
  let H := Σ r, VacuumOmittedPlanarCutoffHistory D T e r
  (∃ bound : I → ℝ, Summable bound ∧ ∀ j (v : I),
    ‖physicalVacuumBarePlanarCutoffRow D β ξ w S O e v.2.1 v.2.2.1 v.2.2.2 j‖ ≤ bound v) ∧
  Summable (fun v : Fin 2 × H => ‖physicalVacuumBarePlanarCutoffRow D β ξ w S O e
    v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.1‖)

/-- Specialization to the omitted rows in the signed torus order identity. -/
theorem VacuumBarePlanarJointAbsoluteMass.omittedAt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {ξ : Ξ}
    {w : LiquidHoneycombWeights} {T : RGTorusShape} {y : Fin 3 → ℂ}
    {S : LastModeMovingCoordinates T y} {O : AdaptedInfraredCutoffData}
    {e : Fin 2 → CoefficientRgEdge} (h : VacuumBarePlanarJointAbsoluteMass D β ξ w S O e)
    (j : Fin 2) (k : ℕ) :
    Summable (fun v : VacuumOmittedPlanarCutoffHistory D T e k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ w S O e v.1 v.2.1 v.2.2.1 j‖) := by
  let row (j : Fin 2) (k : ℕ) (v : VacuumOmittedPlanarCutoffHistory D T e k) :=
    physicalVacuumBarePlanarCutoffRow D β ξ w S O e v.1 v.2.1 v.2.2.1 j
  exact vacuumPlanar_omittedSummable_of_jointMass D T e row h.2 j k

/-- On the small common chart, the actual original histories
are jointly absolutely dominated across cutoffs, connected orders and
relative source images. The first-large-endpoint rows are summable on
their own joint carrier. §5.4.2 [`sec:critical-flow`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumBarePlanarCutoff_jointMass_of_supportBound_and_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights)
    (B p : ℝ) (hB : 0 < B) (hp : 0 < p) (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ cap > (0 : ℝ), ∀ (C : FirstStepFamilyConstants) (s : {s : ℝ // 0 < s}), s.val ≤ cap →
      ∃ L : ℕ+, ∃ M : ι → Dimers.PlaneHoneycombMatching,
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange),
        ∀ (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
          {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
          (O : AdaptedInfraredCutoffData) (i : ι)
          (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
          K.weights = weight i →
          S.family.source.chart = kasteleynFamilyChart (weight i) →
          firstStepFamilyMovingSupportConstant S.family.source ≤ B →
          S.family.s₀ = s → S2PhysicalChart S.family S.member O →
          (∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
          ∀ e : Fin 2 → CoefficientRgEdge, VacuumBarePlanarJointAbsoluteMass D β ξ K.weights S O e := by
  obtain ⟨cap,hcap,hchart⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound B p hB hp
  refine ⟨cap,hcap,?_⟩
  intro C s hs
  obtain ⟨m,G,hm,hm',hG,hcaps⟩ := hchart C s hs
  obtain ⟨u,hu,L,M,habs⟩ := physicalVacuumBarePlanarCutoff_jointMass_of_chartMass
    F hexistence hparity (C₀ := C) weight p G m hp hG hm hm' hpressure
  refine ⟨L,M,?_⟩
  filter_upwards [habs] with β habs
  intro D hβ ξ hξ Q T y S O i K hw hc hB' hFs hO hK
  obtain ⟨hl,hmass,hline⟩ := hcaps (weight i) S.family S.member O K hc hB' hFs hO hK
  obtain ⟨W,B,hGram,_⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu S.member
  exact habs hβ ξ hξ Q S O i K hw hK W B hGram hl hmass hline

end TiltedIsing.Impl.RG.Packet3

