-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBareVacuumSelected
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass

/-! # Bare vacuum mass for all words on a supplied chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal Topology

/-- On the small common chart, the actual original histories
are jointly absolutely dominated across cutoffs, connected orders and
relative source images. Both geometric constants precede temperature and word length. -/
theorem physicalVacuumBarePlanarCutoff_allWordMass_of_supportBound_and_externalInputs
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (weight : ι → LiquidHoneycombWeights)
    (B p : ℝ) (hB : 0 < B) (hp : 0 < p) (hpressure : ∀ i, p ≤ freeDimerPressure (weight i)) :
    ∃ cap > (0 : ℝ), ∀ (C : FirstStepFamilyConstants) (s : {s : ℝ // 0 < s}), s.val ≤ cap →
      ∃ A L : ℝ, 0 < A ∧ 0 < L ∧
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
          ∀ {m : ℕ} (word : Fin (m+1) → CoefficientRgEdge) (j : Fin 2),
            let I := Σ k, VacuumPositivePlanarCutoffHistory T word k
            let row (z : I) := physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O word
              z.2.1 z.2.2.1 z.2.2.2 j
            Summable (fun i => ‖row i‖) ∧ (∑' i, ‖row i‖) ≤ A * L^(m+1) := by
  obtain ⟨cap,hcap,hchart⟩ := vacuumPlanarAbsorbedChartMass_of_supportBound B p hB hp
  refine ⟨cap,hcap,?_⟩
  intro C s hs
  obtain ⟨m,G,hm,hm',hG,hcaps⟩ := hchart C s hs
  obtain ⟨u,A,L,hu,hA,hL,habs⟩ := physicalVacuumBarePlanar_allWordMass_of_chartMass
    F hexistence hparity (C₀ := C) weight p G m hp hG hm hm' hpressure
  refine ⟨A,L,hA,hL,?_⟩
  filter_upwards [habs] with β habs
  intro D hβ ξ hξ Q T y S O i K hw hc hB' hFs hO hK
  obtain ⟨hl,hmass,hline⟩ := hcaps (weight i) S.family S.member O K hc hB' hFs hO hK
  obtain ⟨W,B,hGram,_⟩ := firstStepFamily_uniformGram K.covariance K.weights u hu S.member
  exact habs hβ ξ hξ Q S O i K hw hK W B hGram hl hmass hline

end TiltedIsing.Impl.RG.Packet3

