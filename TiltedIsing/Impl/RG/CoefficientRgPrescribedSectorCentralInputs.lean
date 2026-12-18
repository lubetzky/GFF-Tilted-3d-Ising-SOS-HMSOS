-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorSourceComparison
public import TiltedIsing.Impl.RG.CoefficientRgSectorLiquidChart

/-! # The central-sector input on the selected diagonal laws -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer Filter Topology

/-- The exact normalized density at one selected diagonal torus
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
@[expose] noncomputable def CoefficientRgSelectedSectorSequence.density
    {F : RGAdmissible (ℝ × ℝ)} {θ₁ θ₂ : ℝ}
    (s : CoefficientRgSelectedSectorSequence F θ₁ θ₂) (k : ℕ+) : OpenDensitySimplex :=
  coefficientRgOpenDensityOfSlopes ((s.firstWinding k : ℝ) / (s.period k : ℝ))
    ((s.secondWinding k : ℝ) / (s.period k : ℝ))
    ⟨div_pos (by exact_mod_cast (s.firstWinding k).pos) (by exact_mod_cast (s.period k).pos),
      div_pos (by exact_mod_cast (s.secondWinding k).pos) (by exact_mod_cast (s.period k).pos)⟩

/-- The finite normalized count is exactly the density used by the
central-sector theorem (Proposition 5.42 [`prop:interacting-central-sector`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem CoefficientRgSelectedSectorSequence.density_eq_counts
    {F : RGAdmissible (ℝ × ℝ)} {θ₁ θ₂ : ℝ}
    (s : CoefficientRgSelectedSectorSequence F θ₁ θ₂) (k : ℕ+) (i : Fin 3) :
    (s.density k).val i =
      (coefficientRgDiagonalCounts (s.period k) (s.firstWinding k) (s.secondWinding k) i : ℝ) /
        coefficientRgCanonicalVolume (coefficientRgSelectedDiagonalTorus F (s.period k)
          (s.firstWinding k) (s.secondWinding k) (s.member k)) := by
  rw [coefficientRgCanonicalVolume_eq_torusArea _ _ _ _ (coefficientRgSelectedDiagonalTorus_lattice
    F (s.period k) (s.firstWinding k) (s.secondWinding k) (s.member k))]
  exact (coefficientRgDiagonalCount_div_volume _ _ _ i).symm

/-- Insert the exact central-sector estimate into the prescribed-sector
source bundle. The matched output is allowed to vary with the exact
finite density, and the response is identified with the chart law at
that output's weights (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgPrescribedSectorSourceInputs_of_centralSector_and_tunedChart
    {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {K : Set OpenDensitySimplex} (hK : IsCompact K) (MP : CoefficientRgMatchedFlowParameters)
    {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hcentral : CoefficientRgInteractingCentralSectorStatement F) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ {θ₁ θ₂ : ℝ} (hξ : (θ₁, θ₂) ∈ F.parameterRange)
        {U : Set (ℝ × ℝ)} {NP : ℕ}
        (data : CoefficientRgCanonicalPressureTailData (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F hξ β) U NP)
        {rE CE : Finset CoefficientRgEdge → ℝ} {Ncan : Finset CoefficientRgEdge → ℕ} {κ : ℝ},
        (∀ u : U, CoefficientRgCanonicalCylinderComparisonAt hβ
          (coefficientRgMemSliceParameterRange F hξ β)
          (data.weights u.val u.property) (data.law u.val u.property) rE CE Ncan κ) →
        (∀ s : CoefficientRgSelectedSectorSequence (F.slice β) θ₁ θ₂,
          ∃ u : ℕ+ → U, ∀ᶠ k in atTop,
            s.density k ∈ K ∧ ∃ P : PhysicalDispersionSetup,
              CoefficientRgTunedOutput (F.slice β) β hβ (θ₁, θ₂)
                (coefficientRgMemSliceParameterRange F hξ β) MP (s.density k) C₀ c₀ C₁
                (data.weights (u k).val (u k).property) P) →
        CoefficientRgPrescribedSectorSourceInputsAt data := by
  obtain ⟨c, β₀, hc, hβ₀, hE⟩ := hcentral K hK MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  refine ⟨β₀, hβ₀, fun β hβle hβ θ₁ θ₂ hξ U NP data rE CE Ncan κ hcomp htuned => ?_⟩
  constructor
  intro s
  obtain ⟨u, hu⟩ := htuned s
  refine ⟨u, fun E => ?_⟩
  obtain ⟨r, C, hr, hC, hsource⟩ := hE E
  refine ⟨r, C, hr, hC, ?_⟩
  filter_upwards [hu] with k hk
  obtain ⟨hρ, P, hP⟩ := hk
  dsimp only
  let T := coefficientRgSelectedDiagonalTorus (F.slice β) (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hT := coefficientRgSelectedDiagonalTorus_mem (F.slice β) (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hL := coefficientRgSelectedDiagonalTorus_lattice (F.slice β) (s.period k)
    (s.firstWinding k) (s.secondWinding k) (s.member k)
  let hk := coefficientRgDiagonalSector_nonempty (s.period k) (s.firstWinding k)
    (s.secondWinding k) hL
  obtain ⟨_, ν, R, hν, _, hrR, hbound⟩ :=
    hsource β hβle hβ (θ₁, θ₂) hξ T hT _ hk (s.density k) hρ
      (s.density_eq_counts k) (data.weights (u k).val (u k).property) P hP
  have he := (hcomp (u k)).unique ν hν
  cases he
  exact ⟨R, hrR, hbound⟩

end TiltedIsing.Impl.RG
