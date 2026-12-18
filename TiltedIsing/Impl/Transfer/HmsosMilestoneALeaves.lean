-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafLocalTransfer

/-! # The local HMSOS reduction at the fixed-sector and witness-tail nodes -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge
open MeasureTheory Filter Topology

/-- Statement for `thm:fixed-sector-limit` (Theorem 5.44 [`thm:fixed-sector-limit`]).
Fix the actual enlarged HMSOS family and a compact set of target slopes.
The uniform response and weight constants precede temperature. For each
active β and slope, the unique mixing law is the limit of the exact counts
along every admitted cofinal winding sequence. The same law is canonical at
a weight with the stated free log-ratio approximation and has the bulk
response bounds. -/
def HmsosFixedSectorLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
    ∃ C₀ c₀ C₁ : ℝ, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
      ∀ θ₁ θ₂ : ℝ, (hθ : (θ₁, θ₂) ∈ K) →
        ∃! ν : StationaryErgodicLozengeLaw,
          HmsosMixingLozengeLaw ν ∧
          (∀ i : Fin 3,
            lozengeOrientationDensity ν i = coefficientRgDensity θ₁ θ₂ i) ∧
          CoefficientRgPrescribedSectorLocalLimit ((FH K hK).slice β) hβ θ₁ θ₂
            (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) ν ∧
          ∃ w : LiquidHoneycombWeights,
            CoefficientRgCanonicalInfiniteVolumeLaw ((FH K hK).slice β) hβ
              (coefficientRgSlopeMemSlice (rangeH K hK) hθ β) w ν ∧
            (let ρ := coefficientRgOpenDensityOfSlopes θ₁ θ₂
                (hK.2 (θ₁, θ₂) hθ)
             ∀ i j : Fin 3,
               |Real.log (coefficientRgLiquidEdgeWeight w i /
                     coefficientRgLiquidEdgeWeight w j) -
                   Real.log (freeWeights ρ i / freeWeights ρ j)| ≤
                 C₁ * coefficientRgMovingScale C₀ c₀ β) ∧
            ∃ response : CoefficientRgBulkSourceResponseData ν,
              response.C ≤ Cr ∧ s₀ ≤ response.s₀

/-- The guarded fixed-sector node suffices for the local diagonal port
(Theorem 5.44 [`thm:fixed-sector-limit`]; §6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosDiagonalLocal_of_fixedSector (hsector : HmsosFixedSectorLeaf) :
    HmsosDiagonalLocalStatement := by
  intro θ₁ θ₂ hθ₁ hθ₂
  let K : Set (ℝ × ℝ) := {(θ₁, θ₂)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    rintro _ rfl
    exact ⟨hθ₁, hθ₂⟩
  have hθ : (θ₁, θ₂) ∈ K := Set.mem_singleton _
  have hi := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hθ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, β₀, h₀, hβ⟩ := hsector K hK
  let D := hmsosRgVerifiedCore (expandedSlopes K hK) (expandedSlopes_positive K hK)
  refine ⟨max β₀ D.betaThreshold, h₀.trans_le (le_max_left _ _), fun β hge => ?_⟩
  have hb : β ∈ ((FH K hK).slice β).betaRange := (le_max_right _ _).trans hge
  obtain ⟨L, hm, hρ, hl, _⟩ := (hβ β ((le_max_left _ _).trans hge) hb θ₁ θ₂ hθ).exists
  refine ⟨L, hm, hmsosDiagonalReferenceLimit_of_prescribedSector
    (expandedSlopes_positive K hK) hb hi L hl, ?_⟩
  intro i
  rw [hρ i]
  fin_cases i <;> rfl

/-- The open paper inputs for the local HMSOS conclusion. -/
structure HmsosMilestoneALeaves : Prop where
  fixedSector : HmsosFixedSectorLeaf
  envelopeWitnessTail : HmsosEnvelopeWitnessTailLeaf

/-- The local convergence and every-site integrability clauses of Theorem 1 [`thm:gff-limits`] for the actual HMSOS law, conditional on the two stated leaves. -/
theorem hmsos_local_limit_of_milestoneALeaves
    (h : HmsosMilestoneALeaves)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) :=
  hmsos_local_limit_of_local_and_tail (hmsosDiagonalLocal_of_fixedSector h.fixedSector)
    (hmsosPhysicalReferenceWitnessTail_of_envelopeLeaf h.envelopeWitnessTail)
    θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

end TiltedIsing.Impl.Transfer

end
