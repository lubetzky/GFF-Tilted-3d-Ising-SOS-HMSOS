-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JointConvergenceCards
public import TiltedIsing.Impl.RG.SmoothSourceObservableCumulants

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

/-- The coefficient-list representation needed to identify an annular edge
source cumulant with the compiled smooth-source cumulant. -/
def Packet9EdgeProfileCoefficientRepresentationAt
    (ν : StationaryErgodicLozengeLaw) {m : ℕ} (_hm : 3 ≤ m)
    (a : Fin m → EdgeSourceProfiles) (k : ℕ+)
    (A : Fin m → CoefficientRgEdge → ℂ) : Prop :=
  (∀ i, Summable (fun e => ‖A i e‖)) ∧
    Complex.ofReal (packet10EdgeSourceMixedCumulant ν a k) =
      smoothSource_observableCumulant ν m
        (fun i => smoothSource_observable (A i))

/-- The profile-to-coefficient bridge for every scale in the source class.
This is an algebraic identification input, not a cumulant estimate. -/
def Packet9EdgeProfileCoefficientRepresentations
    (ν : StationaryErgodicLozengeLaw) : Prop :=
  ∀ (m : ℕ) (hm : 3 ≤ m), ∀ (a : Fin m → EdgeSourceProfiles) (k : ℕ+),
    ∃ A : Fin m → CoefficientRgEdge → ℂ,
      Packet9EdgeProfileCoefficientRepresentationAt ν hm a k A

/-- The finite-source comparison input in the exact form consumed by
`smoothSource_observableCumulant_norm_le_of_cutoffComparison`. The constant
is uniform over the annular profile class and over scale; the finite cutoffs
may depend on the fixed profile and scale. -/
def Packet9AnnularFiniteSourceComparisonInput
    (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν) : Prop :=
  ∀ (m : ℕ) (hm : 3 ≤ m), ∀ ε R : ℝ, ∀ S : ℕ × ℕ → ℝ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin m → EdgeSourceProfiles,
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+,
        ∀ A : Fin m → CoefficientRgEdge → ℂ,
          Packet9EdgeProfileCoefficientRepresentationAt ν hm a k A →
          ∃ reference : ℕ → ℂ,
            Tendsto reference atTop (𝓝 0) ∧
            ∀ᶠ N : ℕ in atTop, ∀ᶠ F : Finset CoefficientRgEdge in atTop,
              ‖iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0
                  (fun i e => A i e.val) - reference N‖ ≤
                C * ((k : ℕ) : ℝ) ^ (-(1 / 128 : ℝ))

/-- The comparison inputs with one cold threshold chosen before the
annulus, seminorm bounds, profile list, and scale. The selected law is
kept explicit, and the response object belongs to that same law. -/
def Packet9ColdFiniteSourceInputs (F : Family) (_hF : Admissible F) : Prop :=
  ∃ β₉ : ℝ, 0 < β₉ ∧ ∀ β : ℝ, β₉ ≤ β →
    ∀ hb : β ∈ (F.D.slice β).betaRange,
      ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
        ∀ ν : StationaryErgodicLozengeLaw,
          CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
            (coefficientRgSlopeMemSlice F.range hx β) ν →
          ∃ B : CoefficientRgBulkSourceResponseData ν,
            Packet9EdgeProfileCoefficientRepresentations ν ∧
              Packet9AnnularFiniteSourceComparisonInput ν B

/-- The family form, with its cold threshold in the source order:
the threshold is fixed before every cumulant order and profile choice. -/
def Packet9ColdAnnularEdgeSourceCumulantCard
    (F : Family) (_hF : Admissible F) : Prop :=
  ∃ β₉ : ℝ, 0 < β₉ ∧ ∀ β : ℝ, β₉ ≤ β →
    ∀ hb : β ∈ (F.D.slice β).betaRange,
      ∀ x y : ℝ, ∀ hx : (x, y) ∈ F.K,
        ∀ ν : StationaryErgodicLozengeLaw,
          CoefficientRgPrescribedSectorLocalLimit (F.D.slice β) hb x y
            (coefficientRgSlopeMemSlice F.range hx β) ν →
          Packet10AnnularEdgeSourceCumulantAt ν

/-- The compiled smooth-source lemma turns the named finite-source comparison
and coefficient representation inputs into the exact annular edge-source
cumulant statement for the same law. -/
theorem packet9_annularEdgeSourceCumulantAt_of_finiteSourceComparison
    (ν : StationaryErgodicLozengeLaw)
    (B : CoefficientRgBulkSourceResponseData ν)
    (hRepresentation : Packet9EdgeProfileCoefficientRepresentations ν)
    (hComparison : Packet9AnnularFiniteSourceComparisonInput ν B) :
    Packet10AnnularEdgeSourceCumulantAt ν := by
  intro m hm ε R S
  obtain ⟨C, hC, hProfiles⟩ := hComparison m hm ε R S
  refine ⟨C, hC, ?_⟩
  intro a ha k
  obtain ⟨A, hA⟩ := hRepresentation m hm a k
  obtain ⟨reference, hReference, hComp⟩ := hProfiles a ha k A hA
  have hBound := smoothSource_observableCumulant_norm_le_of_cutoffComparison
    ν B hm A hA.1 reference hReference ((k : ℕ) : ℝ) C hComp
  rw [← hA.2, Complex.norm_real, Real.norm_eq_abs] at hBound
  exact hBound

/-- Apply the fixed-law smooth-source adapter at the same law selected
for each slope. Its cold threshold remains independent of cumulant order. -/
theorem packet9_coldAnnularEdgeSourceCumulantCard_of_finiteSourceInputs
    (F : Family) (_hF : Admissible F)
    (hInputs : Packet9ColdFiniteSourceInputs F _hF) :
    Packet9ColdAnnularEdgeSourceCumulantCard F _hF := by
  obtain ⟨β₉, hβ₉, hAt⟩ := hInputs
  refine ⟨β₉, hβ₉, ?_⟩
  intro β hβ hb x y hx ν hP5
  obtain ⟨B, hRepresentation, hComparison⟩ := hAt β hβ hb x y hx ν hP5
  exact packet9_annularEdgeSourceCumulantAt_of_finiteSourceComparison
    ν B hRepresentation hComparison

end TiltedIsing.Impl.RG.Weak51
