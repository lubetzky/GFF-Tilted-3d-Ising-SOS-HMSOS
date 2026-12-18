-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorFiniteSizeStatements

/-! # Canonical local limits on slices with cofinal tori -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer Filter Topology

/-- Law projection on the designated slope set 
of the canonical local-limit theorem (Theorem 5.39 [`thm:canonical-local-limit`]).
The cutoff is uniform on the slice. One cofinality witness licenses the choice
of a law and response at each weight, and that choice works on every cofinal
sequence of member tori (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
@[expose] def CoefficientRgCanonicalLawAtRateScopedOn
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ)) (hK : K ⊆ F.parameterRange) (κ : ℝ) : Prop :=
  ∀ W : CoefficientRgCompactLiquidWeightSet,
    ∃ Cr s₀ : ℝ, 0 < Cr ∧ 0 < s₀ ∧
    ∃ rE CE : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < rE E) ∧ (∀ E, 0 < CE E) ∧
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      (hβ : β ∈ (F.slice β).betaRange) →
      ∃ Ncan : Finset CoefficientRgEdge → ℕ,
      (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.slice β).tori) ∧
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ K),
      ∀ w ∈ W.weights,
      ∃ ν : StationaryErgodicLozengeLaw,
        HmsosMixingLozengeLaw ν ∧
        CoefficientRgCanonicalInfiniteVolumeLaw (F.slice β) hβ
          (coefficientRgMemSliceParameterRange F (hK hξ) β) w ν ∧
        ∃ response : CoefficientRgBulkSourceResponseData ν,
          response.C ≤ Cr ∧ s₀ ≤ response.s₀ ∧
          ∀ E : Finset CoefficientRgEdge,
            rE E ≤ (response.sourceFunctional E).radius ∧
            ∀ (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ (F.slice β).tori),
              Tendsto (fun k : ℕ+ => ((T k).scale : ℕ)) atTop atTop →
              ∃ hne : ∀ k, Nonempty (RGTorusPerfectEdgeMatching (T k)),
                (∀ (S : Finset HexVertex)
                    (η : {v : HexVertex // v ∈ S} → Fin 3),
                  Tendsto (fun k : ℕ+ =>
                    coefficientRgCanonicalCylinderMass
                      (coefficientRgCanonicalLaw (F.slice β) hβ
                        (coefficientRgMemSliceParameterRange F (hK hξ) β) (T k) (hT k) w (hne k))
                      S η) atTop
                    (𝓝 (ν.measure.real {M : PlaneHoneycombMatching |
                      ∀ v : {v : HexVertex // v ∈ S}, M.val v.1 = η v}))) ∧
                ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ rE E →
                  ∀ k : ℕ+, Ncan E ≤ ((T k).scale : ℕ) →
                    ‖coefficientRgCanonicalSourceMgf (F.slice β) hβ
                        (coefficientRgMemSliceParameterRange F (hK hξ) β) (T k)
                        (hT k) w (hne k) E A -
                      Complex.exp ((response.sourceFunctional E).limit A)‖ ≤
                      CE E * Real.rpow ((T k).scale : ℝ) (-κ)

end TiltedIsing.Impl.RG
