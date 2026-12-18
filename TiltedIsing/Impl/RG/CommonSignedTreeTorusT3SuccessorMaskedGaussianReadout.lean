-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMaskedGaussian

/-! # Physical ordered readout of the independently masked Gaussian preparation -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Take the ordered source derivative of the masked Gaussian at the
exact absolute quotient word consumed by an upper child. The expansion
is valid before the upper covariance or any exterior coordinate is read. -/
theorem physicalMaskedGaussianChild_taylor_eq_atomSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    let A := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let D₀ := preparedUVResidualDiagonal G S O 0
    let U := maskedGaussianPreparation G A V R (F.pointwise D β ξ hT cut G.twist G C L D₀) k
    physicalT3QuotientTaylorChild U 0 (quotientSourceDirection E) w v =
      ∑ a : PreparedQuotientAtom G R (F.Atom G) k w v,
        preparedQuotientAtomWeight G A V R
          (F.atomWeight D β ξ hT cut G.twist G C L D₀) k w v a := by
  intro A C L D₀ U
  let seed := F.pointwise D β ξ hT cut G.twist G C L D₀
  let K := F.coefficient D β ξ hT cut G.twist G C L D₀
  have hU : U = preparedQuotientPointwise G A V R seed k :=
    funext (maskedGaussianPreparation_eq_quotientPointwise G A V R seed k)
  have hK : K = physicalT3QuotientTaylorChild seed 0 (quotientSourceDirection E) :=
    funext fun w => funext (F.coefficient_eq_pointwiseTaylor D β ξ hT cut G.twist G C L D₀ w)
  have hTaylor : preparedQuotientCoefficient G A V R K k w v =
      physicalT3QuotientTaylorChild (preparedQuotientPointwise G A V R seed k)
        0 (quotientSourceDirection E) w v := by
    rw [hK]
    exact preparedQuotientCoefficient_eq_taylor_of_analytic G A V R seed
      (F.pointwise_analytic D β ξ hT cut G.twist G C L D₀) (quotientSourceDirection E) k w v
  rw [hU, ← hTaylor, ← preparedCompleteRowQuotient_eq_preparedQuotientCoefficient]
  exact preparedCompleteRowQuotient_eq_atomSum_of_seed G A V R K (F.Atom G)
    (F.atomWeight D β ξ hT cut G.twist G C L D₀)
    (F.coefficient_eq_atomSum D β ξ hT cut G.twist G C L D₀) k w v

/-- The finite Gaussian evaluator at the primitive and regular-shell
windows has the complete-row exterior expansion. The raw coefficient
of each child is identified at its ordered site word before this read. -/
theorem physicalMaskedGaussianReadout_eq_atomSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (degrees : Finset ℕ) {m : ℕ} (w : Fin m → E) (I : Finset (Fin (2 * G.modes))) :
    let A := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let D₀ := preparedUVResidualDiagonal G S O 0
    let U := maskedGaussianPreparation G A V R (F.pointwise D β ξ hT cut G.twist G C L D₀) k
    let word := List.ofFn (Subtype.val ∘ w)
    let a₀ := F.atomWeight D β ξ hT cut G.twist G C L D₀
    physicalT3PreparedInteractionReadout (fun X => quotientExteriorEvaluation G A degrees (U X)) w I =
      ∑ n ∈ degrees, ∑ u : Fin n → JetLeg × Q[T],
        ∑ a : PreparedQuotientAtom G R (F.Atom G) k word ⟨n, u⟩,
          ((n.factorial : ℂ)⁻¹ * preparedQuotientAtomWeight G A V R a₀ k word ⟨n, u⟩ a) *
            (monomialBasis G.modes).coord I
              (ExteriorAlgebra.ιMulti ℂ n (physicalT3SiteGenerator G A ∘ u)) := by
  intro A C L D₀ U word a₀
  have hU (X : CoefficientRgFiniteSource E) :
      U X = preparedQuotientPointwise G A V R (F.pointwise D β ξ hT cut G.twist G C L D₀) k X :=
    maskedGaussianPreparation_eq_quotientPointwise G A V R _ k X
  simp only [hU]
  exact physicalPreparedQuotientExterior_readout_eq_completeRowAtomSum
    D β ξ hT G S O cut r out F V R k degrees w I

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

