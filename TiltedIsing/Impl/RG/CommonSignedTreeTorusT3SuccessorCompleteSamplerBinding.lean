-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSamplerQuotient
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorTable

/-! # Complete-row preparation at every finite regular-shell cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

section

variable {T : RGTorusShape}
variable (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
variable (V : JetKernel A.shell.p) (R : ℕ → QuotientShellCutoff T)

/-- Ordered coefficient of the finite Gaussian preparation with 
sampling explicit. At each positive depth the singleton branch tests
the whole sampled row and its prescribed local for every retained
primitive. Each production uses the original physical covariance and
receiving assignment, and the source-free term keeps the signed kinetic
insertion. -/
@[expose] noncomputable def preparedCompleteRowQuotient
    (seed : SourceWord → QuotientWord T → ℂ) : ℕ → SourceWord → QuotientWord T → ℂ
  | 0 => seed
  | k + 1 => fun w v =>
      let z := KernelChart.z (PhysicalT2BulkHistory.state A V (k+1)).1
      let g := quotientShellPairing G A V k
      let K := preparedCompleteRowQuotient seed k
      (∑ F ∈ (R k).productions, match w with
        | [e] => F.singletonPreparedCoefficient G A (k+1) z g K e v
        | _ => F.preparedCoefficient G A (k+1) z g K w v) +
          preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V (k+1)) w v

/-- The complete-row preparation agrees with the direct Gaussian
coefficient at each depth and each native quotient word. -/
theorem preparedCompleteRowQuotient_eq_preparedQuotientCoefficient
    (seed : SourceWord → QuotientWord T → ℂ) (k : ℕ) :
    preparedCompleteRowQuotient G A V R seed k = preparedQuotientCoefficient G A V R seed k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext w v
    simp only [preparedCompleteRowQuotient, preparedQuotientCoefficient, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro F _
    cases w with
    | nil => rfl
    | cons e w =>
      cases w with
      | nil => exact F.singletonPreparedCoefficient_eq G A _ _ _ _ e v
      | cons f w => rfl

/-- The complete-row evaluator agrees, in raw ordered quotient units,
with the labelled finite prepared atoms at each child word. The seed
hypothesis is only the finite UV presentation. Use the physical UV
presentation for the compensated input. -/
theorem preparedCompleteRowQuotient_eq_atomSum_of_seed
    (seed : SourceWord → QuotientWord T → ℂ)
    (Seed : SourceWord → QuotientWord T → Type) [∀ w v, Fintype (Seed w v)]
    (a₀ : ∀ w v, Seed w v → ℂ) (h₀ : ∀ w v, seed w v = ∑ h, a₀ w v h)
    (k : ℕ) (w : SourceWord) (v : QuotientWord T) :
    preparedCompleteRowQuotient G A V R seed k w v =
      ∑ a : PreparedQuotientAtom G R Seed k w v,
        preparedQuotientAtomWeight G A V R a₀ k w v a := by
  rw [preparedCompleteRowQuotient_eq_preparedQuotientCoefficient]
  exact preparedQuotientCoefficient_eq_atomSum_of_seed G A V R seed Seed a₀ h₀ k w v

end

/-- The compensated UV input fixes the independent seed. At each native
upper child, the complete preparation gives the finite atom sum in
the exact source subword and ordered slots consumed by the contraction. -/
theorem physicalCompleteRowUpperChild_eq_atomSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (V : JetKernel (movingNativeChart O).shell.p) (R : ℕ → QuotientShellCutoff T)
    (k : ℕ) (w : SourceWord) (B : QuotientProductionCutoff T)
    (u : Fin B.degree → JetLeg × Q[T])
    (p : PhysicalT3ProductionVertex B.family w (physicalT3QuotientWindow Γ[T] B.internal))
    (i : Fin (B.order + 1)) :
    let A := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r out 0
    let D₀ := preparedUVResidualDiagonal G S O 0
    let wi := subword w p.1 i
    let v := B.childWord w u p i
    preparedCompleteRowQuotient G A V R (F.coefficient D β ξ hT cut G.twist G C L D₀) k wi v =
      ∑ a : PreparedQuotientAtom G R (F.Atom G) k wi v,
        preparedQuotientAtomWeight G A V R
          (F.atomWeight D β ξ hT cut G.twist G C L D₀) k wi v a := by
  intro A C L D₀ wi v
  rw [preparedCompleteRowQuotient_eq_preparedQuotientCoefficient]
  exact physicalPreparedQuotientCoefficient_eq_atomSum D β ξ hT G S O cut r out F V R k wi v

/-- The ordered exterior derivative of the independently truncated
Gaussian preparation is the exterior sum of the same complete-row
quotient coefficients. The finite cutoff specifies the UV inputs and
regular production windows before the readout. -/
theorem physicalPreparedQuotientExterior_readout_eq_completeRow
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
    let U := preparedQuotientPointwise G A V R (F.pointwise D β ξ hT cut G.twist G C L D₀) k
    physicalT3PreparedInteractionReadout (fun X => quotientExteriorEvaluation G A degrees (U X)) w I =
      (monomialBasis G.modes).coord I (quotientExteriorEvaluation G A degrees
        (preparedCompleteRowQuotient G A V R (F.coefficient D β ξ hT cut G.twist G C L D₀) k
          (List.ofFn (Subtype.val ∘ w)))) := by
  intro A C L D₀ U
  rw [preparedCompleteRowQuotient_eq_preparedQuotientCoefficient]
  exact physicalPreparedQuotientExterior_readout D β ξ hT G S O cut r out F V R k degrees w I

/-- Read the finite physical Gaussian preparation directly against its
prepared atoms. The field factorial converts the raw child amplitude
to the coefficient of the ordered exterior word. -/
theorem physicalPreparedQuotientExterior_readout_eq_completeRowAtomSum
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
    let U := preparedQuotientPointwise G A V R (F.pointwise D β ξ hT cut G.twist G C L D₀) k
    let word := List.ofFn (Subtype.val ∘ w)
    let a₀ := F.atomWeight D β ξ hT cut G.twist G C L D₀
    physicalT3PreparedInteractionReadout (fun X => quotientExteriorEvaluation G A degrees (U X)) w I =
      ∑ n ∈ degrees, ∑ u : Fin n → JetLeg × Q[T],
        ∑ a : PreparedQuotientAtom G R (F.Atom G) k word ⟨n, u⟩,
          ((n.factorial : ℂ)⁻¹ * preparedQuotientAtomWeight G A V R a₀ k word ⟨n, u⟩ a) *
            (monomialBasis G.modes).coord I
              (ExteriorAlgebra.ιMulti ℂ n (physicalT3SiteGenerator G A ∘ u)) := by
  intro A C L D₀ U word a₀
  rw [physicalPreparedQuotientExterior_readout_eq_completeRow D β ξ hT G S O cut r out F V R]
  rw [preparedCompleteRowQuotient_eq_preparedQuotientCoefficient]
  exact preparedQuotientExterior_eq_atomSum_of_seed G A V R _ (F.Atom G) a₀
    (F.coefficient_eq_atomSum D β ξ hT cut G.twist G C L D₀) k word degrees I

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

