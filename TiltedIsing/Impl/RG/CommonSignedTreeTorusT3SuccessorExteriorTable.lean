-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientExterior
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientUVTaylor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientTaylorBinding
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparationAtoms
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation

/-! # Ordered source readout of the finite quotient table -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The exterior evaluation of a finite set of degrees of an ordered
quotient table. There is one factorial for each emitted field word. -/
@[expose] noncomputable def quotientExteriorEvaluation {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (degrees : Finset ℕ) (K : QuotientWord T → ℂ) : Algebra G.modes :=
  ∑ n ∈ degrees, ∑ u : Fin n → JetLeg × Q[T],
    ((n.factorial : ℂ)⁻¹ * K ⟨n, u⟩) •
      ExteriorAlgebra.ιMulti ℂ n (physicalT3SiteGenerator G A ∘ u)

/-- At every finite cutoff, the fixed ordered Taylor readout of the
pointwise exterior evaluation is the exterior evaluation of the
independent ordered Taylor table. The cutoff is used before taking
any source derivative. -/
theorem quotientExteriorEvaluation_readout_of_analytic
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (degrees : Finset ℕ) (K : CoefficientRgFiniteSource E → QuotientWord T → ℂ)
    (hK : ∀ v, AnalyticAt ℂ (fun X => K X v) 0)
    {m : ℕ} (w : Fin m → E) (I : Finset (Fin (2 * G.modes))) :
    physicalT3PreparedInteractionReadout (fun X => quotientExteriorEvaluation G A degrees (K X)) w I =
      (monomialBasis G.modes).coord I (quotientExteriorEvaluation G A degrees
        (physicalT3QuotientTaylorChild K 0 (quotientSourceDirection E) (List.ofFn (Subtype.val ∘ w)))) := by
  let v (n : ℕ) (u : Fin n → JetLeg × Q[T]) :=
    ExteriorAlgebra.ιMulti ℂ n (physicalT3SiteGenerator G A ∘ u)
  let c := (monomialBasis G.modes).coord I
  let a (n : ℕ) (u : Fin n → JetLeg × Q[T]) := (n.factorial : ℂ)⁻¹ * c (v n u)
  have hpoly : (fun X => c (quotientExteriorEvaluation G A degrees (K X))) =
      fun X => ∑ n ∈ degrees, ∑ u : Fin n → JetLeg × Q[T], a n u * K X ⟨n, u⟩ := by
    funext X
    simp only [quotientExteriorEvaluation, map_sum, map_smul, smul_eq_mul, a, v]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro u _
    ring
  have hD (n : ℕ) (u : Fin n → JetLeg × Q[T]) :
      ContDiffAt ℂ m (fun X => a n u * K X ⟨n, u⟩) 0 :=
    (hK ⟨n, u⟩).contDiffAt.const_smul (a n u)
  have hSumD (n : ℕ) : ContDiffAt ℂ m
      (fun X => ∑ u : Fin n → JetLeg × Q[T], a n u * K X ⟨n, u⟩) 0 :=
    (Finset.univ.analyticAt_fun_sum (fun u _ => analyticAt_const.mul (hK ⟨n, u⟩))).contDiffAt
  have hDir (n : ℕ) (u : Fin n → JetLeg × Q[T]) :
      physicalT3QuotientTaylorChild K 0 (quotientSourceDirection E)
          (List.ofFn (Subtype.val ∘ w)) ⟨n, u⟩ =
        coefficientRgSourceTaylorReadout (fun X => K X ⟨n, u⟩) w := by
    have hget : (List.ofFn (Subtype.val ∘ w)).map (quotientSourceDirection E) =
        List.ofFn (fun j => Pi.single (w j) (1 : ℂ)) := by
      rw [List.map_ofFn]
      congr 1
      funext j
      simp [quotientSourceDirection, (w j).property]
    unfold physicalT3QuotientTaylorChild coefficientRgSourceTaylorReadout
    rw [List.length_ofFn, hget, sourceDirectionalDerivative_ofFn (hK ⟨n, u⟩)]
  unfold physicalT3PreparedInteractionReadout
  change coefficientRgSourceTaylorReadout
    (fun X => c (quotientExteriorEvaluation G A degrees (K X))) w = _
  rw [hpoly]
  have hsum :
      coefficientRgSourceTaylorReadout
          (fun X => ∑ n ∈ degrees, ∑ u : Fin n → JetLeg × Q[T], a n u * K X ⟨n, u⟩) w =
        ∑ n ∈ degrees, ∑ u : Fin n → JetLeg × Q[T],
          coefficientRgSourceTaylorReadout (fun X => a n u * K X ⟨n, u⟩) w := by
    unfold coefficientRgSourceTaylorReadout
    rw [iteratedFDeriv_fun_sum_apply (fun n _ => hSumD n)]
    simp only [sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [iteratedFDeriv_fun_sum_apply (fun u _ => hD n u)]
    simp only [sum_apply, Finset.mul_sum]
  rw [hsum]
  simp only [quotientExteriorEvaluation, map_sum, map_smul, smul_eq_mul, hDir]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro u _
  rw [taylorReadout_const_mul w (fun X => K X ⟨n, u⟩) (a n u) (hK ⟨n, u⟩).contDiffAt]
  change _ = (_ * _) * c (v n u)
  dsimp only [a]
  ring

/-- Substituting the uncollected amplitudes into the finite coefficient
table gives the sum over the same labelled atoms and the same ordered
exterior coordinate. -/
theorem preparedQuotientExterior_eq_atomSum_of_seed {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (R : ℕ → QuotientShellCutoff T)
    (seed : SourceWord → QuotientWord T → ℂ) (Seed : SourceWord → QuotientWord T → Type)
    [∀ w v, Fintype (Seed w v)] (a₀ : ∀ w v, Seed w v → ℂ)
    (h₀ : ∀ w v, seed w v = ∑ h, a₀ w v h)
    (k : ℕ) (w : SourceWord) (degrees : Finset ℕ) (I : Finset (Fin (2 * G.modes))) :
    (monomialBasis G.modes).coord I
        (quotientExteriorEvaluation G A degrees (preparedQuotientCoefficient G A V R seed k w)) =
      ∑ n ∈ degrees, ∑ u : Fin n → JetLeg × Q[T],
        ∑ h : PreparedQuotientAtom G R Seed k w ⟨n, u⟩,
          ((n.factorial : ℂ)⁻¹ * preparedQuotientAtomWeight G A V R a₀ k w ⟨n, u⟩ h) *
            (monomialBasis G.modes).coord I
              (ExteriorAlgebra.ιMulti ℂ n (physicalT3SiteGenerator G A ∘ u)) := by
  simp only [quotientExteriorEvaluation, map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro u _
  rw [preparedQuotientCoefficient_eq_atomSum_of_seed G A V R seed Seed a₀ h₀ k w ⟨n, u⟩,
    Finset.mul_sum, Finset.sum_mul]

/-- The pointwise UV cutoff on the matched grid and its independent
regular-shell coefficient table have the same finite exterior readout. -/
theorem physicalPreparedQuotientExterior_readout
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
        (physicalPreparedQuotientCoefficient D β ξ hT G S O cut r out F V R k
          (List.ofFn (Subtype.val ∘ w)))) := by
  intro A C L D₀ U
  have ha : ∀ v, AnalyticAt ℂ (fun X => U X v) 0 :=
    preparedQuotientPointwise_analytic G A V R _ (F.pointwise_analytic D β ξ hT cut G.twist G C L D₀) k
  rw [quotientExteriorEvaluation_readout_of_analytic G A degrees U ha]
  have h := physicalPreparedQuotientCoefficient_eq_pointwiseTaylor D β ξ hT G S O cut r out F V R
    k (List.ofFn (Subtype.val ∘ w))
  rw [funext h]

/-- An empty production window leaves only the degree-two, source-free
kinetic insertion at a positive shell. This holds for any seed, since no
child is consumed at this cutoff. -/
theorem preparedQuotientCoefficient_succ_eq_zero_of_empty_of_nonempty
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (R : ℕ → QuotientShellCutoff T)
    (seed : SourceWord → QuotientWord T → ℂ) (k : ℕ)
    (hEmpty : (R k).productions = ∅) (w : SourceWord) (hw : w ≠ []) (v : QuotientWord T) :
    preparedQuotientCoefficient G A V R seed (k+1) w v = 0 := by
  simp [preparedQuotientCoefficient, hEmpty, preparedDiagonalSiteCoefficient, hw]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

