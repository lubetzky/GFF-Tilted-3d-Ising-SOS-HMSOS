-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedIntegral
public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedSubsets

/-! # Retained subsets of a mixed prepared-window cumulant -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- With the direction in slot zero, the coordinate of the staged cumulant is
its retained-subset sum against the mixed measure. The normalization is the
same reciprocal factorial as in the cumulant test. -/
theorem stagedCumulantTest_mixed_cons_eq_subsetIntegrals (w : Window) (g : ℝ) (j : ℕ)
    {r : ℕ} (t₀ : StagedTerm w) (τ : Fin r → StagedTerm w)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :
    let tt : Fin (r + 1) → StagedTerm w := Fin.cons t₀ τ
    let Y := ∀ i, Pos (tt i).f 0
    let P (K : ∀ i, Finset (Fin (tt i).f)) (y : Y) (i : Fin (r + 1)) :=
      ExteriorAlgebra.ιMulti ℂ (tt i).f (fun l =>
        if l ∈ K i then (0, phiGen (stagedJet w ((tt i).β l) ((tt i).rdirs l) (y i (.inl l))))
        else (nativeOrdinaryFastJet (packet7InitialRadius w.D) w.L (stagedTorus w)
          (stagedFieldUnit w) ((tt i).β l) ((tt i).rdirs l) (y i (.inl l)), 0))
    let C := Matrix.diagonal (stagedStepCov w g j)
    let read := (((r + 1).factorial : ℂ)⁻¹) • (basis _).coord S
    stagedCumulantTest w g j S (r + 1) (Fin.cons t₀.value (fun i => (τ i).ordinaryValue)) =
      (∏ i, (tt i).coeff) * ∑ K : (∀ i, Finset (Fin (tt i).f)), ∫ᵛ y,
        read (phiEmbed (gaussianCovarianceJointCumulant C (P K y)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct (stagedMixedVertexMeasure t₀ τ)] := by
  classical
  intro tt Y P C read
  let μ := stagedMixedVertexMeasure t₀ τ
  let hFinite (i : Fin (r + 1)) : IsFiniteMeasure (μ i).variation :=
    stagedMixedVertexMeasure_finite t₀ τ i
  let X (y : Y) (i : Fin (r + 1)) :=
    stagedWedge w (tt i).β (tt i).rdirs (y i ∘ Sum.inl)
  let v (y : Y) (i : Fin (r + 1)) : PreparedCoords w := fun U => (basis _).coord U (X y i)
  have hShell (y : Y) (i : Fin (r + 1)) : packet9ShellOfCoordinates (v y i) = X y i := by
    apply (basis _).repr.injective
    apply Finsupp.ext
    intro U
    exact stagedShell_coord w (v y i) U
  have hpoint (y : Y) : stagedCumulantTest w g j S (r + 1) (v y) =
      read (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => splitAlg (substitute (X y i))))) := by
    rw [stagedCumulantTest_apply]
    simp only [hShell, read, LinearMap.smul_apply, smul_eq_mul, C]
  have h := stagedCumulantTest_mixed_cons_eq_integral w g j t₀ τ S
  dsimp only at h
  change _ = (∏ i, (tt i).coeff) * ∫ᵛ y, stagedCumulantTest w g j S (r + 1) (v y)
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] at h
  rw [h]
  congr 1
  simp only [hpoint]
  exact nativeOrdinaryCumulantIntegral_eq_retainedSubsets_of_finiteVariation
    (packet7InitialRadius w.D) w.L (stagedTorus w) (stagedFieldUnit w) C
    (fun i => (tt i).β) (fun i => (tt i).rdirs) μ read

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
