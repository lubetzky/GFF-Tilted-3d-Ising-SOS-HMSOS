-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSamplerBinding
import Mathlib.Tactic

/-! # Independent Gaussian evaluation at the native torus cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Pull back the actual shifted-grid Gaussian matrix to the two original
site slots, including both derivatives and the Fourier volume factor. -/
@[expose] noncomputable def gaussianSitePairing {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {k : ℕ} (h : ConditionalRenormalizedTreesHistoryCoordinates k)
    (l m : JetLeg × Q[T]) : ℂ :=
  let τ := G.flavorTwist (physicalNativeShellChart A)
  let C := physicalTorusGridMatrix G A k h
  ∑ i, ∑ j, finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] l) (G.grid i) *
    C i j * finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] m) (G.grid j)

/-- The Gaussian covariance, including entries later used in the
residual determinant, equals the native pairing on the same site slots. -/
theorem gaussianSitePairing_eq_quotientShellPairing {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) :
    gaussianSitePairing G A (PhysicalT2BulkHistory.state A V k).1 = quotientShellPairing G A V k := by
  funext l m
  let D := physicalNativeShellChart A
  let τ := G.flavorTwist D
  let h := (PhysicalT2BulkHistory.state A V k).1
  let g := criticalComplexShells D (physicalShellRatio h) false k
  have hτ (ω : Fin 2) (x : ℤ × ℤ) : ‖τ ω x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p (physicalTorusBoundary G)
      (fun x => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]) ω x
  let L := finiteVolumeBBFSiteLeg Γ[T] l
  let M := finiteVolumeBBFSiteLeg Γ[T] m
  change (∑ i, ∑ j, finiteVolumeBBFGridBlack Γ[T] τ L (G.grid i) *
    physicalTorusGridMatrix G A k h i j * finiteVolumeBBFGridWhite Γ[T] τ M (G.grid j)) =
      finiteVolumeBBFGridPairing Γ[T] τ g L M
  rw [physicalTorusGridMatrix_eq_grid, finiteVolumeBBFGridCovariance, finiteVolumeBBFGridPairing_eq_sum _ _ hτ, ← G.grid.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
    rfl
  · intro j _ hj
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), mul_zero, zero_mul]
  · simp

/-- The formal connected order for one native datum, computed before
the receiving projection. The Gaussian acts on the original Wick-ordered
occurrences. The outgoing word is in raw coefficient units, so only
the lower-word factorials and the formal order factorial divide the sum. -/
@[expose] noncomputable def QuotientProductionCutoff.gaussianOutgoing
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : QuotientWord T → ℂ) (u : Fin F.degree → JetLeg × Q[T]) : ℂ :=
  ((F.order + 1).factorial : ℂ)⁻¹ *
    ∑ π : Equiv.Perm (Fin F.degree),
      (π.sign : ℂ) * ∑ x ∈ F.internal,
        let slots := jetKernelOneStepOccurrences x (Prod.fst ∘ u ∘ π) (Prod.snd ∘ u ∘ π)
        let child i := fun j => slots ((F.family.words i).get j)
        (∏ i, (((F.family.words i).length.factorial : ℂ)⁻¹ *
          (if F.matchesColor i (child i) then K ⟨_, child i⟩ else 0))) *
          renormalizedVertexCumulant F.family (jetKernelOneStepCovariance g x)

/-- The direct Gaussian cumulant at one retained outgoing word gives
the uncollected quotient coefficient at the pointwise source input. -/
theorem QuotientProductionCutoff.gaussianOutgoing_eq_coefficient
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : QuotientWord T → ℂ) (u : Fin F.degree → JetLeg × Q[T]) :
    F.gaussianOutgoing g K u = F.coefficient g (fun _ => K) [] u := by
  let a := F.family
  let J (i : Fin (F.order + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → Q[T]) :=
    if F.matchesColor i (fun j => (α j, x j)) then K ⟨_, fun j => (α j, x j)⟩ else 0
  let fac : ℂ := F.degree.factorial
  let norm : ℂ := jetKernelOneStepDatumNormalization a
  have hf (π : Equiv.Perm (Fin F.degree)) :
      jetKernelOneStepFiniteContraction a g F.internal J
        (Prod.fst ∘ u ∘ π) (Prod.snd ∘ u ∘ π) =
      ∑ x ∈ F.internal,
        jetKernelOneStepInputProduct a J
          (jetKernelOneStepOccurrences x (Prod.fst ∘ u ∘ π) (Prod.snd ∘ u ∘ π)) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g x) :=
    jetKernelOneStepFiniteContraction_apply a g F.internal J _ _
  have hNorm : fac⁻¹ * norm = ∏ i, (((a.words i).length.factorial : ℂ)⁻¹) := by
    have hn : fac ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change fac⁻¹ * (fac / ∏ i, ((a.words i).length.factorial : ℂ)) = _
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hn, one_mul, Finset.prod_inv_distrib]
  unfold coefficient physicalT3FiniteQuotientContraction
  simp only [List.length_nil, Nat.factorial_zero, Nat.cast_one, mul_one, subword,
    List.ofFn_zero, List.filterMap_nil, Finset.prod_const_one, Fintype.sum_unique, one_mul,
    jetKernelOneStepAlternating]
  change _ = ((F.order + 1).factorial : ℂ)⁻¹ *
    (fac⁻¹ * ∑ π : Equiv.Perm (Fin F.degree), (π.sign : ℂ) *
      (norm * jetKernelOneStepFiniteContraction a g F.internal J
        (Prod.fst ∘ u ∘ π) (Prod.snd ∘ u ∘ π)))
  unfold gaussianOutgoing
  apply congrArg (fun z : ℂ => ((F.order + 1).factorial : ℂ)⁻¹ * z)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [hf]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]
  rw [show ∀ (s t c : ℂ), fac⁻¹ * (s * (norm * (t * c))) =
    s * ((fac⁻¹ * norm) * t * c) from fun _ _ _ => by ring, hNorm]
  rfl

/-- A single masked Gaussian step before exterior collection. Outgoing
and receiving assignments are selected at their original ordered sites.
The positive output degrees omit the scalar of the Gaussian logarithm. -/
@[expose] noncomputable def maskedGaussianPreparation
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (R : ℕ → QuotientShellCutoff T)
    (seed : CoefficientRgFiniteSource E → QuotientWord T → ℂ) :
    ℕ → CoefficientRgFiniteSource E → QuotientWord T → ℂ
  | 0 => seed
  | k + 1 => fun X v =>
      let h := (PhysicalT2BulkHistory.state A V k).1
      let z := KernelChart.z (PhysicalT2BulkHistory.state A V (k+1)).1
      let K := maskedGaussianPreparation G A V R seed k X
      (∑ F ∈ (R k).productions, ∑ u ∈ F.outgoing, ∑ y ∈ F.receiving,
        F.receivingWeight G A (k+1) z u y v * F.gaussianOutgoing (gaussianSitePairing G A h) K u) +
        preparedDiagonalSiteCoefficient G (preparedKineticDiagonal G A V (k+1)) [] v

/-- The independent Gaussian evaluation gives the pointwise quotient
recursion at the same finite windows, at every depth. -/
theorem maskedGaussianPreparation_eq_quotientPointwise
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (R : ℕ → QuotientShellCutoff T)
    (seed : CoefficientRgFiniteSource E → QuotientWord T → ℂ)
    (k : ℕ) (X : CoefficientRgFiniteSource E) :
    maskedGaussianPreparation G A V R seed k X =
      preparedQuotientPointwise G A V R seed k X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    simp only [maskedGaussianPreparation, gaussianSitePairing_eq_quotientShellPairing,
      QuotientProductionCutoff.gaussianOutgoing_eq_coefficient, ih]
    rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

