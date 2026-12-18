-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepFinite
public import TiltedIsing.Impl.RG.JetKernelOneStepAlternating
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesStatements

/-!
# Finite signed contraction in ordered occurrence coordinates

The internal windows index contracted occurrences in black-then-white order.
The sibling factorial converts ordered input families, the datum normalization
converts complete to retained degrees, and the external projection is an
average. The evaluator allows zero external degree for the separate scalar
readout.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The linear Taylor and native sine choices of momentum localization. -/
inductive Loc
  | taylor
  | sine

/-- Lattice data in the new field units. The complex history is passed to
the multiplier before the common inverse Fourier transform. -/
structure Data (E : Type) where
  p : Fin 2 → ℝ × ℝ
  s₀ : ℝ
  loc : Loc
  mult : (j : ℕ) → ConditionalRenormalizedTreesHistoryCoordinates j →
    Fin 2 → ℝ × ℝ → ℂ
  initial : E → SourceRGRawKernel

/-- The scale inherited from the chart at depth `j`. -/
@[expose] noncomputable def Data.scale {E : Type} (D : Data E) (j : ℕ) : ℝ :=
  D.s₀ / 2 ^ j

/-- All left and right jet slots are realized by the same multiplier. -/
@[expose] noncomputable def Data.pairing {E : Type} (D : Data E) (j : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates j) : JetKernelOneStepPairingData D.p :=
  jetKernelOneStepShellPairingData D.p
    (jetShellMultiplierJets (fun w => jetShellInverseDensity 1 (D.mult j h w)))

/-- The dimensionless source-free root norm, with the retained derivative
scale powers and the retained-degree factorial. -/
@[expose] noncomputable def rootNorm {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ b s : ℝ) : ENNReal :=
  K.normAt κ b s

/-- The normalized quartic increment uses the outgoing slope read from
the same shell output as the unrescaled quartic. -/
@[expose] noncomputable def quarticIncrement (lout zout lambdaIn : ℂ) : ℂ :=
  lout / (1 + zout) ^ 2 - lambdaIn

/-- A finite row of the Gaussian expansion before the external alternating
projection. Distinct finite indices can carry identical physical labels
and coordinates. -/
structure FiniteDatum (L X : Type*) (n : ℕ) where
  siblings : ℕ
  pairs : ℕ
  family : GaussianOccurrenceFamily (Fin (siblings + 1)) (pairs + pairs + n)
  even : ∀ i, Even (family.words i).length
  input : (i : Fin (siblings + 1)) →
    (Fin (family.words i).length → L) → (Fin (family.words i).length → X) → ℂ
  window : Finset (Fin (pairs + pairs) → L × X)

/-- The sibling and complete-to-retained factorials for one row. -/
@[expose] noncomputable def FiniteDatum.weight {L X : Type*} {n : ℕ}
    (d : FiniteDatum L X n) : ℂ :=
  (Nat.factorial (d.siblings + 1) : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family

/-- Evaluate a finite list of selected contractions by the signed BBF
formula. The pairings may be singular. The degree-zero call gives the
connected vacuum coefficient. -/
@[expose] noncomputable def finiteStep {L X I : Type*} {n : ℕ}
    (g : (L × X) → (L × X) → ℂ) (rows : Finset I) (datum : I → FiniteDatum L X n)
    (α : Fin n → L) (x : Fin n → X) : ℂ :=
  jetKernelOneStepAlternating (fun β y =>
    ∑ i ∈ rows, let d := datum i
      d.weight * ∑ z ∈ d.window,
        jetKernelOneStepInputProduct d.family d.input (jetKernelOneStepOccurrences z β y) *
          ∑ S ∈ wickSpanningTrees (V := Fin (d.siblings + 1)),
            ∑ c ∈ compatibleContractionHistories S.toList d.family.blackVertex d.family.whiteVertex,
              renormalizedVertexBBFChannel d.family (jetKernelOneStepCovariance g z) S c) α x

/-- On each finite cutoff the signed evaluator equals the actual finite
Gaussian cumulant, with the original external order and factorials. -/
theorem finiteStep_eq_cumulant {L X I : Type*} {n : ℕ}
    (g : (L × X) → (L × X) → ℂ) (rows : Finset I) (datum : I → FiniteDatum L X n)
    (α : Fin n → L) (x : Fin n → X) :
    finiteStep g rows datum α x =
      jetKernelOneStepAlternating (fun β y =>
        ∑ i ∈ rows, let d := datum i
          d.weight * jetKernelOneStepFiniteContraction d.family g d.window d.input β y) α x := by
  unfold finiteStep
  congr 1
  funext β y
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [jetKernelOneStepFiniteContraction_apply]
  simp only [← renormalizedVertexCumulant_eq_bbf (datum i).family (datum i).even]

/-- The external permutation sign is the same on every finite cutoff. -/
theorem finiteStep_comp {L X I : Type*} {n : ℕ}
    (g : (L × X) → (L × X) → ℂ) (rows : Finset I) (datum : I → FiniteDatum L X n)
    (α : Fin n → L) (x : Fin n → X) (π : Equiv.Perm (Fin n)) :
    finiteStep g rows datum (α ∘ π) (x ∘ π) =
      (Equiv.Perm.sign π : ℂ) * finiteStep g rows datum α x :=
  jetKernelOneStepAlternating_comp _ α x π

/-- Normalize the old-unit interaction after kinetic subtraction, then
insert the local endpoint in its already-normalized units. -/
@[expose] noncomputable def normalizedInput (ζin : ℂ) (old endpoint : SourceRGRawKernel) :
    SourceRGRawKernel :=
  sourceRGRawAdd (sourceRGRawNormalize ζin old) endpoint

/-- The canonical lattice raw step without any cutoff on the sums.
Identification with the limit of the finite evaluator requires convergence. -/
@[expose] noncomputable def Data.raw {E : Type} (D : Data E) (j : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (ζin : ℂ) (old endpoint : SourceRGRawKernel) : SourceRGRawKernel :=
  sourceRGRawGaussianStep (D.pairing j h) (normalizedInput ζin old endpoint)

end TiltedIsing.Impl.RG.Packet3

