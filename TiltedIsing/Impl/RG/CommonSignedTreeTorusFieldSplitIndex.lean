-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumOriginalOrder

/-! # The disjoint retained-field contraction index at one cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- An exceptional torus field history retains its original allocation
and the first large endpoint, along with its emitted assignment. -/
abbrev PhysicalFieldExceptionalHistory
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) (k n : ℕ) :=
  Σ (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (k+1) n),
    {owner : Fin (m+1) → Fin (k+1) // VacuumTorusAllocationIncident word owner i.1} ×
    VacuumFirstExceptionalEndpoint D i.1

/-- An order is partitioned into short marked regular rows, separate
long torus and plane regular rows, exceptional torus histories, and
omitted bare plane histories. The first large endpoint is retained
on both exceptional sectors. -/
abbrev PhysicalFieldSplitIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m : ℕ} (word : Fin (m+1) → E) (k n : ℕ) :=
  (Σ a : PhysicalFieldRegularAllocatedHistory D T word k n, a.SplitIndex hT) ⊕
    (PhysicalFieldExceptionalHistory D T word k n ⊕
      (Σ owner : Fin (m+1) → Fin (k+1), PhysicalFieldOmittedPlanarHistory D (T := T) (Subtype.val ∘ word) owner n))

/-- The disjoint signed evaluator uses the positive torus orientation
and negative plane orientation at one absorbed cutoff. Only the short
regular branch uses a mixed covariance mark. -/
@[expose] noncomputable def physicalFieldSplitRow
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (word : Fin (m+1) → E)
    (j : Fin 2) (U : Finset (Fin (2*G.modes))) :
    PhysicalFieldSplitIndex D hT word k G.modes → ℂ
  | .inl ⟨a, row⟩ => physicalFieldRegularSplitRow D β ξ hT G cut S O r j U a row
  | .inr (.inl ⟨i, owner, _⟩) =>
      physicalTorusFieldAllocatedCutoffRow D β ξ hT cut G.twist
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j) word
        (physicalTorusUVRetainedSiteMap G S O cut r G.sites j) U i owner.val
  | .inr (.inr ⟨owner, row⟩) =>
      -physicalFieldBarePlanarCutoffRow D β ξ cut.cutoff.weights G S O
        (Subtype.val ∘ word) owner row.1 row.2.1 j U

/-- Dropping a nonincident source allocation in a retained field row
is exact, including when the two labelled sources have the same image. -/
theorem physicalTorusFieldAllocatedCutoffRow_eq_zero_of_not_incident
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (e : Fin m → E)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (U : Finset (Fin (2*n)))
    (i : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) k n)
    (owner : Fin m → Fin k) (hi : ¬ VacuumTorusAllocationIncident e owner i.1) :
    physicalTorusFieldAllocatedCutoffRow D β ξ hT cut y C e L U i owner = 0 := by
  have h := physicalVacuumAllocatedAmplitudes_eq_zero_of_not_incident D β ξ hT cut y e owner i.1 hi
  unfold physicalTorusFieldAllocatedCutoffRow
  dsimp only
  rw [h, mul_zero, zero_mul]

end TiltedIsing.Impl.RG.Packet3

