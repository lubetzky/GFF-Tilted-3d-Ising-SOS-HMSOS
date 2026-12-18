-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumFarLength
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTreeLength
import Mathlib.Tactic

/-! # The total length of a nonzero datum with a far or oversize child

Corollaries of `uvPlaneDatum_pin_vertex_dist_le`. Let `d` be a colour datum and `j` a family of
original fast addresses, nonzero at the child words of a vertex `(π, u, h)` and an external word
`y`, and let the total length be the sum of the child lengths and the selected line length. If the
pinned external position `(y pin).2` is within `ρ` of a centre `c₀` and some primitive of the child
`l` has a support vertex at distance at least `ρ + 6 R` from `c₀`, the total length is at least
`R` (`uvPlaneDatum_length_ge_of_far`). If some primitive of the child `l` has at least `N` edges,
the total length is at least `N - 1`, with no hypothesis on the weights
(`uvPlaneDatum_length_ge_of_oversize`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- **A far primitive forces a long datum.** -/
theorem uvPlaneDatum_length_ge_of_far
    [LinearOrder FieldOccurrence] {r b n : ℕ} {p : Fin 2 → ℝ × ℝ}
    {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (emit : GeneratorSpace n →ₗ[ℂ] GeneratorSpace b)
    (amp : TorusFirstTreesPlanarInput → ℂ) (sites : ℕ ≃ HexCoord) (J : JetKernel p)
    (s : ℝ) (lc : JetLocalCoefficients) (hJ : J = JetKernel.localize p s lc)
    (d : JetKernelOneStepColorDatum (r + 1)) (V : Finset Pt)
    (π : Equiv.Perm (Fin d.external)) (u : ↥(uvPlaneInternalWords d.pairs V))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (y : Fin d.external → JetLeg × Pt)
    (j : Fin (r + 1) → UVPlaneFastRawAddress A O b)
    (hrow : ∀ i, (j i).weight C loc emit amp (uvPlaneSupportSites sites) J [] (d.family.words i).length
      (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y)
        (⟨Fin.elim0, π, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) i)
      (Prod.snd ∘ physicalT3PlaneChildWord (Prod.fst ∘ y) (Prod.snd ∘ y)
        (⟨Fin.elim0, π, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) i) ≠ 0)
    (pin : Fin d.external) (l : Fin (r + 1))
    {k : O} {I : Finset (Fin (2 * b))} {P : Fin (k.val + 1) → A}
    {hh : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) b}
    (hl : j l = Sum.inr ⟨k, I, P, hh⟩) {v : Fin (k.val + 1)} {a : HexVertex}
    (ha : a ∈ (P v).val.support) (c₀ : Pt) {ρ R : ℝ}
    (hpin : firstIntegrationLatticeLength ((y pin).2 - c₀) ≤ ρ)
    (hfar : ρ + 6 * R ≤ firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - c₀)) :
    R ≤ (∑ i, UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) (j i)) +
      physicalT3PlaneVertexSelectedLength
        (⟨Fin.elim0, π, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) := by
  have h1 := uvPlaneDatum_pin_vertex_dist_le C loc emit amp sites J s lc hJ d V π u h y j hrow pin l hl ha
  have h2 := firstIntegrationLatticeLength_add_le (torusFirstStepModeCoordinates a.1 - (y pin).2)
    ((y pin).2 - c₀)
  have h3 : torusFirstStepModeCoordinates a.1 - (y pin).2 + ((y pin).2 - c₀) =
      torusFirstStepModeCoordinates a.1 - c₀ := by abel
  rw [h3] at h2
  linarith

/-- **An oversize primitive forces a long datum.** -/
theorem uvPlaneDatum_length_ge_of_oversize
    {r b : ℕ} {A : Finset TorusFirstTreesPlanarInput} {O : Finset ℕ}
    (sites : ℕ ≃ HexCoord) (d : JetKernelOneStepColorDatum (r + 1)) (V : Finset Pt)
    (π : Equiv.Perm (Fin d.external)) (u : ↥(uvPlaneInternalWords d.pairs V))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (j : Fin (r + 1) → UVPlaneFastRawAddress A O b) (l : Fin (r + 1)) {N : ℝ}
    (hl : (j l).Oversize N) :
    N - 1 ≤ (∑ i, UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) (j i)) +
      physicalT3PlaneVertexSelectedLength
        (⟨Fin.elim0, π, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) := by
  have h1 := uvPlaneFastRawAddress_oversize_length sites N (j l) hl
  have h2 : UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) (j l) ≤
      ∑ i, UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) (j i) :=
    Finset.single_le_sum (f := fun i => UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) (j i))
      (fun i _ => UVPlaneFastRawAddress.length_nonneg _ (j i)) (Finset.mem_univ l)
  have h3 : 0 ≤ physicalT3PlaneVertexSelectedLength
      (⟨Fin.elim0, π, u, h⟩ : PhysicalT3ProductionVertex d.family [] (uvPlaneInternalWords d.pairs V)) :=
    vacuumPlanarContractionLength_nonneg _ _ (fun _ _ => firstIntegrationLatticeLength_nonneg _)
  linarith

end TiltedIsing.Impl.RG.Packet3
