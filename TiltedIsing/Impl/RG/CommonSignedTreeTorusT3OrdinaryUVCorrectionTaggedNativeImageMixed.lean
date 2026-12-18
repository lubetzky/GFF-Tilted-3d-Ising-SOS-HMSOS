-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeImageForest
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Mixed coefficients on the original torus UV forest and image windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- At each mixed ordinary and compensator coefficient, the native image
polynomial is read by the original tagged tuples, balanced masks, trees,
and deletion histories. The compensator derivative acts on the selected
lines, residual determinant and receiving maps together. -/
theorem UVQuotientCutoff.taggedNativeImagePolynomial_mixedCoeff_eq_forestSections
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    {ι : Type*} [DecidableEq ι] (tag : TorusFirstTreesInput T J[T,E] → ι)
    (W : UVJointImageWindow E images) (v : QuotientWord T) (α : Option ι →₀ ℕ) (n : ℕ) :
    let hist (z : ℂ) (k : ↥F.orders) (h : UVNativeWordHistory F k v.1) :=
      F.taggedNativeImageHistory D β ξ hT G S O cut r out o W v k h z
    let read (z : ℂ) :=
      ∑ k : ↥F.orders, ∑ a : UVNativeForestSection F k v.1,
        if physicalT3ChildTagCount (some ∘ tag ∘ a.1.val) = α then
          ∑ s : UVNativeForestSectionHistories a, hist z k (a.history s)
        else 0
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n
      (fun z => (F.taggedNativeImagePolynomial D β ξ hT G S O cut r out o tag W v z).coeff α) 0 =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n read 0 := by
  intro hist read
  apply congrArg (fun f : ℂ → ℂ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0)
  funext z
  refine (F.taggedNativeImagePolynomial_coeff D β ξ hT G S O cut r out o tag W v α z).trans ?_
  exact Finset.sum_congr rfl fun k _ =>
    F.sum_taggedNativeWordHistory_eq_forestSections tag k v.1 α (hist z k)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
