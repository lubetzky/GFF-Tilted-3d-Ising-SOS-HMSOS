-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeImageRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeRows

/-! # Mixed tags on the original torus UV child word and forest windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

variable {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
  {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
  (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
  (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
  (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
  (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
  {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)

/-- The history-dependent image window after imposing the native colour guard. -/
@[expose] noncomputable def UVQuotientCutoff.taggedNativeImageHistory
    (W : UVJointImageWindow E images) (v : QuotientWord T)
    (k : ↥F.orders) (h : UVNativeWordHistory F k v.1) (z : ℂ) : ℂ :=
  ∑ a ∈ (W k.val h.val v).filter (fun a =>
    ∀ i, (out (a i).1).2 = decide (((uvEmittingLabel h.val) i).2 = 0)),
    F.taggedNativeImageRow D β ξ hT G S O cut r out o v k h a z

/-- The polynomial in ordinary tags at fixed compensator tag. It uses the
original history-dependent image windows and the native colour filter. Each
term records all ordered primitive tags, including repeated tags. -/
@[expose] noncomputable def UVQuotientCutoff.taggedNativeImagePolynomial
    {ι : Type*} [DecidableEq ι] (tag : TorusFirstTreesInput T J[T,E] → ι)
    (W : UVJointImageWindow E images) (v : QuotientWord T) (z : ℂ) : MvPolynomial (Option ι) ℂ :=
  ∑ k : ↥F.orders, ∑ h : UVNativeWordHistory F k v.1,
    MvPolynomial.monomial (physicalT3ChildTagCount (some ∘ tag ∘ h.val.1))
      (F.taggedNativeImageHistory D β ξ hT G S O cut r out o W v k h z)

private theorem taggedHistoryPolynomial_coeff {ι K : Type*} [DecidableEq ι] [Fintype K]
    {H : K → Type*} [∀ k, Fintype (H k)]
    (count : ∀ k, H k → ι →₀ ℕ) (row : ∀ k, H k → ℂ) (α : ι →₀ ℕ) :
    (∑ k, ∑ h, MvPolynomial.monomial (count k h) (row k h)).coeff α =
      ∑ k, ∑ h, if count k h = α then row k h else 0 := by
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]

/-- At fixed compensator tag, extracting an ordinary coefficient selects
whole original primitive tuples on the native history and image windows. -/
theorem UVQuotientCutoff.taggedNativeImagePolynomial_coeff
    {ι : Type*} [DecidableEq ι] (tag : TorusFirstTreesInput T J[T,E] → ι)
    (W : UVJointImageWindow E images) (v : QuotientWord T) (α : Option ι →₀ ℕ) (z : ℂ) :
    (F.taggedNativeImagePolynomial D β ξ hT G S O cut r out o tag W v z).coeff α =
      ∑ k : ↥F.orders, ∑ h : UVNativeWordHistory F k v.1,
        if physicalT3ChildTagCount (some ∘ tag ∘ h.val.1) = α then
          F.taggedNativeImageHistory D β ξ hT G S O cut r out o W v k h z
        else 0 := by
  exact taggedHistoryPolynomial_coeff (H := fun k : ↥F.orders => UVNativeWordHistory F k v.1)
    (fun _ h => physicalT3ChildTagCount (some ∘ tag ∘ h.val.1))
    (fun k h => F.taggedNativeImageHistory D β ξ hT G S O cut r out o W v k h z) α

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
