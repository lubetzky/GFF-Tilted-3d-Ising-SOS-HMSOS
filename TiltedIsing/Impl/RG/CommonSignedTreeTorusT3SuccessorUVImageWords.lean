-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVImageLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial
import Mathlib.Tactic

/-! # Signed UV amplitudes at the native outgoing image cutoff -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The physical UV retained map after the outgoing site convolution.
The reflection, dual, both projections and inverse jet factors use
the absorbed moment's original conventions. -/
@[expose] noncomputable def uvRetainedImageTransport
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace G.modes :=
  let A := movingNativeChart O
  let P := G.projection (physicalNativeShellChart A) (if j = 0 then 0 else 1)
  let R := physicalTorusFieldDiagonalScaling fun i => (physicalTorusUVJetFactor G S O j i)⁻¹
  let f := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid A.shell.p)
  P.comp ((R.comp (G.projection O 0)).comp f)

/-- The independent absorbed evaluator inserts this map with its finite
outgoing image convolution. The effective internal covariance is a
separate argument to the UV Gaussian evaluator. -/
@[expose] noncomputable def uvRetainedImageMap
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) (F : Fin (2 * d) → Finset Γ[T]) :
    GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace G.modes :=
  (uvRetainedImageTransport G S O cut r out j).comp (uvOutgoingImageLift cut G.twist r out o F)

/-- The physical retained map is obtained by composing the same
transport with the complete outgoing convolution. -/
theorem physicalTorusUVRetainedSiteMap_eq_imageTransport
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2) :
    physicalTorusUVRetainedSiteMap G S O cut r out j =
      (uvRetainedImageTransport G S O cut r out j).comp (physicalTorusUVSiteLift cut G.twist r out) :=
  rfl

/-- A labelled outgoing UV occurrence keeps the original site index
and one retained period image at that site. -/
abbrev UVOutgoingImageAddress {T : RGTorusShape} {d : ℕ}
    (F : Fin (2 * d) → Finset Γ[T]) :=
  Σ j, ↥(F j)

/-- The exact Fourier contribution of one original site and image to
an emitted slot. The test applies the physical retained map after
the signed lift. -/
@[expose] noncomputable def uvRetainedImageEntry
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) {F : Fin (2 * d) → Finset Γ[T]}
    (p : Fin (Fintype.card Q[T]) × Fin 2) (u : Fin (2 * G.modes))
    (a : UVOutgoingImageAddress F) : ℂ :=
  physicalTorusOuterOutgoingImage cut G.twist r p.2
    (o (rgBerezinCoordinateIndex T p.1)) (o (out a.1).1, (out a.1).2) a.2.val *
    uvRetainedImageTransport G S O cut r out j (Pi.single a.1 1) u

/-- The finite outgoing map equals the sum over the retained native
site and image addresses, at the original Fourier coordinate. -/
theorem uvRetainedImageMap_wordVector
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) (F : Fin (2 * d) → Finset Γ[T])
    (p : Fin (Fintype.card Q[T]) × Fin 2) (u : Fin (2 * G.modes)) :
    uvRetainedImageMap G S O cut r out j o F (physicalTorusOuterWordVector p) u =
      ∑ a : UVOutgoingImageAddress F, uvRetainedImageEntry G S O cut r out j o p u a := by
  let v := uvOutgoingImageLift cut G.twist r out o F (physicalTorusOuterWordVector p)
  let P := uvRetainedImageTransport G S O cut r out j
  have hv : v = ∑ l : Fin (2 * d), v l • (Pi.single l 1 : GeneratorSpace d) := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using
      ((Pi.basisFun ℂ (Fin (2 * d))).sum_repr v).symm
  change P v u = _
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro l _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, v, uvOutgoingImageLift_wordVector,
    Finset.sum_mul, ← Finset.sum_coe_sort (F l)]
  rfl

/-- The primitive site and colour that emit one ordered UV slot. -/
@[expose] noncomputable def uvEmittingLabel
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (h : PhysicalTorusOuterHistory J k n)
    (i : Fin (physicalT3OuterEmittedDegree h)) : Fin (Fintype.card Q[T]) × Fin 2 :=
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun i => (label i).2 != 0) h.2.1.val
  label (firstTreeRoleExternalSlot role h.2.1.property i)

/-- The allocated UV contraction before the outgoing generators act. -/
@[expose] noncomputable def uvAllocatedFactor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
      k n) (owner : Fin m → Fin k) : ℂ :=
  let word := physicalTorusOuterWords h.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun i => (label i).2 != 0) h.2.1.val
  let family := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.2.1.property)
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
  let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
  let alloc i := sourceDirectionalDerivative
    (sourceAllocatedDirections owner (fun j => Pi.single (w j) 1) i)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E X) (h.1 i)) 0
  let history := h.2.2.2.1.val
  outerBBFProduct h.2.2.1.val family.blackVertex family.whiteVertex history
    ((m.factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * family.wickSign *
      (contractionHistorySign history : ℂ)) alloc (C.submatrix b v)

private theorem outerBBFProduct_mul_sign {V : Type*} [Fintype V] [LinearOrder V] {q k : ℕ}
    (P : Finset (ForestPair V)) (b v : Fin q → V)
    (history : ContractionHistory q P.toList.length)
    (sign c : ℂ) (alloc : Fin k → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    outerBBFProduct P b v history (sign * c) alloc C =
      outerBBFProduct P b v history sign alloc C * c := by
  unfold outerBBFProduct
  ac_rfl

private theorem uvAllocatedAmplitude_factorization
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} (w : Fin m → E)
    (L : GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace n)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
      k n) (owner : Fin m → Fin k) :
    physicalT3OuterAllocatedAmplitude D β ξ hT cut y C w L h owner =
      uvAllocatedFactor D β ξ hT cut y C w h owner *
        ∏ i, L (physicalTorusOuterWordVector (uvEmittingLabel h i)) (h.2.2.2.2 i) := by
  unfold physicalT3OuterAllocatedAmplitude uvAllocatedFactor uvEmittingLabel
  exact outerBBFProduct_mul_sign _ _ _ _ _ _ _ _

/-- The amplitude of one outgoing image assignment of the original
allocated UV history. The internal Gaussian channel is evaluated with
its original covariance and keeps its selected and residual labels. -/
@[expose] noncomputable def uvAllocatedImageWeight
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) (F : Fin (2 * d) → Finset Γ[T])
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
      k G.modes) (owner : Fin m → Fin k)
    (a : Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress F) : ℂ :=
  uvAllocatedFactor D β ξ hT cut G.twist C w h owner *
    ∏ i, uvRetainedImageEntry G S O cut r out j o (uvEmittingLabel h i) (h.2.2.2.2 i) (a i)

/-- At a fixed allocated UV history, the independent finite outgoing
map expands to the original image addresses of all emitted slots.
The connected and source factorials and the signed BBF multiplier
are unchanged. -/
theorem uvAllocatedAmplitude_eq_imageSum
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (j : Fin 2)
    (o : Q[T] → HexCoord) (F : Fin (2 * d) → Finset Γ[T])
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (w : Fin m → E)
    (h : PhysicalTorusOuterHistory (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
      k G.modes) (owner : Fin m → Fin k) :
    physicalT3OuterAllocatedAmplitude D β ξ hT cut G.twist C w
        (uvRetainedImageMap G S O cut r out j o F) h owner =
      ∑ a : Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress F,
        uvAllocatedImageWeight D β ξ hT G S O cut r out j o F C w h owner a := by
  let entry (i : Fin (physicalT3OuterEmittedDegree h)) (a : UVOutgoingImageAddress F) :=
    uvRetainedImageEntry G S O cut r out j o (uvEmittingLabel h i) (h.2.2.2.2 i) a
  have hEntries :
      (∏ i : Fin (physicalT3OuterEmittedDegree h), (uvRetainedImageMap G S O cut r out j o F)
        (physicalTorusOuterWordVector (uvEmittingLabel h i)) (h.2.2.2.2 i)) =
      ∑ a : Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress F, ∏ i, entry i (a i) := by
    simp only [uvRetainedImageMap_wordVector, Fintype.prod_sum, entry]
  rw [uvAllocatedAmplitude_factorization D β ξ hT cut G.twist C w,
    hEntries, Finset.mul_sum]
  rfl

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

