-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOmittedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRootImages
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeJointCount
import Mathlib.Tactic

/-! # Source allocations of the split vacuum series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51 MeasureTheory
open scoped ENNReal

/-- The original allocation remains visible in every row, including
the exceptional and omitted branches. -/
@[expose] def PhysicalVacuumTreeSplitIndex.owner
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {hT : T ∈ D.tori} {E : Finset CoefficientRgEdge} {k m : ℕ} {e : Fin (m+1) → E} :
    PhysicalVacuumTreeSplitIndex D hT e k → (Fin (m+1) → Fin (k+1))
  | .short _ a _ _ => a.1
  | .longTorus _ a _ => a.1
  | .longPlane _ a _ _ => a.1
  | .exceptional _ owner _ _ _ => owner
  | .omitted owner _ => owner

/-- The genuine source factorial controls all labelled allocations and
all connected orders on the named rows. A branching ratio at most
one quarter gives the source-order envelope for analytic summation.
The fibre estimate includes the unary order and any spatial factor in
`B`. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumTreeSplit_jointMajorant_of_allocatedOrderBounds
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    {B L a : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (ha : 0 ≤ a) (hasmall : a ≤ 1/4) :
    let I (k : ℕ) := PhysicalVacuumTreeSplitIndex D hT e k
    let row (z : Σ k, I k) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r e z.2
    (∀ k (o : Fin (m+1) → Fin (k+1)),
      let F := {z : I k // z.owner = o}
      let c (z : F) := ‖row ⟨k,z.val⟩‖
      Summable c ∧ (∑' z, c z) ≤ B * L^(m+1) * a^k * sourceAllocationFactor o) →
    Summable (fun z => ‖row z‖) ∧ (∑' z, ‖row z‖) ≤ 2*B*(2*L)^(m+1) := by
  intro I row h
  exact vacuumConnectedOrders_norm_le
    (fun _ z => z.owner) row hB hL ha hasmall h

/-- After rooting the first label, all other source-image choices fit
one exponential size reserve per endpoint and the original allocation
factor. The proof groups labels by owner before paying their factorials. -/
theorem vacuumTreeSplit_sourceImageChoices_le_of_sizeReserve
    {m k : ℕ} (owner : Fin (m+1) → Fin k) (size : Fin k → ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    (∏ j : Fin m, (size (owner j.succ) : ℝ)) / ((m+1).factorial : ℝ) ≤
      (∏ v, Real.exp (δ * size v)) * δ⁻¹ ^ m * sourceAllocationFactor owner := by
  classical
  let f (j : Fin m) := owner j.succ
  let A (v : Fin k) := {j : Fin m // f j = v}
  let B (v : Fin k) := {j : Fin (m+1) // owner j = v}
  let a (v : Fin k) := Fintype.card (A v)
  let b (v : Fin k) := Fintype.card (B v)
  have hle (v : Fin k) : a v ≤ b v := Fintype.card_le_of_injective
    (fun j : A v => (⟨j.val.succ, j.property⟩ : B v))
    (fun x y h => Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)))
  have hs : ∑ v, a v = m := by
    simpa only [a, Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  have hprod : (∏ j : Fin m, (size (f j) : ℝ)) = ∏ v, (size v : ℝ) ^ a v := by
    rw [← (Equiv.sigmaFiberEquiv f).prod_comp (fun j => (size (f j) : ℝ)), Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro v _
    change (∏ j : A v, (size (f j.val) : ℝ)) = (size v : ℝ) ^ a v
    have hf (j : A v) : f j.val = v := j.property
    simp only [hf, Finset.prod_const, Finset.card_univ, a]
  have hv (v : Fin k) : (size v : ℝ) ^ a v ≤
      Real.exp (δ * size v) * ((b v).factorial : ℝ) * δ⁻¹ ^ a v := by
    refine (vacuumFirstChange_edgeChoices_le_sourceReserve (size v) (a v) hδ).trans ?_
    gcongr
    exact hle v
  change (∏ j : Fin m, (size (f j) : ℝ)) / _ ≤ _
  rw [hprod]
  apply (div_le_div_of_nonneg_right (Finset.prod_le_prod₀ (fun v _ => by positivity)
    (fun v _ => hv v)) (by positivity)).trans_eq
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs, sourceAllocationFactor]
  simp only [b, B]
  ring

/-- Transfer the rooted size-reserve estimate for the repeated source
to the omitted endpoint of the revised split. The two bare cutoffs
are still evaluated with their own patch and covariance. -/
theorem physicalVacuumTreeSplit_omitted_repeated_mass_of_rootedSize
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (cut : TorusFirstStepCutoff)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (hweight : cut.cutoff.weights = K.weights)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {E : Finset CoefficientRgEdge} (e : E) {σ : ℝ} (hσ : 0 ≤ σ) :
    let word : Fin 2 → E := fun _ => e
    let J := Σ k, VacuumOmittedPlanarCutoffHistory D T (Subtype.val ∘ word) k
    let row (i : J) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r word (.omitted i.2.1 i.2.2)
    let A p := (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c p) *
      ENNReal.ofReal (Real.exp (σ * p.edges.card)) * (1 + (p.edges.card : ℝ≥0∞))
    let R (j : Fin 2) := firstTreePatternSeries TorusFirstTreesPlanarInput.support A
      (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j))
      (blackVertex e.val.1)
    let g := min D.cstar (18*D.shapeConstant)⁻¹
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal (Real.exp (-σ*g*(T.scale : ℝ)) / a^2) *
      (R 0 + R 1) := by
  exact physicalVacuumFirstChange_omitted_repeated_mass_of_rootedSize Q hT G cut S O r
    K hK hweight u W B hGram L M m a hm ha ha₁ hdet hlocal hmass e hσ

end TiltedIsing.Impl.RG.Packet3

