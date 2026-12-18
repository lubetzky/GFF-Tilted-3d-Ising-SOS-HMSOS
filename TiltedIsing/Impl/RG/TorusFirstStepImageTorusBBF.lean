-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
public import TiltedIsing.Impl.RG.TorusFirstTreesSelectedSupportBound
import TiltedIsing.Impl.RG.FirstTreesVertexWeights

/-! # Signed BBF expansion of the actual torus tuples -/

public section

open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- Selected-patch BBF sum of one torus tuple, before dividing by its
logarithmic multiplicity or applying the output-order sign. -/
@[expose] noncomputable def torusFirstStepTorusPatchBBFSum
    {T : RGTorusShape} {E : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → TorusFirstTreesInput T E) (base : TorusFirstTreesInput T E → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2 * d)))
    (ch : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (phase : Fin (r + 1) → ℂ) : ℂ :=
    let P := torusFirstTreesInputPattern ∘ p
    let n v := (ch v).n
    let S v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (P v)
      (ch v).selected (ch v).black_range (ch v).white_range
    let K v := (ch v).patchMatrix D.cutoff.weights y
    let e := torusFirstTreesPhysicalExternalVector S D y (c / Real.sqrt D.cutoff.d.1)
      (c * Real.sqrt D.cutoff.d.1) out
    let V := torusFirstTreesTransformExternal K e
    let C := torusFirstTreesSelectedCovariance K (torusFirstTreesPhysicalPatchCovariance S D.cutoff y)
    let coefficient v := base (p v) * torusFirstTreesInputSourceFactor A (p v)
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    (∏ v, phase v * (coefficient v / (K v).det)) *
      torusFirstStepBBFCoordinateSum C (firstTreeInputWordFamily words)
        (fun j => (label j).2) idx idx (V ∘ label) U

/-- Exact signed torus expansion with the actual selected covariance and
external vectors. This uses the same balanced choices, contraction
histories and exterior label assignments as the planar patch sum. -/
theorem torusFirstStep_torusActualSiteTuple_eq_bbfSum_of_patchDet
    {T : RGTorusShape} {E : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → TorusFirstTreesInput T E) (base : TorusFirstTreesInput T E → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2 * d)))
    (ch : ∀ v, TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v))) :
    let P := torusFirstTreesInputPattern ∘ p
    let n v := (ch v).n
    let S v := torusEntropyPatches_quotientPatchSupport T (ch v).a (ch v).b (P v)
      (ch v).selected (ch v).black_range (ch v).white_range
    let K v := (ch v).patchMatrix D.cutoff.weights y
    let e := torusFirstTreesPhysicalExternalVector S D y (c / Real.sqrt D.cutoff.d.1)
      (c * Real.sqrt D.cutoff.d.1) out
    let V := torusFirstTreesTransformExternal K e
    let C := torusFirstTreesSelectedCovariance K (torusFirstTreesPhysicalPatchCovariance S D.cutoff y)
    let coefficient v := base (p v) * torusFirstTreesInputSourceFactor A (p v)
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    (∀ v, coefficient v ≠ 0 → (K v).det ≠ 0) →
    ∃ phase : Fin (r + 1) → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      torusFirstTreesActualSiteTupleCoefficient D y c out p base A U =
        torusFirstStepTorusPatchBBFSum D y c out p base A U ch phase := by
  intro P n S K e V C coefficient words label idx hdet
  obtain ⟨phase, hphase, he⟩ :=
    torusFirstStep_physicalSiteCumulant_eq_phase_smul D y (c / Real.sqrt D.cutoff.d.1)
      (c * Real.sqrt D.cutoff.d.1) out P ch coefficient
  refine ⟨phase, hphase, ?_⟩
  unfold torusFirstTreesActualSiteTupleCoefficient
  change (monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
    (fun v => torusFirstTreesPhysicalSiteInput D y (c / Real.sqrt D.cutoff.d.1)
      (c * Real.sqrt D.cutoff.d.1) out (P v) (coefficient v))) = _
  rw [he, map_smul, smul_eq_mul]
  change (∏ v, phase v) * (monomialBasis d).coord U (gaussianCovarianceJointCumulant
    (torusFirstTreesPhysicalPatchCovariance S D.cutoff y)
    (fun v => coefficient v • firstTreePatchFullInput e v)) = _
  rw [torusFirstTrees_connectedCumulant_selectedColumns K _ coefficient e hdet]
  change (∏ v, phase v) * (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
    (fun v => (coefficient v / (K v).det) • firstTreePatchFullInput V v)) = _
  rw [← firstTreePatchFullInput_insertion V,
    torusFirstStep_cumulantCoordinate_eq_bbfSum _ _ _ _ _ _ _ _
      (firstTreeInputWordFamily_even _ (firstTreePatchWord_even n))]
  unfold torusFirstStepTorusPatchBBFSum
  simp only [Finset.prod_mul_distrib, mul_assoc]
  rfl

/-- The actual torus log row expands on the torus input tuples with
their selected-patch signed BBF coefficients. The exterior row sign,
local gauge and single factorial are included once. -/
theorem torusFirstStep_imageTorusRow_eq_bbfSum_of_patchDet
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (chart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((chart P).patchMatrix D.cutoff.weights y).det ≠ 0) :
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T E)
    let out := torusFirstStepImageSiteEquiv T
    let base (p : TorusFirstTreesInput T E) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar F β ξ hT D.cutoff.weights y p
    let X (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput D y
      (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1)
      out (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor 0 p)
    let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let terms := firstSourceOrdinaryLogCoefficient f
    let x := Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2
    let v := fun i => torusFirstStepImageSiteIndex T (x i) (q.1 i)
    let U := Finset.univ.image v
    let B := monomialBasis (torusFirstStepSiteCount T)
    let sign := B.coord U (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1))
    let gauge := ∏ i, torusFirstStepLocalGauge y
      (infraredTorusImageEquiv (rgPeriodLattice T.basis) (x i, 0), q.1 i)
    let term (p : I) :=
      torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base 0 U /
        ((p.1 + 1).factorial : ℂ)
    Summable (fun p => ‖term p‖) →
    ∃ phase : (p : I) → Fin (p.1 + 1) → ℂ, (∀ p j, ‖phase p j‖ = 1) ∧
      HasSum (fun p : I => gauge * sign *
        (torusFirstStepTorusPatchBBFSum D y 1 out p.2 base 0 U
          (fun j => chart (torusFirstTreesInputPattern (p.2 j))) (phase p) /
            ((p.1 + 1).factorial : ℂ))) (torusFirstStepImageTorusRow T y terms n q) := by
  intro E I out base X C f terms x v U B sign gauge term hs
  have he (p : I) := torusFirstStep_torusActualSiteTuple_eq_bbfSum_of_patchDet D y 1 out
    p.2 base 0 U (fun j => chart (torusFirstTreesInputPattern (p.2 j)))
    (fun j _ => hdet (torusFirstTreesInputPattern (p.2 j)))
  choose phase hphase hterm using he
  refine ⟨phase, hphase, ?_⟩
  have H := torusFirstStep_imageTorusRow_eq_actualSiteTupleSeries β ξ hT D y n q hs
  refine H.congr_fun fun p => ?_
  change _ = gauge * sign * term p
  unfold term
  rw [hterm p]

end TiltedIsing.Impl.RG
