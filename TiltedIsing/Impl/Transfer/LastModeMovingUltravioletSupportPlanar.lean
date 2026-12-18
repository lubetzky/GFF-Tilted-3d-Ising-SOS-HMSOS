-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPinPlanar
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TiltedIsing.Impl.RG.InfraredTorusDistance
import Mathlib.Tactic

/-! # Summing the lifted planar comparison on a physical support -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- The signed principal reference is the sum of the lifted planar BBF
coordinates over the same physical period fibre. Absolute convergence
of the principal reference also gives convergence of the planar sum
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_supportReference_hasSum_planarAtPhysicalPin
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ A.tori)
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (D : TorusFirstStepCutoff) (hprofile : D.profile = firstParametersProfile)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.1 fast.toSmall.bStar)
    {ι : Type*} {C : FirstStepFamilyConstants} (bulk : FirstStepFamilyData ι C) (member : ι)
    (hw : bulk.weights = D.cutoff.weights) (hd : C.scale = D.cutoff.d.1)
    (hm : ∀ k, bulk.externalMultiplier member k = firstStepFamilyPeriodicExternal
      D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) k)
    (hf : ∀ x, bulk.covariance.kernel member x = dressedSourceFastSpatialMatrixElement fast z x)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (sites : ℕ ≃ HexCoord) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let patch v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (patch v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    ∀ (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n))))),
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    let q := firstTreeRoleCount role .fastBlack
    let k := firstTreeRoleCount role .external
    let rows (i : Fin q) := firstTreePatchEnum n (idx (firstTreeRoleBlackSlot role hbal i))
    let cols (j : Fin q) := firstTreePatchEnum n (idx (firstTreeRoleWhiteSlot role hbal j))
    let slot (j : Fin k) := label (firstTreeRoleExternalSlot role hbal j)
    ∀ (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + k))
      (S : Finset (ForestPair (Fin (r + 1)))) (h : ContractionHistory q S.toList.length)
      {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
      (U : Finset (Fin (2 * d))) (hU : U.card = k)
      (_ : Function.Injective out) (pin : Fin k),
    let enum : Fin k ≃ U :=
      (finCongr ((Fintype.card_coe U).trans hU).symm).trans (Fintype.equivFin U).symm
    let gT (j : Fin k) := (enum j).val
    let Γ := rgPeriodLattice T.basis
    let I := (Fin (r + 1) → Γ) × {δ : Fin k → Γ // δ pin = 0}
    let v (j : Fin k) : HexVertex := (infraredTorusImageEquiv Γ ((out (gT j)).1, 0), (out (gT j)).2)
    let b (z : I) (j : Fin k) : HexVertex := ((v j).1 + (z.2.val j).val, (v j).2)
    let dW (z : I) := firstTreeSupportWindowSize sites
      (Finset.univ.image (torusFirstStepImageOutputOccurrence ∘ b z))
    ∃ gW : ∀ z : I, Fin k → Fin (2 * dW z),
      (∀ z, Function.Injective (gW z)) ∧
      (∀ z j, firstTreeWindowOutput sites (dW z) (gW z j) = torusFirstStepImageOutputOccurrence (b z j)) ∧
    let ΦT := ∏ i, ((-1 : ℂ) ^ n i * firstTreeCanonicalWordPhase L M (p i)) *
      (((-1 : ℂ) ^ rgPlanarPatternSize (p i).1 * firstTreeCanonicalInputCoefficient Q D.cutoff.weights y (p i)) /
        (K i).det)
    let phase := ∏ j, torusFirstStepImageVertexPhase y (v j)
    let ΦP := ∏ i, firstTreeCanonicalWordPhase L M (p i) *
      (firstTreeCanonicalInputCoefficient Q D.cutoff.weights (fun _ => 1) (p i) /
        (selectedPatchMatrix (Sc i) D.cutoff.weights).det)
    let principal (u : I) :=
      let CT : Matrix (Fin q) (Fin q) ℂ := fun i j =>
        ∑ l, K (cols j).1 l (cols j).2 * lastMode_movingFastPairImage T fast z y
          ((Sc (cols j).1).black l + (u.1 (cols j).1).val)
          ((Sc (rows i).1).white (rows i).2 + (u.1 (rows i).1).val) 0
      let det := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex CT s h).det
      ∑ σ : Equiv.Perm (Fin k),
        ((a.wickSign * (contractionHistorySign h : ℂ)) *
          (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (gT (σ i)) 1))) *
          (contractionCovarianceProduct CT h *
            ∏ i, lastModeUltravioletLiftedExternalEntry K D y (1 / Real.sqrt D.cutoff.d.1)
              (Real.sqrt D.cutoff.d.1) (fun i => (Sc i).black) (fun i => (Sc i).white)
              (slot i) (v (σ i)).2 (v (σ i)).1 (u.1 (slot i).1.1) (u.2.val (σ i))) * det
    let planar (z : I) :=
      let Sz i := (Sc i).translate (z.1 i).val
      let CP := (firstStepFamilyPatchCovariance Sz bulk member).submatrix
        ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
      let e i := firstStepFamilyPatchConvolutionVector Sz bulk member 1
        (firstTreeWindowSite sites (dW z)) (slot i)
      let UW := Finset.univ.image (gW z)
      let coordT := (monomialBasis d).coord U
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (gT i) 1))
      let coordW := (monomialBasis (dW z)).coord UW
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (gW z i) 1))
      let twist := ∏ j, torusFirstStepImageBoundaryCharacter T y (v j).2 (z.2.val j)
      (twist * ΦP * (coordT * coordW)) * ∑ g, torusFirstStepBBFCoordinateSummand a CP e UW S h g
    Summable principal → HasSum planar ((phase * ΦT) * ∑' u, principal u) := by
  intro n Sc patch K label idx P role hbal q k rows cols slot a S h d out U hU hout pin
    enum gT Γ I v b dW
  have hgT : Function.Injective gT := Subtype.val_injective.comp enum.injective
  have hu : Finset.univ.image gT = U := by
    ext j
    constructor
    · rintro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact (enum i).property
    · intro hj
      obtain ⟨i, hi⟩ := enum.surjective ⟨j, hj⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  obtain ⟨gW, hgW, hW, heq⟩ :=
    lastMode_movingBBF_assignmentSum_principal_eq_planarAtPhysicalPin A T hT Q L M p hi hsmall
      D hprofile fast z bulk member hw hd hm hf y hy₀ hy₁ hy₂ sites P hbal a S h out gT
      (hout.comp hgT) pin
  rw [hu] at heq
  refine ⟨gW, hgW, hW, ?_⟩
  intro ΦT phase ΦP principal planar hsum
  refine (hsum.hasSum.mul_left (phase * ΦT)).congr_fun ?_
  intro u
  with_reducible exact (heq u).symm

end TiltedIsing.Impl.Transfer
