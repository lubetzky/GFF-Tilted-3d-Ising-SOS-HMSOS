-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalSignedMass
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedSupport
import TiltedIsing.Impl.RG.TorusFirstStepImageWindowChart
import Mathlib.Tactic

/-! # Exact ultraviolet comparison on canonical histories with empty residual block -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- On an empty residual block, every positive-degree canonical torus
coordinate equals its signed principal reference. The reference uses the
same physical support and pin as the numerical estimate for nonempty
residual blocks (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingCanonicalForest_signedCoordinate_eq_of_emptyResidual
    (F : DressedDispersionSourceFastFamily) (T : RGTorusShape)
    {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p i).1 : Set HexVertex))
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) :
    let n i := (firstTreeCanonicalInputData L M (p i)).1
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    ∀ {q : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length), q - S.toList.length = 0 →
    let ST i := torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (Z : Fin (m + 1) → rgPeriodLattice T.basis)
        (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          ((patch (columns j).1).black l + (Z (columns j).1).val)
          ((patch (rows i).1).white (rows i).2 + (Z (rows i).1).val) γ
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    ∀ {e d : ℕ} (l : Fin (e + 1) → FirstTreePatchLabel n)
      (occ : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + (e + 1)))
      (_ : ∀ i, (rows i).1 = occ.blackVertex i) (_ : ∀ j, (columns j).1 = occ.whiteVertex j)
      (_ : ContractionHistoryCompatible S.toList occ.blackVertex occ.whiteVertex h)
      (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
      (_ : Function.Injective out),
    ∀ (cB cW : ℝ),
      let Γ := rgPeriodLattice T.basis
      let b v j := (patch v).black j
      let w v j := (patch v).white j
      let planarDet X := ∫ s in cube, (wickResidualMatrix S occ.blackVertex occ.whiteVertex X s h).det
      let support := {U : Finset (Fin (2 * d)) // U.card = e + 1}
      let enum (U : support) : Fin (e + 1) ≃ U.val :=
        (finCongr ((Fintype.card_coe U.val).trans U.property).symm).trans (Fintype.equivFin U.val).symm
      let v (U : support) (i : Fin (e + 1)) := (enum U i).val
      ∀ (pin : Fin (e + 1)),
      let I (j : Fin (e + 1)) := (Fin (m + 1) → Γ) × {δ : Fin (e + 1) → Γ // δ j = 0}
      let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
      let exterior := torusFirstTreesTransformExternal K
        (torusFirstTreesPhysicalExternalVector ST cut y cB cW out)
      let actual (U : Finset (Fin (2 * d))) :=
        ∑ label, torusFirstStepBBFCoordinateSummand occ C (exterior ∘ l) U S h label
      let principal (U : support) (p : I pin) :=
        ∑ σ : Equiv.Perm (Fin (e + 1)),
          ((occ.wickSign * (contractionHistorySign h : ℂ)) *
            (monomialBasis d).coord U.val (ExteriorAlgebra.ιMulti ℂ (e + 1)
              (fun i => Pi.single (v U (σ i)) 1))) *
            (contractionCovarianceProduct (entry p.1 0) h *
              ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K cut y cB cW b w (l i) (out (v U (σ i))).2
                (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i))) * planarDet (entry p.1 0)
      let reference (U : Finset (Fin (2 * d))) :=
        if hU : U.card = e + 1 then ∑' p, principal ⟨U, hU⟩ p else 0
      (∀ U, Summable (principal U)) ∧ ∀ U, actual U = reference U := by
  intro n patch q rows columns S hS h hEmpty ST K C entry cube e d l occ hr hc hcompat out hout
    cB cW Γ b w planarDet support enum vOut pin I x exterior actual principal reference
  have hvOut (U : support) : Function.Injective (vOut U) :=
    Subtype.val_injective.comp (enum U).injective
  have hU (U : support) : Finset.univ.image (vOut U) = U.val := by
    ext j
    constructor
    · rintro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact (enum U i).property
    · intro hj
      obtain ⟨i, hi⟩ := (enum U).surjective ⟨j, hj⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  have hsigned := lastMode_movingBBF_diameterWeightedCoordinate_le_fullChart ST K F z cut y
    cB cW b w (fun _ _ => rfl) (fun _ _ => rfl) rows columns occ hr hc S hS h hcompat out hout
    l 0 le_rfl vOut hvOut hU pin (Or.inr hEmpty)
  refine ⟨hsigned.1, fun U => ?_⟩
  by_cases hcard : U.card = e + 1
  · rw [show reference U = ∑' p, principal ⟨U, hcard⟩ p from dite_eq_left hcard]
    exact hsigned.2.2 hEmpty ⟨U, hcard⟩
  · have hzero : reference U = 0 := dite_eq_right hcard
    rw [hzero]
    have herr := lastMode_movingBBFHistory_weightedError_eq_supportSum occ C (exterior ∘ l) S h
      reference (fun V => if V = U then 1 else 0) (fun V hV => dite_eq_right hV)
    change (∑ V, (if V = U then (1 : ℝ) else 0) * ‖actual V - reference V‖) =
      ∑ V : support, (if V.val = U then (1 : ℝ) else 0) * ‖actual V.val - reference V.val‖ at herr
    have hs : ∀ V : support, V.val ≠ U := fun V he => hcard (he ▸ V.property)
    have hnorm : ‖actual U‖ = 0 := by
      simpa [ite_mul, hs, hzero] using herr
    exact norm_eq_zero.mp hnorm

end TiltedIsing.Impl.Transfer
