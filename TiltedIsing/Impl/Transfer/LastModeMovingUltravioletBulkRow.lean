-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedTranslation
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2

/-! # The moving bulk row on its joint lift and tuple carrier -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

variable {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
variable {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
variable {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- The moving first-step coefficient at a nonempty physical support is the
sum of its signed canonical tuple coefficients (Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem lastMode_movingSignedKernel_eq_tsum_global
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (S : Finset FieldOccurrence) (hne : S.Nonempty) (hS : FirstTreePhysicalSupport S) :
    movingFirstStepSignedKernel Q D L M r sites member S =
      ∑' i, movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S := by
  rw [movingFirstStepSignedKernel, ite_eq_left ⟨hne, hS⟩, ← tsum_mul_left]
  simp only [movingFirstStepSignedGlobalCoefficient, ite_eq_left hS]
  refine tsum_congr fun i => ?_
  unfold movingFirstStepSignedWindowCoefficient
  have him := firstTreeWindowLabels_image sites (firstTreeSupportWindowSize sites S) S
    (firstTreePhysicalSupport_subset_window sites S hS)
  have he := initialEndpoint_windowInteraction_coordinate sites
    (firstTreeSupportWindowSize sites S)
    (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) r
      (firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)) i)
    (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)
  rw [him] at he
  exact (mul_comm _ _).trans he.symm

/-- The signed contribution to a physical periodized row from one choice of
nonroot periods and one canonical planar input tuple (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def lastMode_movingBulkRowTerm
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (p : (Fin (n + 1) → rgPeriodLattice T.basis) × FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    ℂ :=
  let x : Fin (n + 2) → HexCoord :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, p.1))
  let v j := torusFirstStepImageOutputOccurrence (x j, q.1 j)
  (∏ j, torusFirstStepImageTwist T y n q.1 j (p.1 j)) *
    (initialEndpoint_orderingSign v *
      movingFirstStepSignedGlobalCoefficient Q L M D member r sites p.2 (Finset.univ.image v))

/-- Absolute convergence allows the actual moving physical bulk row to be
summed over the joint lift and input tuple carrier, with its boundary
characters and exterior signs intact. -/
theorem lastMode_movingPhysicalBulkRow_eq_tsum_of_summable
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (h : Summable fun p => ‖lastMode_movingBulkRowTerm Q L M D member r sites T y n q p‖) :
    torusFirstStepImagePhysicalBulkRow T y (movingFirstStepSignedKernel Q D L M r sites member) n q =
      ∑' p, lastMode_movingBulkRowTerm Q L M D member r sites T y n q p := by
  rw [h.of_norm.tsum_prod]
  unfold torusFirstStepImagePhysicalBulkRow finiteVolumeRelativePeriodization
  refine tsum_congr fun γ => ?_
  let x : Fin (n + 2) → HexCoord :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv (rgPeriodLattice T.basis) (Fin (n + 1)) (q.2, γ))
  let v j := torusFirstStepImageOutputOccurrence (x j, q.1 j)
  have hne : (Finset.univ.image v).Nonempty := ⟨v 0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
  have hphys : FirstTreePhysicalSupport (Finset.univ.image v) := by
    intro a ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    cases hj : q.1 j <;> simp [v, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence, hj]
  change (∏ j, torusFirstStepImageTwist T y n q.1 j (γ j)) *
      initialEndpoint_orderedSupport (movingFirstStepSignedKernel Q D L M r sites member) v =
    ∑' i, lastMode_movingBulkRowTerm Q L M D member r sites T y n q (γ, i)
  unfold initialEndpoint_orderedSupport
  have him : @Finset.image (Fin (n + 2)) FieldOccurrence
      (fun a b => LinearOrder.toDecidableEq a b) v Finset.univ = Finset.univ.image v := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [him, lastMode_movingSignedKernel_eq_tsum_global Q L M D member r sites _ hne hphys,
    ← tsum_mul_left, ← tsum_mul_left]
  rfl

/-- The large-pattern terms in the moving bulk row spend the reserved size
moment before any signed cancellation (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalBulkRow_split_of_sizeMoment
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (a c : ℝ) (hc : 0 ≤ c) :
    let value := lastMode_movingBulkRowTerm Q L M D member r sites T y n q
    let mass p := Real.exp (c * firstSourceTupleSize p.2) * ‖value p‖
    let large := torusFirstStepImageBulkLarge T a (n := n)
    let small p := if large p then 0 else value p
    let big p := if large p then value p else 0
    Summable mass →
      torusFirstStepImagePhysicalBulkRow T y (movingFirstStepSignedKernel Q D L M r sites member) n q =
        (∑' p, small p) + ∑' p, big p ∧
      (∑' p, ‖big p‖) ≤ Real.exp (-c * (a * (T.scale : ℝ))) * ∑' p, mass p := by
  intro value mass large small big h
  have hvalue : Summable (fun p => ‖value p‖) :=
    h.of_nonneg_of_le (fun _ => norm_nonneg _) fun p =>
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg hc (Nat.cast_nonneg _)))
  have hsmall : Summable (fun p => ‖small p‖) :=
    hvalue.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
      dsimp only [small]
      split <;> simp
  have hmajor := h.mul_left (Real.exp (-c * (a * (T.scale : ℝ))))
  have hbig p : ‖big p‖ ≤ Real.exp (-c * (a * (T.scale : ℝ))) * mass p := by
    dsimp only [big, mass]
    split_ifs with hp
    · rw [← mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
        linarith [mul_le_mul_of_nonneg_left
          (torusFirstStep_exceptionalBulk_size p.2 (a * (T.scale : ℝ)) hp) hc]))
    · rw [norm_zero]
      positivity
  have hb := hmajor.of_nonneg_of_le (fun p => norm_nonneg (big p)) hbig
  constructor
  · rw [lastMode_movingPhysicalBulkRow_eq_tsum_of_summable Q L M D member r sites T y n q hvalue,
      ← hsmall.of_norm.tsum_add hb.of_norm]
    refine tsum_congr fun p => ?_
    change value p = small p + big p
    dsimp only [small, big]
    split_ifs <;> simp
  · rw [← tsum_mul_left]
    exact hb.tsum_le_tsum hbig hmajor

end TiltedIsing.Impl.Transfer
