-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRowMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarReserve
import TiltedIsing.Impl.RG.MovingFirstIntegrationGlobalMarked
import Mathlib.Tactic

/-! # The large-pattern tail of the actual moving physical bulk row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal

variable {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
variable {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
variable {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
variable {ι : Type*} {C : FirstStepFamilyConstants}

private theorem signedGlobal_norm_eq
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
    ‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖ =
      ‖firstStepFamilySourceGlobalCoefficient Q L M D member (fun _ => 1) r sites i S‖ := by
  by_cases hS : FirstTreePhysicalSupport S
  · let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    let Y := firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) r
      (firstTreeWindowSite sites d) i
    have him := firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S hS)
    have he := initialEndpoint_windowInteraction_coordinate sites d Y U
    rw [him] at he
    have hsign : ‖initialEndpoint_orderingSign (initialEndpoint_windowTuple sites d U)‖ = 1 := by
      obtain ⟨s, hs⟩ := initialEndpoint_orderingSign_isSign (initialEndpoint_windowTuple sites d U)
        ((firstTreeWindowOutput_injective sites d).comp (U.orderEmbOfFin rfl).injective)
      rw [hs, firstTree_unitSign_norm]
    rw [movingFirstStepSignedGlobalCoefficient, ite_eq_left hS, firstStepFamilySourceGlobalCoefficient,
      ite_eq_left hS]
    change ‖initialEndpoint_exteriorBasis.repr (ExteriorAlgebra.map
      (initialEndpoint_windowGeneratorMap sites d) Y) S‖ = ‖(monomialBasis d).coord U Y‖
    rw [he, norm_mul, hsign, mul_one, Module.Basis.coord_apply]
  · simp [movingFirstStepSignedGlobalCoefficient, firstStepFamilySourceGlobalCoefficient, hS]

/-- The reserved finite-window estimate transfers to signed planar
coefficients on their whole support carrier, retaining the spatial
weight as well as the input size reserve. -/
theorem lastMode_movingSignedGlobal_rootedSpatialReserve_le_of_windows
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (a c : ℝ) (δ : ℝ≥0∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ENNReal.ofReal (Real.exp (c * firstSourceTupleSize i)) *
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) r
              (firstTreeWindowSite sites n) i)
            (firstTreeWindowOutput sites n) a root) ≤ δ)
    (x : FieldOccurrence) :
    (∑' S : Finset FieldOccurrence, if x ∈ S then
      ∑' i, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize i) *
        (‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖ *
          Real.exp (a * anchoredTreeLength S))) else 0) ≤ δ := by
  simp_rw [signedGlobal_norm_eq]
  by_cases hx : x.1 = 0 ∨ x.1 = 1
  · apply ENNReal.summable.tsum_le_of_sum_le
    intro F
    let n := firstTreeSupportWindowSize sites (insert x (F.biUnion id))
    have hwindow (S : Finset FieldOccurrence) (hS : S ⊆ insert x (F.biUnion id))
        (hp : FirstTreePhysicalSupport S) : S ⊆ firstTreeWindowSupport sites n := by
      intro y hy
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (firstTreePhysicalSupport_subset_window sites S hp hy)
      have hle : firstTreeSupportWindowSize sites S ≤ n := Finset.sup_mono hS
      exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hle) j, by simp,
        (firstTreeWindowOutput_extend sites hle j).trans hj⟩
    have hsingle : ({x} : Finset FieldOccurrence) ⊆ insert x (F.biUnion id) := by simp
    obtain ⟨root, _, hroot⟩ := Finset.mem_image.mp
      (hwindow {x} hsingle (fun y hy => by simpa only [Finset.mem_singleton.mp hy] using hx)
        (Finset.mem_singleton_self x))
    let cost i (S : Finset FieldOccurrence) := if x ∈ S then
      ENNReal.ofReal (Real.exp (c * firstSourceTupleSize i)) *
        ENNReal.ofReal (‖firstStepFamilySourceGlobalCoefficient Q L M D member (fun _ => 1) r sites i S‖ *
          Real.exp (a * anchoredTreeLength S)) else 0
    calc
      _ ≤ ∑ S ∈ F, ∑' i, cost i S := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS : x ∈ S
        · simp only [cost, hS, ite_true]
          apply ENNReal.tsum_le_tsum
          intro i
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        · simp [cost, hS]
      _ = ∑' i, ∑ S ∈ F, cost i S := (Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)).symm
      _ ≤ δ := by
        refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) (hbound n root)
        rw [show (∑ S ∈ F, cost i S) = ENNReal.ofReal (Real.exp (c * firstSourceTupleSize i)) *
            (∑ S ∈ F, if firstTreeWindowOutput sites n root ∈ S then ENNReal.ofReal
              (‖firstStepFamilySourceGlobalCoefficient Q L M D member (fun _ => 1) r sites i S‖ *
                Real.exp (a * anchoredTreeLength S)) else 0) by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          rw [hroot]
          by_cases hm : x ∈ S <;> simp [cost, hm]]
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply firstStepFamilySourceGlobalCoefficient_finite_marked_le
        intro S hS hp
        exact hwindow S (fun y hy => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S, hS, hy⟩)) hp
  · have hz (S : Finset FieldOccurrence) : (if x ∈ S then
          ∑' i, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize i) *
            (‖firstStepFamilySourceGlobalCoefficient Q L M D member (fun _ => 1) r sites i S‖ *
              Real.exp (a * anchoredTreeLength S))) else 0) = 0 := by
      by_cases hS : x ∈ S
      · have hp : ¬ FirstTreePhysicalSupport S := fun h => hx (h x hS)
        simp [hS, firstStepFamilySourceGlobalCoefficient, hp]
      · simp [hS]
    simp only [hz, tsum_zero]
    exact bot_le

/-- The reserved finite-window estimate transfers to signed planar
coefficients on their whole support carrier. -/
theorem lastMode_movingSignedGlobal_rootedReserve_le_of_windows
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (a c : ℝ) (ha : 0 ≤ a) (δ : ℝ≥0∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        ENNReal.ofReal (Real.exp (c * firstSourceTupleSize i)) *
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) r
              (firstTreeWindowSite sites n) i)
            (firstTreeWindowOutput sites n) a root) ≤ δ)
    (x : FieldOccurrence) :
    (∑' S : Finset FieldOccurrence, if x ∈ S then
      ∑' i, ENNReal.ofReal (Real.exp (c * firstSourceTupleSize i) *
        ‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖) else 0) ≤ δ := by
  refine le_trans ?_ (lastMode_movingSignedGlobal_rootedSpatialReserve_le_of_windows
    Q L M D member r sites a c δ hbound x)
  apply ENNReal.tsum_le_tsum
  intro S
  by_cases hS : x ∈ S
  · simp only [ite_eq_left hS]
    apply ENNReal.tsum_le_tsum
    intro i
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    apply le_mul_of_one_le_right (norm_nonneg _)
    apply Real.one_le_exp
    apply mul_nonneg ha
    obtain ⟨T, _, hT, _⟩ := anchoredTreeLength_attains_minimum S ⟨x, hS⟩
    rw [hT, supportTreeCost]
    apply Finset.sum_nonneg
    intro edge _
    induction edge using Sym2.inductionOn with
    | hf v w => exact Real.sqrt_nonneg _
  · simp only [ite_eq_right hS, le_refl]

end TiltedIsing.Impl.Transfer
