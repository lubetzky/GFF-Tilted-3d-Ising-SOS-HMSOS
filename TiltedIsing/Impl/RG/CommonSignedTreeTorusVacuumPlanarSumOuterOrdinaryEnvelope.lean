-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import TiltedIsing.Impl.RG.FirstTreesCanonicalUnmarked
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Exhaustion of the ordinary outer coefficients with an absolute budget -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge
open scoped ENNReal Topology

/-- The ordinary connected coefficient uses precisely the original
input tuples whose full patch supports are in the finite reflected window.
The scalar part is removed before using it as a vertex. -/
@[expose] noncomputable def vacuumPlanarOuterOrdinaryWindow
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι) (S : Finset FieldOccurrence) (window : Finset HexVertex) : ℂ :=
  if S.Nonempty then initialEndpoint_supportSign sites S *
    ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      if ∀ v, firstTreePatchSupport (firstTreeCanonicalInputData L M (i.2 v)).2.2 ⊆ window then
        firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S
      else 0
  else 0

/-- All finite restrictions of the original ordinary coefficient are
bounded by its sum of absolute tuple coefficients. The anchored
bound is inherited from the output-polynomial bound. -/
theorem vacuumPlanarOuterOrdinaryWindow_bounds_of_outputBounds
    [LinearOrder FieldOccurrence] {ι : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : ι) (a c : {x : ℝ // 0 < x}) (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L M K y (fun _ => 1) c.val
            (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a.val root) ≤ B) :
    let coeff := firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites
    let E (S : Finset FieldOccurrence) : ℂ := if S.Nonempty then (∑' i, ‖coeff i S‖ : ℝ) else 0
    anchoredKernelNorm E a c ≤ B ∧
      ∀ S, (∀ window, ‖vacuumPlanarOuterOrdinaryWindow Q K L M sites y S window‖ ≤ ‖E S‖) ∧
        Tendsto (vacuumPlanarOuterOrdinaryWindow Q K L M sites y S) atTop
          (𝓝 (movingFirstStepSignedKernel Q K L M 1 sites y S)) := by
  classical
  intro coeff E
  obtain ⟨habsolute, _, hcoeff⟩ := firstStepFamilySourceEffectiveKernel_bound_of_marked
    Q L M K y (fun _ => 1) sites a c B hB hbound
  have hE S : ‖E S‖ = if S.Nonempty then ∑' i, ‖coeff i S‖ else 0 := by
    unfold E
    split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
    · exact norm_zero
  constructor
  · unfold anchoredKernelNorm
    apply iSup_le
    intro root
    apply le_trans _ (habsolute root)
    rw [ENNReal.tsum_comm]
    apply ENNReal.tsum_le_tsum
    intro S
    by_cases hS : root ∈ S
    · have hne : S.Nonempty := ⟨root,hS⟩
      have hs := (hcoeff S hne).1
      let cost := c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S)
      have hcost : 0 ≤ cost := mul_nonneg (pow_nonneg c.property.le _) (Real.exp_nonneg _)
      simp only [hS, ite_true, hE, hne]
      simp_rw [mul_assoc, show c.val ^ S.card * Real.exp (a.val * anchoredTreeLength S) = cost from rfl]
      rw [← hs.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
        (fun i => mul_nonneg (norm_nonneg _) hcost) (hs.mul_right cost)]
    · simp [hS]
  · intro S
    by_cases hS : S.Nonempty
    · let fits (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (W : Finset HexVertex) :=
        ∀ v, firstTreePatchSupport (firstTreeCanonicalInputData L M (i.2 v)).2.2 ⊆ W
      let row (W : Finset HexVertex) i := if fits i W then coeff i S else 0
      have hnorm (W : Finset HexVertex) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
          ‖row W i‖ ≤ ‖coeff i S‖ := by
        unfold row
        split <;> simp
      have hs := (hcoeff S hS).1
      constructor
      · intro W
        have hsW := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (hnorm W)
        rw [hE, ite_eq_left hS, vacuumPlanarOuterOrdinaryWindow, ite_eq_left hS, norm_mul]
        have hsign : ‖initialEndpoint_supportSign sites S‖ = 1 :=
          by
            have hinj : Function.Injective (initialEndpoint_windowTuple sites
                (firstTreeSupportWindowSize sites S)
                (firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S)) :=
              (firstTreeWindowOutput_injective sites _).comp (Finset.orderEmbOfFin _ rfl).injective
            obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
            unfold initialEndpoint_supportSign
            rw [hσ]
            rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
        rw [hsign, one_mul]
        exact (norm_tsum_le_tsum_norm hsW).trans (hsW.tsum_le_tsum (hnorm W) hs)
      · have hrow (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
            Tendsto (fun W => row W i) atTop (𝓝 (coeff i S)) := by
          let W₀ := Finset.univ.biUnion
            (fun v => firstTreePatchSupport (firstTreeCanonicalInputData L M (i.2 v)).2.2)
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop W₀] with W hW
          exact (ite_eq_left (show fits i W from fun v x hx =>
            hW (Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ _,hx⟩))).symm
        have ht := tendsto_tsum_of_dominated_convergence hs hrow (Eventually.of_forall hnorm)
        have hlim : movingFirstStepSignedKernel Q K L M 1 sites y S =
            initialEndpoint_supportSign sites S * ∑' i, coeff i S := by
          by_cases hp : FirstTreePhysicalSupport S
          · simp only [movingFirstStepSignedKernel, hS, hp, and_self, ite_true, coeff,
              firstStepFamilySourceGlobalCoefficient, firstStepFamilySourceWindowCoefficient]
          · simp [movingFirstStepSignedKernel, hp, coeff, firstStepFamilySourceGlobalCoefficient]
        have hwin : vacuumPlanarOuterOrdinaryWindow Q K L M sites y S =
            fun W => initialEndpoint_supportSign sites S * ∑' i, row W i := by
          funext W
          simp only [vacuumPlanarOuterOrdinaryWindow, hS, ite_true, row, fits, coeff]
        rw [hlim, hwin]
        exact ht.const_mul (initialEndpoint_supportSign sites S)
    · have hwin : vacuumPlanarOuterOrdinaryWindow Q K L M sites y S = fun _ => 0 := by
        funext W
        simp only [vacuumPlanarOuterOrdinaryWindow, hS, ite_false]
      simp only [hE, hwin, hS, ite_false, norm_zero, le_refl, implies_true, true_and,
        movingFirstStepSignedKernel, false_and, tendsto_const_nhds]

end TiltedIsing.Impl.RG.Packet3

