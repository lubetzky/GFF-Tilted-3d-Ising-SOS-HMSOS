-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiProof
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferCoupling
public import TiltedIsing.Impl.Ergodic.CorrectionField

import Mathlib.Tactic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Common-lift finite-dimensional height transfer

The stationary displacement correction is handled through the ergodic correction lemma. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology ProbabilityTheory
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open scoped ContDiff ENNReal NNReal

noncomputable section

/-- The displacement shift is a measurable equivalence, with inverse shift by the opposite
translation. -/
noncomputable def hmsosDisplacementShiftEquiv (z : ℤ × ℤ) :
    MeasurableEquiv (ℤ × ℤ → ℤ) (ℤ × ℤ → ℤ) where
  toFun := hmsosDisplacementShift z
  invFun := hmsosDisplacementShift (-z)
  left_inv R := by
    funext x
    change R ((x + -z) + z) = R x
    congr 1
    ext <;> simp [add_assoc]
  right_inv R := by
    funext x
    change R ((x + z) + -z) = R x
    congr 1
    ext <;> simp [add_assoc, add_comm]
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro x
    exact measurable_pi_apply (x + z)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro x
    exact measurable_pi_apply (x - z)

/-- Pointwise composition law for displacement shifts. -/
theorem hmsosDisplacementShift_add_pointwise (x y : ℤ × ℤ)
    (R : ℤ × ℤ → ℤ) :
    hmsosDisplacementShift x (hmsosDisplacementShift y R) =
      hmsosDisplacementShift (x + y) R := by
  funext z
  simp [hmsosDisplacementShift, add_assoc]

/-- Almost invariance under the two generators implies almost invariance under every lattice
shift, for a measure-preserving displacement action. -/
theorem hmsosDisplacementSet_preimage_ae_eq_of_generators
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (E : Set (ℤ × ℤ → ℤ))
    (h₁ : (hmsosDisplacementShift (1, 0) ⁻¹' E) =ᵐ[ν] E)
    (h₂ : (hmsosDisplacementShift (0, 1) ⁻¹' E) =ᵐ[ν] E)
    (k : ℤ × ℤ) :
    (hmsosDisplacementShift k ⁻¹' E) =ᵐ[ν] E := by
  have hp₁i := (hstat.1 (-((1, 0) : ℤ × ℤ))).quasiMeasurePreserving
  have hp₂i := (hstat.1 (-((0, 1) : ℤ × ℤ))).quasiMeasurePreserving
  have h₁neg :
      (hmsosDisplacementShift (-((1, 0) : ℤ × ℤ)) ⁻¹' E) =ᵐ[ν] E := by
    have h := hp₁i.preimage_ae_eq h₁
    have hcomp :
        (hmsosDisplacementShift (-((1, 0) : ℤ × ℤ)) ⁻¹'
          (hmsosDisplacementShift (1, 0) ⁻¹' E)) = E := by
      ext R
      simp only [Set.mem_preimage]
      change hmsosDisplacementShift (1, 0)
        (hmsosDisplacementShift (-((1, 0) : ℤ × ℤ)) R) ∈ E ↔ R ∈ E
      rw [hmsosDisplacementShift_add_pointwise]
      have hz : (1, 0) + -((1, 0) : ℤ × ℤ) = (0, 0) := by ext <;> simp
      rw [hz]
      have hzero : hmsosDisplacementShift (0, 0) R = R := by
        funext x
        change R (x + (0, 0)) = R x
        congr 1
        ext <;> simp
      rw [hzero]
    rw [hcomp] at h
    exact h.symm
  have h₂neg :
      (hmsosDisplacementShift (-((0, 1) : ℤ × ℤ)) ⁻¹' E) =ᵐ[ν] E := by
    have h := hp₂i.preimage_ae_eq h₂
    have hcomp :
        (hmsosDisplacementShift (-((0, 1) : ℤ × ℤ)) ⁻¹'
          (hmsosDisplacementShift (0, 1) ⁻¹' E)) = E := by
      ext R
      simp only [Set.mem_preimage]
      change hmsosDisplacementShift (0, 1)
        (hmsosDisplacementShift (-((0, 1) : ℤ × ℤ)) R) ∈ E ↔ R ∈ E
      rw [hmsosDisplacementShift_add_pointwise]
      have hz : (0, 1) + -((0, 1) : ℤ × ℤ) = (0, 0) := by ext <;> simp
      rw [hz]
      have hzero : hmsosDisplacementShift (0, 0) R = R := by
        funext x
        change R (x + (0, 0)) = R x
        congr 1
        ext <;> simp
      rw [hzero]
    rw [hcomp] at h
    exact h.symm
  have haxis₁ (n : ℤ) :
      (hmsosDisplacementShift (n, 0) ⁻¹' E) =ᵐ[ν] E := by
    induction n using Int.induction_on with
    | zero =>
        have hz : hmsosDisplacementShift (0, 0) = id := by
          funext R
          funext x
          change R (x + (0, 0)) = R x
          congr 1
          ext <;> simp
        rw [hz]
        rfl
    | succ n ih =>
        have hcomp : hmsosDisplacementShift (n + 1, 0) =
            hmsosDisplacementShift (1, 0) ∘ hmsosDisplacementShift (n, 0) := by
          funext R
          simpa [add_comm] using
            (hmsosDisplacementShift_add_pointwise (1, 0) (n, 0) R).symm
        rw [hcomp, Set.preimage_comp]
        calc
          (hmsosDisplacementShift (n, 0) ⁻¹'
              (hmsosDisplacementShift (1, 0) ⁻¹' E)) =ᵐ[ν]
              hmsosDisplacementShift (n, 0) ⁻¹' E := by
                exact (hstat.1 (n, 0)).quasiMeasurePreserving.preimage_ae_eq h₁
          _ =ᵐ[ν] E := ih
    | pred n ih =>
        have hcomp : hmsosDisplacementShift (-(n + 1), 0) =
            hmsosDisplacementShift (-(n : ℤ), 0) ∘
              hmsosDisplacementShift (-1, 0) := by
          funext R
          have h := hmsosDisplacementShift_add_pointwise (-(n : ℤ), 0) (-1, 0) R
          convert h.symm using 1 <;> congr 2 <;> ring
        rw [show -(n + 1 : ℤ) = -(n : ℤ) - 1 by ring] at hcomp
        rw [hcomp, Set.preimage_comp]
        calc
          (hmsosDisplacementShift (-1, 0) ⁻¹'
              (hmsosDisplacementShift (-(n : ℤ), 0) ⁻¹' E)) =ᵐ[ν]
              hmsosDisplacementShift (-1, 0) ⁻¹' E := by
                exact (hstat.1 (-1, 0)).quasiMeasurePreserving.preimage_ae_eq ih
          _ =ᵐ[ν] E := h₁neg
  have haxis₂ (n : ℤ) :
      (hmsosDisplacementShift (0, n) ⁻¹' E) =ᵐ[ν] E := by
    induction n using Int.induction_on with
    | zero =>
        have hz : hmsosDisplacementShift (0, 0) = id := by
          funext R
          funext x
          change R (x + (0, 0)) = R x
          congr 1
          ext <;> simp
        rw [hz]
        rfl
    | succ n ih =>
        have hcomp : hmsosDisplacementShift (0, n + 1) =
            hmsosDisplacementShift (0, 1) ∘ hmsosDisplacementShift (0, n) := by
          funext R
          simpa [add_comm] using
            (hmsosDisplacementShift_add_pointwise (0, 1) (0, n) R).symm
        rw [hcomp, Set.preimage_comp]
        calc
          (hmsosDisplacementShift (0, n) ⁻¹'
              (hmsosDisplacementShift (0, 1) ⁻¹' E)) =ᵐ[ν]
              hmsosDisplacementShift (0, n) ⁻¹' E := by
                exact (hstat.1 (0, n)).quasiMeasurePreserving.preimage_ae_eq h₂
          _ =ᵐ[ν] E := ih
    | pred n ih =>
        have hcomp : hmsosDisplacementShift (0, -(n + 1)) =
            hmsosDisplacementShift (0, -(n : ℤ)) ∘
              hmsosDisplacementShift (0, -1) := by
          funext R
          have h := hmsosDisplacementShift_add_pointwise (0, -(n : ℤ)) (0, -1) R
          convert h.symm using 1 <;> congr 2 <;> ring
        rw [show -(n + 1 : ℤ) = -(n : ℤ) - 1 by ring] at hcomp
        rw [hcomp, Set.preimage_comp]
        calc
          (hmsosDisplacementShift (0, -1) ⁻¹'
              (hmsosDisplacementShift (0, -(n : ℤ)) ⁻¹' E)) =ᵐ[ν]
              hmsosDisplacementShift (0, -1) ⁻¹' E := by
                exact (hstat.1 (0, -1)).quasiMeasurePreserving.preimage_ae_eq ih
          _ =ᵐ[ν] E := h₂neg
  rcases k with ⟨a, b⟩
  have hcomp : hmsosDisplacementShift (a, b) =
      hmsosDisplacementShift (a, 0) ∘ hmsosDisplacementShift (0, b) := by
    funext R
    simpa using (hmsosDisplacementShift_add_pointwise (a, 0) (0, b) R).symm
  rw [hcomp, Set.preimage_comp]
  calc
    (hmsosDisplacementShift (0, b) ⁻¹'
        (hmsosDisplacementShift (a, 0) ⁻¹' E)) =ᵐ[ν]
        hmsosDisplacementShift (0, b) ⁻¹' E := by
          exact (hstat.1 (0, b)).quasiMeasurePreserving.preimage_ae_eq (haxis₁ a)
    _ =ᵐ[ν] E := haxis₂ b

/-- A stationary ergodic displacement law supplies the Koopman action used by the ergodic
correction theorem. Almost invariant sets are saturated over the countable lattice action before
the strict-invariance formulation of the input is applied. -/
noncomputable def hmsosStationaryDisplacementCorrectionAction
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν) :
    TiltedIsing.Impl.ErgodicCorrectionFieldAction (ℤ × ℤ → ℤ) ν := by
  classical
  refine {
    shift := hmsosDisplacementShiftEquiv
    shift_zero := by
      apply MeasurableEquiv.ext
      funext R
      funext x
      change R (x + (0, 0)) = R x
      congr 1
      ext <;> simp
    shift_add := by
      intro x y
      apply MeasurableEquiv.ext
      funext R
      exact (hmsosDisplacementShift_add_pointwise x y R).symm
    measurePreserving := ?_
    ergodic := ?_ }
  · intro z
    change MeasurePreserving (hmsosDisplacementShift z) ν ν
    exact hstat.1 z
  · intro E hE hi₁ hi₂
    let E₀ : Set (ℤ × ℤ → ℤ) :=
      {R | ∀ k : ℤ × ℤ, hmsosDisplacementShift k R ∈ E}
    have hE₀meas : MeasurableSet E₀ := by
      have hrepr : E₀ = ⋂ k : ℤ × ℤ, hmsosDisplacementShift k ⁻¹' E := by
        ext R
        simp [E₀]
      rw [hrepr]
      exact MeasurableSet.iInter fun k =>
        (hmsosDisplacementShiftEquiv k).measurable hE
    have hall (k : ℤ × ℤ) : hmsosDisplacementShift k ⁻¹' E =ᵐ[ν] E :=
      hmsosDisplacementSet_preimage_ae_eq_of_generators hstat E hi₁ hi₂ k
    have hE₀ae : E₀ =ᵐ[ν] E := by
      have hmem : ∀ᵐ R ∂ν,
          ∀ k : ℤ × ℤ, (hmsosDisplacementShift k R ∈ E ↔ R ∈ E) := by
        rw [ae_all_iff]
        intro k
        filter_upwards [hall k] with R hR
        exact Iff.of_eq hR
      filter_upwards [hmem] with R hR
      apply propext
      change (∀ k, hmsosDisplacementShift k R ∈ E) ↔ R ∈ E
      constructor
      · intro hR₀
        exact (hR (0, 0)).1 (hR₀ (0, 0))
      · intro hRmem k
        exact (hR k).2 hRmem
    have hE₀inv (k : ℤ × ℤ) : hmsosDisplacementShift k ⁻¹' E₀ = E₀ := by
      ext R
      change (∀ z, hmsosDisplacementShift z
        (hmsosDisplacementShift k R) ∈ E) ↔
        (∀ z, hmsosDisplacementShift z R ∈ E)
      constructor
      · intro hR z
        have hz := hR (z - k)
        have hadd := hmsosDisplacementShift_add_pointwise (z - k) k R
        have harith : (z - k) + k = z := by ext <;> simp
        rw [hadd, harith] at hz
        exact hz
      · intro hR z
        have hz := hR (z + k)
        have hadd := hmsosDisplacementShift_add_pointwise z k R
        rw [hadd]
        exact hz
    rcases hstat.2 E₀ hE₀meas hE₀inv with hzero | hfull
    · left
      have hmeasure : ν E₀ = ν E := measure_congr hE₀ae
      rwa [hmeasure] at hzero
    · right
      have hcompl : E₀ᶜ =ᵐ[ν] Eᶜ := hE₀ae.compl
      have hmeasure : ν E₀ᶜ = ν Eᶜ := measure_congr hcompl
      rwa [hmeasure] at hfull

private theorem hmsosDisplacementEval_measurable (z : ℤ × ℤ) :
    Measurable (fun R : ℤ × ℤ → ℤ => (R z : ℝ)) := by
  exact (measurable_of_countable fun n : ℤ => (n : ℝ)).comp
    (measurable_pi_apply z)

private theorem hmsosDisplacementEval_square_integrable
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) ν)
    (z : ℤ × ℤ) :
    Integrable (fun R : ℤ × ℤ → ℤ => (R z : ℝ) ^ 2) ν := by
  have hcomp := (hstat.1 z).integrable_comp_of_integrable hmoment
  have hfun : (fun R : ℤ × ℤ → ℤ =>
      (hmsosDisplacementShift z R (0, 0) : ℝ) ^ 2) =
      fun R => (R z : ℝ) ^ 2 := by
    funext R
    have hz : ((0, 0) : ℤ × ℤ) + z = z := by ext <;> simp
    simp [hmsosDisplacementShift, hz]
  rw [← hfun]
  exact hcomp

private theorem hmsosDisplacementEval_memLp
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) ν)
    (z : ℤ × ℤ) :
    MemLp (fun R : ℤ × ℤ → ℤ => (R z : ℝ)) 2 ν := by
  rw [memLp_two_iff_integrable_sq (hmsosDisplacementEval_measurable z).aestronglyMeasurable]
  exact hmsosDisplacementEval_square_integrable hstat hmoment z

private noncomputable def hmsosDisplacementOriginL2
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) ν) :
    Lp ℝ 2 ν :=
  (hmsosDisplacementEval_memLp hstat hmoment (0, 0)).toLp _

private theorem hmsosTestPairing_eq_finite_sum
    (ν : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (F : DiagonalPoint → ℝ) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ))
    (h : ℤ × ℤ → ℤ) :
    TiltedIsing.testPairing ν k (coordinateChangeProductTest F) h =
      ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
        ((h x : ℝ) - ∫ g, (g x : ℝ) ∂ν) *
          coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x := by
  classical
  let S := coordinateChangeSupportCellCover R (k : ℕ)
  have hzero : ∀ x, x ∉ S →
      coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x = 0 := by
    intro x hx
    have hphys : coordinateChangePhysicalHeightCellTestIntegral k
        (coordinateChangeProductTest F) x = 0 := by
      rw [coordinateChangeFrozenCellTestIntegral_eq_scaledUnitCell]
      rw [setIntegral_eq_zero_of_forall_eq_zero
        (hmsosDiagonal_scaledTest_cellzero_outside_cover k F R hR x hx)]
      simp
    simpa [coordinateChangeFrozenCellIntegral,
      coordinateChangePhysicalHeightCellTestIntegral] using hphys
  unfold TiltedIsing.testPairing
  have hzero' : ∀ x ∉ S,
      ((h x : ℝ) - ∫ g, (g x : ℝ) ∂ν) *
        coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x = 0 := by
    intro x hx
    simp [hzero x hx]
  exact tsum_eq_sum (s := S) hzero'

private theorem hmsosTestPairing_measurable
    (ν : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (F : DiagonalPoint → ℝ) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) :
    Measurable (fun h : ℤ × ℤ → ℤ =>
      TiltedIsing.testPairing ν k (coordinateChangeProductTest F) h) := by
  classical
  let S := coordinateChangeSupportCellCover R (k : ℕ)
  have hrep := hmsosTestPairing_eq_finite_sum ν k F hcompact R hR
  rw [show (fun h : ℤ × ℤ → ℤ =>
      TiltedIsing.testPairing ν k (coordinateChangeProductTest F) h) =
      fun h => ∑ x ∈ S,
        ((h x : ℝ) - ∫ g, (g x : ℝ) ∂ν) *
          coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x from by
        funext h
        simpa [S] using hrep h]
  exact Finset.measurable_fun_sum S fun x hx => by
    exact (((measurable_of_countable fun n : ℤ => (n : ℝ)).comp
      (measurable_pi_apply x)).sub measurable_const).mul measurable_const

/-! ### From the `L²` correction pairing to the finite cell sum

The ergodic correction theorem (`ergodicCorrectionField_tendsto_zero_of_integrable`) is stated
for the `L²`-valued Bochner integral `∫ F(u) R_{⌊ku⌋} du`. For a compactly supported test this
integral is the finite sum `∑_x (∫_{cell x} F) R_x` over the support-cell cover, which is the
form taken by the frozen pairing (`hmsosTestPairing_eq_finite_sum`). -/

private theorem hmsosCorrectionCell_measurable (k : ℕ+) :
    Measurable (ergodicCorrectionCell k) := by
  fun_prop [ergodicCorrectionCell, Int.measurable_floor]

private theorem hmsosCorrectionCell_eq_iff (k : ℕ+) (x : ℤ × ℤ) (u : DiagonalPoint) :
    ergodicCorrectionCell k u = x ↔ u ∈ coordinateChangeProductScaledTestCell k x := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  simp only [ergodicCorrectionCell, Prod.ext_iff, Int.floor_eq_iff,
    coordinateChangeProductScaledTestCell, Set.mem_setOf_eq, div_le_iff₀ hk, lt_div_iff₀ hk,
    mul_comm ((k : ℕ) : ℝ)]
  tauto

private theorem hmsosCorrectionCell_integral (k : ℕ+) (F : DiagonalPoint → ℝ) (x : ℤ × ℤ) :
    ∫ u in {u : DiagonalPoint | ergodicCorrectionCell k u = x}, F u =
      coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x := by
  have hset : {u : DiagonalPoint | ergodicCorrectionCell k u = x} =
      coordinateChangeProductScaledTestCell k x := by
    ext u
    exact hmsosCorrectionCell_eq_iff k x u
  have h := coordinateChangePhysicalHeightCellTestIntegral_eq_productCellIntegral k
    (coordinateChangeProductTest F) x
  have hF' : (fun u => coordinateChangeProductTest F
      (coordinateChangeEuclideanProductMeasurableEquiv.symm u)) = F := by
    funext u
    simp [coordinateChangeProductTest]
  rw [hF'] at h
  rw [hset]
  simpa [coordinateChangeFrozenCellIntegral,
    coordinateChangePhysicalHeightCellTestIntegral] using h.symm

private theorem hmsosCorrectionCell_mem_cover (k : ℕ+) (F : DiagonalPoint → ℝ)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) (u : DiagonalPoint) (hu : F u ≠ 0) :
    ergodicCorrectionCell k u ∈ coordinateChangeSupportCellCover R (k : ℕ) := by
  have hts : u ∈ tsupport F := subset_tsupport F (by simpa [Function.mem_support] using hu)
  have hn := hR u hts
  have hx₁ : |u.1| ≤ (R : ℝ) := by
    simpa [Real.norm_eq_abs] using (norm_fst_le u).trans hn
  have hx₂ : |u.2| ≤ (R : ℝ) := by
    simpa [Real.norm_eq_abs] using (norm_snd_le u).trans hn
  refine coordinateChange_scaledSupportCell_mem_cover R (k : ℕ) hx₁ hx₂ ?_ ?_
  · exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  · exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

private theorem hmsosLp_coeFn_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 ν) :
    ((∑ i ∈ s, f i : Lp ℝ 2 ν) : Ω → ℝ) =ᵐ[ν] fun w => ∑ i ∈ s, (f i : Ω → ℝ) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℝ 2 ν] with w h
      simpa using h
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with w h1 h2
      simp only [Pi.add_apply] at h1
      rw [h1, Finset.sum_insert ha, h2]

private theorem hmsosDisplacementOriginL2_mean
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) ν) :
    TiltedIsing.Impl.ergodicCorrectionFieldMean (hmsosDisplacementOriginL2 hstat hmoment) =
      ∫ g, (g (0, 0) : ℝ) ∂ν := by
  unfold TiltedIsing.Impl.ergodicCorrectionFieldMean
  rw [L2.inner_def]
  have hae : ∀ᵐ w ∂ν, inner ℝ ((Lp.const (p := (2 : ℝ≥0∞)) ν (1 : ℝ)) w)
      ((hmsosDisplacementOriginL2 hstat hmoment) w) = (w (0, 0) : ℝ) := by
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := ν) (c := (1 : ℝ)),
      MemLp.coeFn_toLp (hmsosDisplacementEval_memLp hstat hmoment (0, 0))] with w h1 h2
    rw [h1]
    change inner ℝ (1 : ℝ) (((hmsosDisplacementEval_memLp hstat hmoment (0, 0)).toLp _) w) = _
    rw [h2]
    simp
  exact integral_congr_ae hae

private theorem hmsosKoopman_centered_ae
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) ν)
    (x : ℤ × ℤ) :
    ((hmsosStationaryDisplacementCorrectionAction hstat).koopman x
      (TiltedIsing.Impl.ergodicCorrectionFieldCenter
        (hmsosDisplacementOriginL2 hstat hmoment)) : (ℤ × ℤ → ℤ) → ℝ) =ᵐ[ν]
      fun R => (R x : ℝ) - ∫ g, (g (0, 0) : ℝ) ∂ν := by
  have hm := hmsosDisplacementOriginL2_mean hstat hmoment
  have hcenter : ((TiltedIsing.Impl.ergodicCorrectionFieldCenter
      (hmsosDisplacementOriginL2 hstat hmoment) : Lp ℝ 2 ν) : (ℤ × ℤ → ℤ) → ℝ) =ᵐ[ν]
      fun R => (R (0, 0) : ℝ) - ∫ g, (g (0, 0) : ℝ) ∂ν := by
    unfold TiltedIsing.Impl.ergodicCorrectionFieldCenter
    rw [hm]
    filter_upwards [Lp.coeFn_sub (hmsosDisplacementOriginL2 hstat hmoment)
      ((∫ g, (g (0, 0) : ℝ) ∂ν) • Lp.const (p := (2 : ℝ≥0∞)) ν (1 : ℝ)),
      Lp.coeFn_smul (∫ g, (g (0, 0) : ℝ) ∂ν) (Lp.const (p := (2 : ℝ≥0∞)) ν (1 : ℝ)),
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := ν) (c := (1 : ℝ)),
      MemLp.coeFn_toLp (hmsosDisplacementEval_memLp hstat hmoment (0, 0))] with R h1 h2 h3 h4
    simp only [Pi.sub_apply] at h1
    rw [h1, h2]
    simp only [Pi.smul_apply, h3, smul_eq_mul, Function.const_apply, mul_one]
    change (((hmsosDisplacementEval_memLp hstat hmoment (0, 0)).toLp _) R) - _ = _
    rw [h4]
  set A := hmsosStationaryDisplacementCorrectionAction hstat
  have hk := Lp.coeFn_compMeasurePreserving
    (TiltedIsing.Impl.ergodicCorrectionFieldCenter (hmsosDisplacementOriginL2 hstat hmoment))
    (A.measurePreserving x)
  have hq := (A.measurePreserving x).quasiMeasurePreserving.ae_eq_comp hcenter
  rw [TiltedIsing.Impl.ErgodicCorrectionFieldAction.koopman_apply]
  filter_upwards [hk, hq] with R h1 h2
  rw [h1]
  refine h2.trans ?_
  have hz : ((0, 0) : ℤ × ℤ) + x = x := by ext <;> simp
  change (((hmsosDisplacementShift x R) (0, 0) : ℤ) : ℝ) - _ = _
  simp [hmsosDisplacementShift, hz]

private theorem hmsosCorrectionPairing_ae_eq
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) ν)
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) (k : ℕ+) :
    ((TiltedIsing.Impl.ergodicCorrectionFieldPairing
      (hmsosStationaryDisplacementCorrectionAction hstat) k F
      (hmsosDisplacementOriginL2 hstat hmoment) : Lp ℝ 2 ν) : (ℤ × ℤ → ℤ) → ℝ) =ᵐ[ν]
      fun D => ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
        ((D x : ℝ) - ∫ g, (g (0, 0) : ℝ) ∂ν) *
          coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x := by
  classical
  set A := hmsosStationaryDisplacementCorrectionAction hstat
  set c := TiltedIsing.Impl.ergodicCorrectionFieldCenter
    (hmsosDisplacementOriginL2 hstat hmoment) with hc
  set S := coordinateChangeSupportCellCover R (k : ℕ)
  have hFint : Integrable F (volume : Measure DiagonalPoint) :=
    hF.integrable_of_hasCompactSupport hcompact
  have hset (x : ℤ × ℤ) : MeasurableSet {u : DiagonalPoint | ergodicCorrectionCell k u = x} :=
    (measurableSet_singleton x).preimage (hmsosCorrectionCell_measurable k)
  have hpair : TiltedIsing.Impl.ergodicCorrectionFieldPairing A k F
      (hmsosDisplacementOriginL2 hstat hmoment) =
      ∑ x ∈ S, (coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x) •
        A.koopman x c := by
    change (∫ u : DiagonalPoint, F u • A.koopman (ergodicCorrectionCell k u) c ∂volume) = _
    have hpoint : ∀ u : DiagonalPoint, F u • A.koopman (ergodicCorrectionCell k u) c =
        ∑ x ∈ S, ({u : DiagonalPoint | ergodicCorrectionCell k u = x}.indicator F u) •
          A.koopman x c := by
      intro u
      by_cases hu : F u = 0
      · simp [hu, Set.indicator_apply]
      · rw [Finset.sum_eq_single (ergodicCorrectionCell k u)]
        · simp [Set.indicator_apply]
        · intro x hx hne
          have : u ∉ {u : DiagonalPoint | ergodicCorrectionCell k u = x} := by
            intro hmem
            exact hne hmem.symm
          simp [Set.indicator_of_notMem this]
        · intro hnot
          exact absurd (hmsosCorrectionCell_mem_cover k F R hR u hu) hnot
    have hint : ∀ x ∈ S, Integrable
        (fun u : DiagonalPoint => ({u : DiagonalPoint | ergodicCorrectionCell k u = x}.indicator
          F u) • A.koopman x c) (volume : Measure DiagonalPoint) := by
      intro x _
      exact (hFint.indicator (hset x)).smul_const _
    calc
      (∫ u : DiagonalPoint, F u • A.koopman (ergodicCorrectionCell k u) c ∂volume) =
          ∫ u : DiagonalPoint, ∑ x ∈ S, ({u : DiagonalPoint |
            ergodicCorrectionCell k u = x}.indicator F u) • A.koopman x c ∂volume := by
        congr 1
        funext u
        exact hpoint u
      _ = ∑ x ∈ S, ∫ u : DiagonalPoint, ({u : DiagonalPoint |
            ergodicCorrectionCell k u = x}.indicator F u) • A.koopman x c ∂volume :=
        integral_finsetSum S hint
      _ = ∑ x ∈ S, (∫ u : DiagonalPoint, {u : DiagonalPoint |
            ergodicCorrectionCell k u = x}.indicator F u ∂volume) • A.koopman x c := by
        refine Finset.sum_congr rfl fun x _ => ?_
        exact integral_smul_const _ _
      _ = _ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_indicator (hset x), hmsosCorrectionCell_integral]
  have hall : ∀ᵐ D ∂ν, ∀ x : ℤ × ℤ,
      (A.koopman x c : (ℤ × ℤ → ℤ) → ℝ) D = (D x : ℝ) - ∫ g, (g (0, 0) : ℝ) ∂ν := by
    rw [ae_all_iff]
    intro x
    exact hmsosKoopman_centered_ae hstat hmoment x
  have hsmul : ∀ x : ℤ × ℤ, ∀ᵐ D ∂ν,
      ((coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x) •
        A.koopman x c : Lp ℝ 2 ν) D =
        (coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x) *
          (A.koopman x c : (ℤ × ℤ → ℤ) → ℝ) D := by
    intro x
    filter_upwards [Lp.coeFn_smul (coordinateChangeFrozenCellIntegral k
      (coordinateChangeProductTest F) x) (A.koopman x c)] with D h
    simpa using h
  have hsmulAll : ∀ᵐ D ∂ν, ∀ x : ℤ × ℤ,
      ((coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x) •
        A.koopman x c : Lp ℝ 2 ν) D =
        (coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x) *
          (A.koopman x c : (ℤ × ℤ → ℤ) → ℝ) D := by
    rw [ae_all_iff]
    exact hsmul
  rw [hpair]
  filter_upwards [hmsosLp_coeFn_finset_sum S (fun x =>
    (coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x) •
      A.koopman x c), hall, hsmulAll] with D h1 h2 h3
  rw [h1]
  apply Finset.sum_congr rfl
  intro x _
  rw [h3 x, h2 x, mul_comm]

/-- Ergodic correction for the finite cell sum: for a stationary ergodic displacement field with
a finite second moment, the centered finite-cell pairing against a smooth compactly supported test
tends to zero in measure (§6.2 [`sec:transfer-criteria`], via
`ergodicCorrectionField_tendsto_zero_of_integrable`). -/
theorem hmsosDisplacement_finiteCellSum_tendstoInMeasure
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) ν)
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) :
    TendstoInMeasure ν
      (fun (k : ℕ+) (D : ℤ × ℤ → ℤ) =>
        ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
          ((D x : ℝ) - ∫ g, (g (0, 0) : ℝ) ∂ν) *
            coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x)
      atTop (fun _ => 0) := by
  have hFint : Integrable F TiltedIsing.Impl.ergodicCorrectionPlaneVolume := by
    simpa [TiltedIsing.Impl.ergodicCorrectionPlaneVolume] using
      hF.integrable_of_hasCompactSupport hcompact
  have hlim := TiltedIsing.Impl.ergodicCorrectionField_tendsto_zero_of_integrable
    (hmsosStationaryDisplacementCorrectionAction hstat)
    (hmsosDisplacementOriginL2 hstat hmoment) hFint
  haveI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hmeas := tendstoInMeasure_of_tendsto_Lp hlim
  refine TendstoInMeasure.congr' ?_ ?_ hmeas
  · exact Filter.Eventually.of_forall fun k =>
      hmsosCorrectionPairing_ae_eq hstat hmoment F hF hcompact R hR k
  · exact Lp.coeFn_zero ℝ 2 ν

/-! ### The common-lift finite-dimensional transfer -/

private theorem hmsosDisplacement_mean_const
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν) (x : ℤ × ℤ) :
    ∫ R, (R x : ℝ) ∂ν = ∫ R, (R (0, 0) : ℝ) ∂ν := by
  have h := (hstat.1 x).integral_comp (hmsosDisplacementShiftEquiv x).measurableEmbedding
    (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ))
  have hz : ((0, 0) : ℤ × ℤ) + x = x := by ext <;> simp
  have hfun : (fun R : ℤ × ℤ → ℤ => (hmsosDisplacementShift x R (0, 0) : ℝ)) =
      fun R => (R x : ℝ) := by
    funext R
    simp [hmsosDisplacementShift, hz]
  change ∫ R, (hmsosDisplacementShift x R (0, 0) : ℝ) ∂ν = _ at h
  rw [hfun] at h
  exact h

private theorem hmsosTendstoInMeasure_comp_map {α β ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsFiniteMeasure μ] (D : α → β)
    (hD : Measurable D) (l : Filter ι) (g : ι → β → ℝ)
    (h : TendstoInMeasure (μ.map D) g l (fun _ => 0)) :
    TendstoInMeasure μ (fun i a => g i (D a)) l (fun _ => 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
    (fun _ => bot_le) (fun i => ?_)
  have := Measure.le_map_apply (μ := μ) hD.aemeasurable
    {y : β | ε ≤ edist (g i y) 0}
  exact this

private theorem hmsosEuclidean_norm_le_sum_abs_lift {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ ∑ i, |x i| := by
  classical
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i => EuclideanSpace.single i (x i)
  have hx : x = ∑ i, v i := by
    apply PiLp.ext
    intro j
    simp [v]
  calc
    ‖x‖ = ‖∑ i, v i‖ := congrArg norm hx
    _ ≤ ∑ i, ‖v i‖ := norm_sum_le _ _
    _ = ∑ i, |x i| := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [v, EuclideanSpace.single]

/-- Finitely many scalar sequences converging in measure assemble into a Euclidean vector sequence
converging in measure, along an arbitrary filter. -/
private theorem hmsosVectorTendstoInMeasure_of_coordinates {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : ℕ} (l : Filter ι)
    (V : ι → Ω → EuclideanSpace ℝ (Fin m))
    (hcoord : ∀ j : Fin m,
      TendstoInMeasure μ (fun i p => (WithLp.ofLp (V i p)) j) l (fun _ => 0)) :
    TendstoInMeasure μ V l (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let δ : ℝ := ε / ((m : ℝ) + 1)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  let bad : ι → Set Ω := fun i => {p | ε ≤ ‖V i p - 0‖}
  let badCoord : ι → Fin m → Set Ω := fun i j =>
    {p | δ ≤ ‖(WithLp.ofLp (V i p)) j - 0‖}
  have hsubset (i : ι) : bad i ⊆ ⋃ j, badCoord i j := by
    intro p hp
    by_contra hnot
    have hcoordBound : ∀ j : Fin m, |(WithLp.ofLp (V i p)) j| < δ := by
      intro j
      have hj : p ∉ badCoord i j := by
        intro hmem
        exact hnot (Set.mem_iUnion.mpr ⟨j, hmem⟩)
      have hj' : ¬ δ ≤ |(WithLp.ofLp (V i p)) j| := by
        simpa [badCoord, Real.norm_eq_abs] using hj
      exact lt_of_not_ge hj'
    have hsum : ∑ j : Fin m, |(WithLp.ofLp (V i p)) j| < ε := by
      calc
        ∑ j : Fin m, |(WithLp.ofLp (V i p)) j| ≤ ∑ _j : Fin m, δ :=
          Finset.sum_le_sum fun j _ => (hcoordBound j).le
        _ = (m : ℝ) * δ := by simp
        _ < ε := by
          dsimp [δ]
          have hm : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
          calc
            (m : ℝ) * (ε / ((m : ℝ) + 1)) =
                ε * ((m : ℝ) / ((m : ℝ) + 1)) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left hm hε
            _ = ε := by ring
    have hnorm : ‖V i p‖ < ε :=
      (hmsosEuclidean_norm_le_sum_abs_lift (V i p)).trans_lt hsum
    have hp' : ε ≤ ‖V i p‖ := by simpa [bad] using hp
    exact (not_lt_of_ge hp') hnorm
  have hcoordLimit (j : Fin m) :
      Tendsto (fun i => μ.real (badCoord i j)) l (𝓝 0) := by
    have h := (tendstoInMeasure_iff_measureReal_norm.mp (hcoord j)) δ hδ
    simpa [badCoord, Real.norm_eq_abs] using h
  have hsum : Tendsto (fun i => ∑ j : Fin m, μ.real (badCoord i j)) l (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) (fun j hj => hcoordLimit j)
  have hupper (i : ι) : μ.real (bad i) ≤ ∑ j : Fin m, μ.real (badCoord i j) := by
    calc
      μ.real (bad i) ≤ μ.real (⋃ j, badCoord i j) :=
        measureReal_mono (hsubset i) (by finiteness)
      _ ≤ ∑ j : Fin m, μ.real (badCoord i j) :=
        measureReal_iUnion_fintype_le (μ := μ) (f := fun j => badCoord i j)
  have hnonneg : ∀ i, 0 ≤ μ.real (bad i) := fun i => measureReal_nonneg
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg)
    (Filter.Eventually.of_forall hupper) hsum

/-- Convergence in distribution transfers along an equality of the laws of the variables. -/
private theorem hmsosTendstoInDistribution_of_map_eq {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {m : ℕ} (l : Filter ι)
    (X : ι → Ω → EuclideanSpace ℝ (Fin m)) (X' : ι → Ω' → EuclideanSpace ℝ (Fin m))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν]
    (h : TendstoInDistribution X l id (fun _ => μ) ν)
    (hX' : ∀ i, AEMeasurable (X' i) μ')
    (hmap : ∀ i, μ'.map (X' i) = μ.map (X i)) :
    TendstoInDistribution X' l id (fun _ => μ') ν := by
  refine ⟨hX', h.aemeasurable_limit, ?_⟩
  exact h.tendsto.congr (fun i => Subtype.ext (hmap i).symm)

/-- Slutsky's theorem for vector-valued sequences indexed by `ℕ+`. -/
private theorem hmsosSlutsky_pnat {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure ν]
    (X Y : ℕ+ → Ω → EuclideanSpace ℝ (Fin m))
    (hX : TendstoInDistribution X atTop id (fun _ => μ) ν)
    (herr : TendstoInMeasure μ (fun k p => Y k p - X k p) atTop (fun _ => 0))
    (hY : ∀ k, AEMeasurable (Y k) μ) :
    TendstoInDistribution Y atTop id (fun _ => μ) ν :=
  tendstoInDistribution_of_tendstoInMeasure_sub (X := X) Y id hX herr hY

/-- The pair of height fields carried by a common-lift coupling. -/
private abbrev HmsosHeightPair := (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)

/-- The difference of the sitewise means of the two marginals of a common-lift coupling is the
mean of the displacement at the origin. -/
private theorem hmsosCommonLift_mean_diff
    (μφ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hint : ∀ z : ℤ × ℤ,
      Integrable (fun h : ℤ × ℤ → ℤ => (h z : ℝ)) (μφ : Measure (ℤ × ℤ → ℤ)))
    (Q : ProbabilityMeasure HmsosHeightPair)
    (hfst : (Q : Measure HmsosHeightPair).map Prod.fst = (μφ : Measure (ℤ × ℤ → ℤ)))
    (hstat : HmsosStationaryErgodicDisplacement
      ((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement))
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2)
      ((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement))
    (x : ℤ × ℤ) :
    (∫ g, (g x : ℝ) ∂((Q.map Prod.snd : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
      Measure (ℤ × ℤ → ℤ))) - ∫ g, (g x : ℝ) ∂(μφ : Measure (ℤ × ℤ → ℤ)) =
    ∫ g, (g (0, 0) : ℝ) ∂((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement) := by
  have hD := hmsosTransferDisplacement_measurable
  haveI : IsProbabilityMeasure
      ((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).mpr inferInstance
  have hev := hmsosDisplacementEval_measurable x
  have hφint : Integrable (fun p : HmsosHeightPair => (p.1 x : ℝ))
      (Q : Measure HmsosHeightPair) := by
    refine (integrable_map_measure hev.aestronglyMeasurable
      measurable_fst.aemeasurable).mp ?_
    rw [hfst]
    exact hint x
  have hDint : Integrable (fun p : HmsosHeightPair => (hmsosTransferDisplacement p x : ℝ))
      (Q : Measure HmsosHeightPair) := by
    refine (integrable_map_measure hev.aestronglyMeasurable hD.aemeasurable).mp ?_
    exact (hmsosDisplacementEval_memLp hstat hmoment x).integrable one_le_two
  have hHint : Integrable (fun p : HmsosHeightPair => (p.2 x : ℝ))
      (Q : Measure HmsosHeightPair) := by
    refine (hφint.add hDint).congr (Filter.Eventually.of_forall fun p => ?_)
    simp [hmsosTransferDisplacement]
  have h2 : ∫ g, (g x : ℝ) ∂((Q.map Prod.snd : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
      Measure (ℤ × ℤ → ℤ)) = ∫ p, (p.2 x : ℝ) ∂(Q : Measure HmsosHeightPair) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map measurable_snd.aemeasurable hev.aestronglyMeasurable
  have h1 : ∫ g, (g x : ℝ) ∂(μφ : Measure (ℤ × ℤ → ℤ)) =
      ∫ p, (p.1 x : ℝ) ∂(Q : Measure HmsosHeightPair) := by
    rw [← hfst]
    exact integral_map measurable_fst.aemeasurable hev.aestronglyMeasurable
  have h3 : ∫ R, (R x : ℝ) ∂((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement) =
      ∫ p, (hmsosTransferDisplacement p x : ℝ) ∂(Q : Measure HmsosHeightPair) :=
    integral_map hD.aemeasurable hev.aestronglyMeasurable
  rw [h1, h2, ← hmsosDisplacement_mean_const hstat x, h3, ← integral_sub hHint hφint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp [hmsosTransferDisplacement]

/-- For a compactly supported test, the pairing difference of the two marginals of a common-lift
coupling is the centered finite cell sum of the displacement. -/
private theorem hmsosCommonLift_pairing_diff
    (μφ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (Q : ProbabilityMeasure HmsosHeightPair)
    (F : DiagonalPoint → ℝ) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ))
    (hmean : ∀ x : ℤ × ℤ,
      (∫ g, (g x : ℝ) ∂((Q.map Prod.snd : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
        Measure (ℤ × ℤ → ℤ))) - ∫ g, (g x : ℝ) ∂(μφ : Measure (ℤ × ℤ → ℤ)) =
      ∫ g, (g (0, 0) : ℝ) ∂((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement))
    (k : ℕ+) (p : HmsosHeightPair) :
    TiltedIsing.testPairing ((Q.map Prod.snd : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
        Measure (ℤ × ℤ → ℤ)) k (coordinateChangeProductTest F) p.2 -
      TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ)) k (coordinateChangeProductTest F) p.1 =
    ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
      (((hmsosTransferDisplacement p x : ℤ) : ℝ) -
        ∫ g, (g (0, 0) : ℝ) ∂((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement)) *
        coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x := by
  rw [hmsosTestPairing_eq_finite_sum _ k F hcompact R hR p.2,
    hmsosTestPairing_eq_finite_sum _ k F hcompact R hR p.1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hm := hmean x
  rw [← sub_mul]
  congr 1
  simp only [hmsosTransferDisplacement, Int.cast_sub]
  linarith

/-- The pairing difference of the two marginals of a common-lift coupling tends to zero in
measure for every smooth compactly supported test. -/
private theorem hmsosCommonLift_test_error
    (μφ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hint : ∀ z : ℤ × ℤ,
      Integrable (fun h : ℤ × ℤ → ℤ => (h z : ℝ)) (μφ : Measure (ℤ × ℤ → ℤ)))
    (Q : ProbabilityMeasure HmsosHeightPair)
    (hfst : (Q : Measure HmsosHeightPair).map Prod.fst = (μφ : Measure (ℤ × ℤ → ℤ)))
    (hstat : HmsosStationaryErgodicDisplacement
      ((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement))
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2)
      ((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement))
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) :
    TendstoInMeasure (Q : Measure HmsosHeightPair)
      (fun (k : ℕ+) (p : HmsosHeightPair) =>
        TiltedIsing.testPairing ((Q.map Prod.snd : ProbabilityMeasure (ℤ × ℤ → ℤ)) :
            Measure (ℤ × ℤ → ℤ)) k (coordinateChangeProductTest F) p.2 -
          TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ)) k
            (coordinateChangeProductTest F) p.1) atTop (fun _ => 0) := by
  haveI : IsProbabilityMeasure
      ((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement) :=
    (Measure.isProbabilityMeasure_map_iff
      hmsosTransferDisplacement_measurable.aemeasurable).mpr inferInstance
  have hG := hmsosDisplacement_finiteCellSum_tendstoInMeasure hstat hmoment F hF hcompact R hR
  have hGQ := hmsosTendstoInMeasure_comp_map (Q : Measure HmsosHeightPair)
    hmsosTransferDisplacement hmsosTransferDisplacement_measurable atTop _ hG
  refine TendstoInMeasure.congr' ?_ Filter.EventuallyEq.rfl hGQ
  exact Filter.Eventually.of_forall fun k =>
    Filter.Eventually.of_forall fun p =>
      (hmsosCommonLift_pairing_diff μφ Q F hcompact R hR
        (hmsosCommonLift_mean_diff μφ hint Q hfst hstat hmoment) k p).symm

/-- **Common-lift transfer, finite-dimensional form.** If the centered rescaled reference height
`μφ` has the Gaussian scaling limit `s · GFF ∘ Ls` for finite families of smooth integral-zero
tests, its coordinates are integrable, and `Q` is a coupling of `μφ` with a second height field
whose displacement `H - φ` is stationary, ergodic and square integrable at the origin, then the
second marginal of `Q` has the same scaling limit
(§6.1 [`sec:quantitative-coordinate-change`]; §6.2 [`sec:transfer-criteria`]; the proof is the ergodic
correction lemma applied to the displacement together with Slutsky's theorem). -/
theorem hmsosCommonLift_hasGFFScalingLimit_of_reference
    (μφ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (s : ℝ)
    (Ls : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (href : TiltedIsing.HasGFFScalingLimit μφ s Ls)
    (hint : ∀ z : ℤ × ℤ,
      Integrable (fun h : ℤ × ℤ → ℤ => (h z : ℝ)) (μφ : Measure (ℤ × ℤ → ℤ)))
    (Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))
    (hfst : (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
      (μφ : Measure (ℤ × ℤ → ℤ)))
    (hstat : HmsosStationaryErgodicDisplacement
      ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosTransferDisplacement))
    (hsq : Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
      (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))) :
    TiltedIsing.HasGFFScalingLimit (Q.map Prod.snd) s Ls := by
  classical
  intro m f hf
  obtain ⟨hpsd, hlim⟩ := href m f hf
  refine ⟨hpsd, ?_⟩
  have hD := hmsosTransferDisplacement_measurable
  have hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2)
      ((Q : Measure HmsosHeightPair).map hmsosTransferDisplacement) := by
    have hmeas : Measurable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) :=
      (hmsosDisplacementEval_measurable (0, 0)).pow_const 2
    refine (integrable_map_measure hmeas.aestronglyMeasurable hD.aemeasurable).mpr ?_
    exact hsq
  have hFp (j : Fin m) := hmsosPhysicalTestInDiagonalCoordinates_admissible (f j)
    (hf j).1 (hf j).2.1 (hf j).2.2
  have hprod (j : Fin m) :
      coordinateChangeProductTest (hmsosPhysicalTestInDiagonalCoordinates (f j)) = f j := by
    funext x
    change f j ((hmsosPhysicalProductCoordinateEquiv).symm
      (coordinateChangeEuclideanProductMeasurableEquiv x)) = f j x
    rw [hmsosPhysicalProductCoordinateEquiv_apply]
    simp
  choose R hR using fun j : Fin m =>
    hmsosDiagonalTest_exists_supportNatRadius _ (hFp j).2.1
  let Xf : ℕ+ → (ℤ × ℤ → ℤ) → EuclideanSpace ℝ (Fin m) := fun k h =>
    WithLp.toLp 2 (fun j => TiltedIsing.testPairing (μφ : Measure (ℤ × ℤ → ℤ)) k (f j) h)
  let Zf : ℕ+ → (ℤ × ℤ → ℤ) → EuclideanSpace ℝ (Fin m) := fun k h =>
    WithLp.toLp 2 (fun j => TiltedIsing.testPairing
      ((Q.map Prod.snd : ProbabilityMeasure (ℤ × ℤ → ℤ)) : Measure (ℤ × ℤ → ℤ)) k (f j) h)
  have hmeasPair (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+) :
      Measurable (fun h : ℤ × ℤ → ℤ => (WithLp.toLp 2
        (fun j => TiltedIsing.testPairing μ k (f j) h) : EuclideanSpace ℝ (Fin m))) := by
    apply (PiLp.lipschitzWith_toLp (p := (2 : ℝ≥0∞))
      (β := fun _ : Fin m => ℝ)).continuous.measurable.comp
    apply measurable_pi_iff.mpr
    intro j
    have h := hmsosTestPairing_measurable μ k
      (hmsosPhysicalTestInDiagonalCoordinates (f j)) (hFp j).2.1 (R j) (hR j)
    rw [hprod j] at h
    exact h
  have hXm (k : ℕ+) : Measurable (Xf k) := hmeasPair _ k
  have hZm (k : ℕ+) : Measurable (Zf k) := hmeasPair _ k
  have hX' : TendstoInDistribution (fun (k : ℕ+) (p : HmsosHeightPair) => Xf k p.1)
      atTop id (fun _ => (Q : Measure HmsosHeightPair))
      (multivariateGaussian 0 (Matrix.of fun i j => gffCovariance s Ls (f i) (f j))) := by
    refine hmsosTendstoInDistribution_of_map_eq atTop Xf _ (μφ : Measure (ℤ × ℤ → ℤ))
      (Q : Measure HmsosHeightPair) _ hlim
      (fun k => ((hXm k).comp measurable_fst).aemeasurable) (fun k => ?_)
    rw [← hfst]
    exact (Measure.map_map (hXm k) measurable_fst).symm
  have hcoord (j : Fin m) :
      TendstoInMeasure (Q : Measure HmsosHeightPair)
        (fun (k : ℕ+) (p : HmsosHeightPair) =>
          (WithLp.ofLp (Zf k p.2 - Xf k p.1)) j) atTop (fun _ => 0) := by
    have h := hmsosCommonLift_test_error μφ hint Q hfst hstat hmoment
      (hmsosPhysicalTestInDiagonalCoordinates (f j)) (hFp j).1.continuous (hFp j).2.1
      (R j) (hR j)
    rw [hprod j] at h
    exact h
  have herr := hmsosVectorTendstoInMeasure_of_coordinates
    (Q : Measure HmsosHeightPair) atTop
    (fun (k : ℕ+) (p : HmsosHeightPair) => Zf k p.2 - Xf k p.1) hcoord
  have hZ' : TendstoInDistribution (fun (k : ℕ+) (p : HmsosHeightPair) => Zf k p.2)
      atTop id (fun _ => (Q : Measure HmsosHeightPair))
      (multivariateGaussian 0 (Matrix.of fun i j => gffCovariance s Ls (f i) (f j))) :=
    hmsosSlutsky_pnat (Q : Measure HmsosHeightPair) _ (fun k p => Xf k p.1)
      (fun k p => Zf k p.2) hX' herr (fun k => ((hZm k).comp measurable_snd).aemeasurable)
  refine hmsosTendstoInDistribution_of_map_eq atTop
    (fun (k : ℕ+) (p : HmsosHeightPair) => Zf k p.2) Zf
    (Q : Measure HmsosHeightPair)
    ((Q.map Prod.snd : ProbabilityMeasure (ℤ × ℤ → ℤ)) : Measure (ℤ × ℤ → ℤ)) _ hZ'
    (fun k => (hZm k).aemeasurable) (fun k => ?_)
  rw [ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map (hZm k) measurable_snd

/-!
## Statement — hmsosDisplacement_finiteCellSum_tendstoInMeasure and
## hmsosCommonLift_hasGFFScalingLimit_of_reference (helpers, not source nodes)

```lean
theorem hmsosDisplacement_finiteCellSum_tendstoInMeasure
    {ν : Measure (ℤ × ℤ → ℤ)} [IsProbabilityMeasure ν]
    (hstat : HmsosStationaryErgodicDisplacement ν)
    (hmoment : Integrable (fun R : ℤ × ℤ → ℤ => (R (0, 0) : ℝ) ^ 2) ν)
    (F : DiagonalPoint → ℝ) (hF : Continuous F) (hcompact : HasCompactSupport F)
    (R : ℕ) (hR : ∀ t ∈ tsupport F, ‖t‖ ≤ (R : ℝ)) :
    TendstoInMeasure ν
      (fun (k : ℕ+) (D : ℤ × ℤ → ℤ) =>
        ∑ x ∈ coordinateChangeSupportCellCover R (k : ℕ),
          ((D x : ℝ) - ∫ g, (g (0, 0) : ℝ) ∂ν) *
            coordinateChangeFrozenCellIntegral k (coordinateChangeProductTest F) x)
      atTop (fun _ => 0)
```

Ergodic correction (§6.2 [`sec:transfer-criteria`]) in the finite-cell-sum form of the frozen pairing:
`hstat` is the stationary-ergodic displacement hypothesis of §6.1 [`sec:quantitative-coordinate-change`], `hmoment` its
square integrability at the origin, `F` a continuous compactly supported test with support
radius `R`.

```lean
theorem hmsosCommonLift_hasGFFScalingLimit_of_reference
    (μφ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (s : ℝ)
    (Ls : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (href : TiltedIsing.HasGFFScalingLimit μφ s Ls)
    (hint : ∀ z : ℤ × ℤ,
      Integrable (fun h : ℤ × ℤ → ℤ => (h z : ℝ)) (μφ : Measure (ℤ × ℤ → ℤ)))
    (Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))
    (hfst : (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst =
      (μφ : Measure (ℤ × ℤ → ℤ)))
    (hstat : HmsosStationaryErgodicDisplacement
      ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosTransferDisplacement))
    (hsq : Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2)
      (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))) :
    TiltedIsing.HasGFFScalingLimit (Q.map Prod.snd) s Ls
```

This is a conditional helper (premises `href`, `hint`; the common-lift hypotheses `hfst`, `hstat`,
`hsq` are those of §6.1 [`sec:quantitative-coordinate-change`]). It registers no source result; the unconditional source
result is `hmsosPhysicalHeightTransferFidi`, which discharges `href` and `hint`.
-/

end
end TiltedIsing.Impl.Transfer

end
