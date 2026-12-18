-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.FirstSourcesPowerSeries
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import Mathlib.Tactic

/-! # Coordinate Taylor summation at a sampled field step -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Sum the self rows and the branching rows of the actual sampled
raw step at one outgoing coordinate. The series is normalized with
the prescribed ratio, and subtracting the source-free step removes
only the order-zero coefficient from the contracted part
(Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGSourceFieldDifference_hasPowerSeries_succ_of_contractedRows
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (j n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (R : NNReal) (hR : 0 < R)
    (p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ)
    (pSelf : JetKernelOneStepCanonicalSelfIndex →
      FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ)
    (pBranch : ℕ → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ) :
    let δ := sourceRGSourceFieldDifference D g H V δ₀ j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let G := sourceRGPairing D g j
    let input (A : CoefficientRgFiniteSource F) := sourceRGRawAdd U (δ A)
    let self (u : JetKernelOneStepCanonicalSelfIndex) (A : CoefficientRgFiniteSource F) :=
      sourceRGRawColorContraction G 1 u.datum (fun _ => input A) n α x
    let branch (r : ℕ) (A : CoefficientRgFiniteSource F) :=
      ∑' d : JetKernelOneStepColorDatum (r + 2),
        ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction G (r + 2) d
          (fun _ => input A) n α x
    let ordinary := sourceRGRawGaussianStep G U n α x - U n α x
    HasFPowerSeriesOnBall (fun A => δ A n α x) p 0 R →
    (∀ u, HasFPowerSeriesOnBall (self u) (pSelf u) 0 R) →
    (∀ r, HasFPowerSeriesOnBall (branch r) (pBranch r) 0 R) →
    (Summable fun a : JetKernelOneStepCanonicalSelfIndex × ℕ => ‖pSelf a.1 a.2‖ * (R : ℝ) ^ a.2) →
    (Summable fun a : ℕ × ℕ => ‖pBranch a.1 a.2‖ * (R : ℝ) ^ a.2) →
    HasFPowerSeriesOnBall
      (fun A => sourceRGSourceFieldDifference D g H V δ₀ (j + 1) A n α x)
      ((H.normalization j)⁻¹ ^ (n / 2) •
        (p + firstSourceSumPowerSeries pSelf + firstSourceSumPowerSeries pBranch -
          constFormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ordinary)) 0 R := by
  intro δ U G input self branch ordinary hIn hSelf hBranch hSelfMajor hBranchMajor
  have hS := firstSource_hasFPowerSeriesOnBall_tsum self pSelf 0 R hR hSelf hSelfMajor
  have hB := firstSource_hasFPowerSeriesOnBall_tsum branch pBranch 0 R hR hBranch hBranchMajor
  have hC := (hasFPowerSeriesOnBall_const (𝕜 := ℂ) (e := (0 : CoefficientRgFiniteSource F))
    (c := ordinary)).mono (by exact_mod_cast hR : (0 : ℝ≥0∞) < R) le_top
  have h := (((hIn.add hS).add hB).sub hC).const_smul
    (c := (H.normalization j)⁻¹ ^ (n / 2))
  refine h.congr fun A _ => ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, ordinary, self, branch, input,
    sourceRGSourceFieldDifference, sourceRGRawNormalize, sourceRGRawSub, sourceRGRawGaussianStep,
    sourceRGRawAdd]
  dsimp only [G, U, δ]
  ring

/-- The Taylor readout of the sum uses the same signed coefficients as the
individual power series. This holds for nonsymmetric series as well. -/
theorem coefficientRgSourceTaylorReadout_tsum_of_powerSeries
    {I : Type*} {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R)
    (f : I → CoefficientRgFiniteSource E → ℂ)
    (p : I → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ)
    (hp : ∀ i, HasFPowerSeriesOnBall (f i) (p i) 0 R)
    (h : Summable fun a : I × ℕ => ‖p a.1 a.2‖ * (R : ℝ) ^ a.2)
    {m : ℕ} (e : Fin m → E) :
    coefficientRgSourceTaylorReadout (fun A => ∑' i, f i A) e =
      ∑' i, coefficientRgSourceTaylorReadout (f i) e := by
  classical
  have hR' : 0 < (R : ℝ) := hR
  have hm : Summable fun i => ‖p i m‖ := by
    have hs := ((h.prod_symm.prod_factor m).mul_right ((R : ℝ) ^ m)⁻¹)
    simpa only [Prod.swap, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR'.ne'), mul_one] using hs
  let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (e i) 1
  let vσ (σ : Equiv.Perm (Fin m)) := fun i => v (σ i)
  have hev (σ : Equiv.Perm (Fin m)) : Summable fun i => p i m (vσ σ) :=
    (ContinuousMultilinearMap.apply ℂ _ ℂ (vσ σ)).summable hm.of_norm
  have hEval (σ : Equiv.Perm (Fin m)) :
      firstSourceSumPowerSeries p m (vσ σ) = ∑' i, p i m (vσ σ) :=
    ContinuousMultilinearMap.tsum_eval hm.of_norm _
  have hRow (i : I) : coefficientRgSourceTaylorReadout (f i) e =
      (m.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), p i m (vσ σ) :=
    congrArg ((m.factorial : ℂ)⁻¹ * ·) ((hp i).iteratedFDeriv_eq_sum_of_completeSpace v)
  have hP := firstSource_hasFPowerSeriesOnBall_tsum f p 0 R hR hp h
  change (m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m (fun A => ∑' i, f i A) 0 v = _
  rw [hP.iteratedFDeriv_eq_sum_of_completeSpace v]
  change (m.factorial : ℂ)⁻¹ * (∑ σ : Equiv.Perm (Fin m), firstSourceSumPowerSeries p m (vσ σ)) = _
  rw [Finset.sum_congr rfl (fun σ _ => hEval σ)]
  simp_rw [hRow]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => hev σ)]

/-- At every positive Taylor order the actual sourced successor is the
normalized carry plus the signed self and branching coefficients. The
constant subtraction has zero readout at these orders. -/
theorem sourceRGSourceFieldDifference_taylorReadout_succ_of_contractedRows
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (j n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (R : NNReal) (hR : 0 < R)
    (p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ)
    (pSelf : JetKernelOneStepCanonicalSelfIndex →
      FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ)
    (pBranch : ℕ → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ) :
    let δ (A : CoefficientRgFiniteSource F) := sourceRGSourceFieldDifference D g H V δ₀ j A n α x
    let U := (sourceRGSourceFreeInput D g H V j).value
    let G := sourceRGPairing D g j
    let input (A : CoefficientRgFiniteSource F) :=
      sourceRGRawAdd U (sourceRGSourceFieldDifference D g H V δ₀ j A)
    let self (u : JetKernelOneStepCanonicalSelfIndex) (A : CoefficientRgFiniteSource F) :=
      sourceRGRawColorContraction G 1 u.datum (fun _ => input A) n α x
    let branch (r : ℕ) (A : CoefficientRgFiniteSource F) :=
      ∑' d : JetKernelOneStepColorDatum (r + 2),
        ((r + 2).factorial : ℂ)⁻¹ * sourceRGRawColorContraction G (r + 2) d
          (fun _ => input A) n α x
    HasFPowerSeriesOnBall δ p 0 R →
    (∀ u, HasFPowerSeriesOnBall (self u) (pSelf u) 0 R) →
    (∀ r, HasFPowerSeriesOnBall (branch r) (pBranch r) 0 R) →
    (Summable fun a : JetKernelOneStepCanonicalSelfIndex × ℕ => ‖pSelf a.1 a.2‖ * (R : ℝ) ^ a.2) →
    (Summable fun a : ℕ × ℕ => ‖pBranch a.1 a.2‖ * (R : ℝ) ^ a.2) →
    ∀ {m : ℕ} (hm : m ≠ 0) (e : Fin m → F),
      coefficientRgSourceTaylorReadout
        (fun A => sourceRGSourceFieldDifference D g H V δ₀ (j + 1) A n α x) e =
        (H.normalization j)⁻¹ ^ (n / 2) *
          (coefficientRgSourceTaylorReadout δ e +
            (∑' u, coefficientRgSourceTaylorReadout (self u) e) +
            ∑' r, coefficientRgSourceTaylorReadout (branch r) e) := by
  classical
  intro δ U G input self branch hIn hSelf hBranch hSelfMajor hBranchMajor m hm e
  let v (i : Fin m) : CoefficientRgFiniteSource F := Pi.single (e i) 1
  have hS := firstSource_hasFPowerSeriesOnBall_tsum self pSelf 0 R hR hSelf hSelfMajor
  have hB := firstSource_hasFPowerSeriesOnBall_tsum branch pBranch 0 R hR hBranch hBranchMajor
  have hStep := sourceRGSourceFieldDifference_hasPowerSeries_succ_of_contractedRows D g H V δ₀
    j n α x R hR p pSelf pBranch hIn hSelf hBranch hSelfMajor hBranchMajor
  rw [← coefficientRgSourceTaylorReadout_tsum_of_powerSeries hR self pSelf hSelf hSelfMajor,
    ← coefficientRgSourceTaylorReadout_tsum_of_powerSeries hR branch pBranch hBranch hBranchMajor]
  unfold coefficientRgSourceTaylorReadout
  rw [hStep.iteratedFDeriv_eq_sum_of_completeSpace v, hIn.iteratedFDeriv_eq_sum_of_completeSpace v,
    hS.iteratedFDeriv_eq_sum_of_completeSpace v, hB.iteratedFDeriv_eq_sum_of_completeSpace v]
  simp only [FormalMultilinearSeries.smul_apply, FormalMultilinearSeries.add_apply,
    FormalMultilinearSeries.sub_apply, constFormalMultilinearSeries_apply_of_nonzero hm,
    sub_zero, ContinuousMultilinearMap.smul_apply, ContinuousMultilinearMap.add_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end TiltedIsing.Impl.RG

end
