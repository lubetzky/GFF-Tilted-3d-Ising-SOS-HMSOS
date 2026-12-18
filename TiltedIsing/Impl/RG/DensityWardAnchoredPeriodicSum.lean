-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedTwoSourcePeriodicCorrelation
public import TiltedIsing.Impl.RG.DensityTransferIndexedChildReadout
import TiltedIsing.Impl.Reference.PlaneVectorFubini

public section

open Finset MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference

private theorem finiteSupport_sampledWardSpectrum {L : ℝ} (hL : 0 < L)
    {φ : (ℝ × ℝ) → ℂ} (hc : HasCompactSupport φ) :
    (Function.support fun q => φ (packet7C3WardPeriodicMode L q)).Finite := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let δ := 2 * Real.pi / L
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let N : ℤ := ⌈R / δ⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  intro q hq
  have hqMem : packet7C3WardPeriodicMode L q ∈ tsupport φ := subset_tsupport _ hq
  have hNorm : ‖packet7C3WardPeriodicMode L q‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hqMem
  have hCoord (z : ℤ) (hz : ‖δ * (z : ℝ)‖ ≤ R) : z ∈ Set.Icc (-N) N := by
    have hAbs : |(z : ℝ)| ≤ R / δ := by
      rw [norm_mul, Real.norm_of_nonneg hδ.le, Real.norm_eq_abs] at hz
      exact (le_div_iff₀ hδ).mpr (by rwa [mul_comm])
    have hCeil : R / δ ≤ (N : ℝ) := Int.le_ceil _
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hAbs.trans hCeil)
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact ⟨hCoord q.1 ((norm_fst_le _).trans hNorm),
    hCoord q.2 ((norm_snd_le _).trans hNorm)⟩

/-- Pair the periodic Ward test with an anchored row by summing its signed
Fourier reads. The inverse area belongs to the momentum sum. -/
theorem packet8_anchoredPeriodicPair_eq_sampledFourierSum
    {L : ℝ} (hL : 0 < L) (s : ℝ) (φ : (ℝ × ℝ) → ℂ)
    (hc : HasCompactSupport φ)
    (μ : VectorMeasure (Pos 0 2) ℂ) [IsFiniteMeasure μ.variation] :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let p := packet7C3WardPeriodicMode L
    let phase (q : ℤ × ℤ) (x : Pos 0 2) :=
      let y := x (.inr 0) - x (.inr 1)
      Complex.exp (Complex.I * (((p q).1 * y.1 + (p q).2 * y.2) / s : ℝ))
    (∫ᵛ x, packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1)) ∂[B; μ]) =
      ((L : ℂ)^2)⁻¹ * ∑' q, φ (p q) * ∫ᵛ x, phase q x ∂[B; μ] := by
  classical
  intro B p phase
  let S := (finiteSupport_sampledWardSpectrum hL hc).toFinset
  have hZero q (hq : q ∉ S) : φ (p q) = 0 := by
    simpa [S, p, Function.mem_support] using hq
  have hPhase (q : ℤ × ℤ) : Measurable (phase q) := by
    dsimp [phase]
    fun_prop
  have hInt (q : ℤ × ℤ) : μ.Integrable (phase q) := by
    refine Integrable.of_bound (hPhase q).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    simp [phase, Complex.norm_exp, Complex.mul_re]
  have hTest (x : Pos 0 2) :
      packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1)) =
        ((L : ℂ)^2)⁻¹ * ∑ q ∈ S, φ (p q) * phase q x := by
    unfold packet8PeriodicShellTest
    congr 1
    exact tsum_eq_sum fun q hq => by
      change φ (p q) * phase q x = 0
      rw [hZero q hq, zero_mul]
  simp_rw [hTest]
  have hWeighted (q : ℤ × ℤ) : μ.Integrable (fun x => φ (p q) * phase q x) :=
    (hInt q).const_mul _
  rw [Packet7R1.vectorIntegral_const_mul μ _ (fun x => ∑ q ∈ S, φ (p q) * phase q x)
    (Finset.measurable_sum _ fun q _ => measurable_const.mul (hPhase q))
    (integrable_finsetSum _ fun q _ => hWeighted q)]
  rw [VectorMeasure.integral_finsetSum S (fun q _ => (hInt q).const_mul _)]
  congr 1
  rw [tsum_eq_sum (s := S) (fun q hq => by rw [hZero q hq, zero_mul])]
  exact Finset.sum_congr rfl fun q _ =>
    Packet7R1.vectorIntegral_const_mul μ (φ (p q)) (phase q) (hPhase q) (hInt q)

/-- The signed reads of the periodic test are exactly the indexed
source-slot-one Fourier reads used by the volume-normalized terminal histories. -/
theorem packet8_anchoredPeriodicPair_eq_indexedFourierSum
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (φ : (ℝ × ℝ) → ℂ) (hc : HasCompactSupport φ)
    (μ : VectorMeasure (Pos 0 2) ℂ) [IsFiniteMeasure μ.variation] :
    let s := packet7InitialRadius D / 2
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, packet8PeriodicShellTest s L φ (x (.inr 0) - x (.inr 1)) ∂[B; μ]) =
      ((L : ℂ)^2)⁻¹ * ∑' q : ℤ × ℤ, φ (packet7C3WardPeriodicMode L q) *
        Packet7R1.p8IndexedFourierChildReadout μ (Sum.elim Fin.elim0 fun l =>
          let p := packet7C3WardPeriodicMode (s * L) (-q)
          if l = 0 then -p else p) := by
  intro s B
  rw [packet8_anchoredPeriodicPair_eq_sampledFourierSum hL s φ hc μ]
  congr 1
  apply tsum_congr
  intro q
  congr 1
  unfold Packet7R1.p8IndexedFourierChildReadout
  apply VectorMeasure.integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have h₁ : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fintype.prod_sum_type, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    Fin.prod_univ_two, Sum.elim_inr, ite_true, ite_eq_right h₁, o4WardSamplingPhase,
    ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  apply congrArg (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
  have hs : 0 < s := Packet7R1.packet7InitialRadius_half_pos D
  simp only [momentumPairing, packet7C3WardPeriodicMode, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, smul_eq_mul, sub_eq_add_neg]
  field_simp [hL.ne', hs.ne']
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
