-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceRunningLocalMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import Mathlib.Tactic

/-! # Absolute local branching mass for the outer covariance correction -/

public section

namespace TiltedIsing.Impl.RG

private theorem correctionLocalFiber_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (ζ : ℂ) (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (U : SourceRGRawKernel) (w w' : Fin 2)
    (z : Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ) :
    let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
    let P (n : ℕ) := if 2 ≤ n then
      ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y
      else 0
    let N := V.oneStepInputDegreeMass κ ρ s
    let T := sourceRGRawLocalSeriesTerm g ζ V.value U w w'
    let X (z : Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ) :=
      SourceRGRawLocalFiber (fun i => z.2.2 i - 2)
    let A (z : Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ) := ∑' v : X z, ‖T ⟨z, v⟩‖
    (∀ n, Summable (mass n)) → (∀ n, 0 ≤ P n) →
    Summable (fun v : X z => ‖T ⟨z, v⟩‖) ∧
      A z ≤ (s / ρ ^ 2) *
        (jetKernelOneStepCountedBranching z.2.2 (Real.sqrt (‖ζ⁻¹‖ / 2))
          (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ i, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P i (z.2.2 i)) := by
  intro mass P N T X A hm hP₀
  classical
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg G.line_pos.le G.gram_pos.le
  have hscale : 0 ≤ s / ρ ^ 2 := div_nonneg G.scale_pos.le (sq_nonneg _)
  by_cases hz : ∀ i, 2 ≤ z.2.2 i ∧ Even (z.2.2 i)
  · let d (i : Fin (z.1 + 2)) := z.2.2 i - 2
    have hd i : d i + 2 = z.2.2 i := Nat.sub_add_cancel (hz i).1
    have he i : Even (d i + 2) := (hd i).symm ▸ (hz i).2
    have hblock := sourceRGRawBranchingLocalComplete_le_of_finiteAt
      G hρ V hV U d z.2.1 he ζ w w' (hm (d z.2.1))
    refine ⟨by simpa only [T, sourceRGRawLocalSeriesTerm, ite_eq_left hz, sourceRGRawLocalFiberTerm, X] using hblock.1, ?_⟩
    have hprod (i : Fin (z.1 + 2)) :
        (if i = z.2.1 then ((ρ * Real.sqrt s) ^ (d z.2.1 + 2) /
          ((d z.2.1 + 2).factorial : ℝ)) * ∑' y, mass (d z.2.1) y
         else V.oneStepInputDegreeMass κ ρ s (d i + 2)) =
        Function.update (fun _ => V.oneStepInputDegreeMass κ ρ s) z.2.1 P i (z.2.2 i) := by
      by_cases hi : i = z.2.1
      · subst i
        simp only [eq_self, ite_true, Function.update_self, P, ite_eq_left (hz _).1, d]
      · rw [ite_eq_right hi, Function.update_of_ne hi, hd]
    have hb := hblock.2
    change _ ≤ (s / ρ ^ 2) * _ * ∏ i,
      (if i = z.2.1 then ((ρ * Real.sqrt s) ^ (d z.2.1 + 2) /
        ((d z.2.1 + 2).factorial : ℝ)) * ∑' y, mass (d z.2.1) y
       else V.oneStepInputDegreeMass κ ρ s (d i + 2)) at hb
    rw [Finset.prod_congr rfl (fun i _ => hprod i)] at hb
    simp only [hd] at hb
    simpa only [A, N, T, X, sourceRGRawLocalSeriesTerm, ite_eq_left hz,
      sourceRGRawLocalFiberTerm, mul_assoc] using hb
  · simp only [A, T, sourceRGRawLocalSeriesTerm, ite_eq_right hz, norm_zero, summable_zero, tsum_zero, true_and]
    apply mul_nonneg hscale
    apply mul_nonneg
    · unfold jetKernelOneStepCountedBranching
      positivity
    · apply Finset.prod_nonneg
      intro i _
      by_cases hi : i = z.2.1
      · subst i
        rw [Function.update_self]
        exact hP₀ _
      · rw [Function.update_of_ne hi]
        exact V.oneStepInputDegreeMass_nonneg κ ρ s _

private theorem correctionLocalSum_le
    {a τ lam B : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hreserve : a + 4 * τ ≤ 1) {N P : ℕ → ℝ} (hN : ∀ n, 0 ≤ N n)
    (hP : ∀ n, 0 ≤ P n) (hNs : Summable N) (hPs : Summable P)
    (hsmall : lam * (∑' n, N n) ≤ 1 / 2)
    (X : (Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ) → Type*)
    (T : (Σ z, X z) → ℂ)
    (hFiber : ∀ z, Summable (fun v : X z => ‖T ⟨z, v⟩‖) ∧
      (∑' v : X z, ‖T ⟨z, v⟩‖) ≤ B *
        (jetKernelOneStepCountedBranching z.2.2 a τ lam *
          ∏ i, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P i (z.2.2 i))) :
    Summable (fun u => ‖T u‖) ∧
      (∑' u, ‖T u‖) ≤ B * (2 * (lam * ∑' n, N n) * ∑' n, P n) := by
  let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
  let A (z : I) := ∑' v : X z, ‖T ⟨z, v⟩‖
  have hA (z : I) : ‖(A z : ℂ)‖ = A z := by
    rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  obtain ⟨hAsum, hAbound⟩ := sourceFlowBranchingSeries_of_counted_bound ha hτ hlam hB hreserve
    hN hP hNs hPs hsmall (fun r i f => (A ⟨r, i, f⟩ : ℂ))
    (fun r i f => (hA ⟨r, i, f⟩).trans_le (hFiber ⟨r, i, f⟩).2)
  change Summable (fun z : I => ‖(A z : ℂ)‖) at hAsum
  change (∑' z : I, ‖(A z : ℂ)‖) ≤ _ at hAbound
  simp only [hA] at hAsum hAbound
  have hsum : Summable (fun u : Σ z, X z => ‖T u‖) :=
    (summable_sigma_of_nonneg (fun u : Σ z, X z => norm_nonneg (T u))).mpr
      ⟨fun z => (hFiber z).1, hAsum⟩
  refine ⟨hsum, ?_⟩
  exact (Summable.tsum_sigma' (fun z => (hFiber z).1) hsum).le.trans hAbound

set_option backward.isDefEq.respectTransparency false in
/-- Count the local branching series with the chosen pairing and divisor.
The bound pays one ordinary interaction in the norm at the correction scale. -/
theorem sourceRGRawLocalSeries_le_of_correctionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ) (ζ : ℂ)
    (hreserve : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hsmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel) (w w' : Fin 2)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    let T := sourceRGRawLocalSeriesTerm g ζ V.value U w w'
    Summable (fun v => ‖T v‖) ∧
      (∑' v, ‖T v‖) ≤ (s / ρ ^ 2) * (2 * ((c₁ / cΓ) * (V.normAt κ ρ s).toReal) *
        ∑' z : HmsosSampledSourceCoefficient,
          hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) := by
  intro T
  classical
  let mass (n : ℕ) := sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 U
  let P (n : ℕ) := if 2 ≤ n then
    ((ρ * Real.sqrt s) ^ (n - 2 + 2) / ((n - 2 + 2).factorial : ℝ)) * ∑' y, mass (n - 2) y
    else 0
  obtain ⟨hm, hP, hP_le⟩ := sourceRGChildMassTerm_marked_of_discWeight hρ G.scale_pos U hU
  change (∀ n, Summable (mass n)) at hm
  change Summable P at hP
  change (∑' n, P n) ≤ _ at hP_le
  have hP₀ n : 0 ≤ P n := by
    dsimp only [P]
    split_ifs
    · apply mul_nonneg (by positivity)
      apply tsum_nonneg
      intro y
      simp only [mass, sourceRGChildMassTerm, ite_true, jetPositionWeight]
      positivity
    · exact le_rfl
  let N := V.oneStepInputDegreeMass κ ρ s
  let I := Σ r : ℕ, Σ _ : Fin (r + 2), Fin (r + 2) → ℕ
  let X (z : I) := SourceRGRawLocalFiber (fun i => z.2.2 i - 2)
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg G.line_pos.le G.gram_pos.le
  have hscale : 0 ≤ s / ρ ^ 2 := div_nonneg G.scale_pos.le (sq_nonneg _)
  have hNsum : (∑' n, N n) = (V.normAt κ ρ s).toReal := hV.tsum_oneStepInputDegreeMass
  have hsmall' : (c₁ / cΓ) * (∑' n, N n) ≤ 1 / 2 := hNsum.symm ▸ hsmall
  obtain ⟨hsum, hbound⟩ := correctionLocalSum_le (Real.sqrt_nonneg (‖ζ⁻¹‖ / 2))
    (div_nonneg (Real.sqrt_nonneg _) hρ.le) hlam hscale hreserve
    (V.oneStepInputDegreeMass_nonneg κ ρ s) hP₀ hV.oneStepInputDegreeMass_summable hP hsmall'
    X T (fun z => correctionLocalFiber_le G hρ ζ V hV U w w' z hm hP₀)
  rw [hNsum] at hbound
  exact ⟨hsum, hbound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hP_le (by positivity)) hscale)⟩

/-- For a quadratic marked input the outer correction has only branching
contributions at the bilinear readout. Its magnitude pays an ordinary
interaction independently of the phase of the input. -/
theorem sourceRGRawBilinearReadout_markedQuadratic_le_of_correctionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (hreserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hsmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : SourceRGRawKernel) (hquad : ∀ n, n ≠ 2 → ∀ α x, U n α x = 0) (w w' : Fin 2)
    (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) :
    ‖sourceRGRawBilinearReadout (sourceRGRawMarkedContraction g V.value U) w w'‖ ≤
      (s / ρ ^ 2) * (2 * ((c₁ / cΓ) * (V.normAt κ ρ s).toReal) *
        ∑' z : HmsosSampledSourceCoefficient,
          hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖) := by
  obtain ⟨hsum, hbound⟩ := sourceRGRawLocalSeries_le_of_correctionMass G hρ 1
    (by simpa only [inv_one, norm_one] using hreserve) V hV hsmall U w w' hU
  have hbranch := sourceRGRawBilinearReadout_branching_norm_le_of_countedMass
    g 1 V.value U w w' hsum
  simp only [inv_one, one_mul] at hbranch
  unfold sourceRGRawBilinearReadout at hbranch ⊢
  simp_rw [sourceRGRawMarkedContraction_eq_branching_of_quadratic g V.value U hquad
    (by decide : 0 < 2)]
  exact hbranch.trans hbound

end TiltedIsing.Impl.RG
