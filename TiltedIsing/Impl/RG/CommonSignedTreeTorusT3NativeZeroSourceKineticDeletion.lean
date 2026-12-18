-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceKineticTail
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuum
import all TiltedIsing.Impl.Transfer.LastModeShellAbsorption
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import Mathlib.Tactic

/-! # Deleting the selected native kinetic logarithms -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Weak51

noncomputable section

/-- The complex logarithm of the kinetic determinant quotient at an outgoing
cutoff, extended at the chart centre by its smooth cutoff value. -/
@[expose] def physicalT3NativeGridKineticLog
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (z Z : ℕ → ℂ) (j : ℕ) (i : Fin G.modes) : ℂ :=
  let q := physicalT3NativeMomentum G A i
  Complex.log (1 + z (j+1) * (nativeAdaptedInfraredCutoff A (j+1) q : ℂ)) +
    physicalT3NativeKineticResidual A (j+1) (z (j+1)) (Z j) (G.grid i).1 q

/-- The selected kinetic residual subtracted from the full grid sum after
factoring out the two smooth plateau logarithms. -/
@[expose] def physicalT3NativeSelectedKineticResidual
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (z Z : ℕ → ℂ)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) : ℂ :=
  ∑ j ∈ Finset.range J, ∑ w : Fin 2,
    physicalT3NativeKineticResidual A (j+1) (z (j+1)) (Z j)
      (G.grid (selected w)).1 (physicalT3NativeMomentum G A (selected w))

/-- The two indices of the full native frame remain on the plateau at every
outgoing cutoff through the stop. -/
theorem PhysicalT3TerminalGeometry.outgoing_plateau
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (h : PhysicalT3TerminalGeometry G A u selected J lo hi)
    {k : ℕ} (hk : k ≤ J) (w : Fin 2) :
    nativeAdaptedInfraredCutoff A k (physicalT3NativeMomentum G A (selected w)) = 1 := by
  let q := physicalT3NativeMomentum G A (selected w)
  have hdown (l : ℕ) (hl : l ≤ J) :
      nativeAdaptedInfraredCutoff A (J-l) q = 1 := by
    induction l with
    | zero => simpa only [Nat.sub_zero] using h.2.2.2.2.1 w
    | succ l ih =>
      have he : J-l = (J-(l+1))+1 := by omega
      have hprev := ih (Nat.le_of_succ_le hl)
      rw [he] at hprev
      exact adaptedCutoff_prev_eq_one_of_succ_ne_zero (physicalNativeShellChart A)
        (J-(l+1)) q (by
          change nativeAdaptedInfraredCutoff A ((J-(l+1))+1) q ≠ 0
          rw [hprev]
          exact one_ne_zero)
  simpa only [Nat.sub_sub_self hk] using hdown (J-k) (Nat.sub_le ..)

/-- On the actual selected indices, deleting the outgoing logs pulls out the
inverse square of the normalization, leaving the complex curvature
subtraction. This also holds when a selected eigenvalue is zero. -/
theorem physicalT3_nativeKineticDeletion_of_geometry
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    {selected : Fin 2 → Fin G.modes} {J : ℕ} {lo hi : ℝ}
    (hGeo : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (z Z : ℕ → ℂ) (hRatio : ∀ j < J, 1 + z (j+1) ≠ 0) :
    let f := physicalT3NativeGridKineticLog G A z Z
    let all := ∑ j ∈ Finset.range J, ∑ i, f j i
    let kept := ∑ j ∈ Finset.range J, ∑ i ∈ Finset.univ \ Finset.univ.image selected, f j i
    Complex.exp kept = ((criticalComplexCumulativeNormalization z J)^2)⁻¹ *
      Complex.exp (all - physicalT3NativeSelectedKineticResidual G A z Z J selected) := by
  intro f all kept
  have hsel : Function.Injective selected := by
    intro v w he
    simpa only [hGeo.2.2.2.1.1] using congrArg (fun i => (G.grid i).1) he
  have hres :
      (∑ j ∈ Finset.range J, ∑ w : Fin 2, (f j (selected w) - Complex.log (1 + z (j+1)))) =
        physicalT3NativeSelectedKineticResidual G A z Z J selected := by
    unfold physicalT3NativeSelectedKineticResidual
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun w _ => ?_
    change (Complex.log (1 + z (j+1) * (nativeAdaptedInfraredCutoff A (j+1)
      (physicalT3NativeMomentum G A (selected w)) : ℂ)) + _) - _ = _
    rw [hGeo.outgoing_plateau (Finset.mem_range.mp hj), Complex.ofReal_one, mul_one, add_sub_cancel_left]
  have h := physicalT3_nativeKinetic_unselectedExp_of_fullReadout selected hsel J z f hRatio
  dsimp only at h
  rw [hres] at h
  exact h

/-- The selected curvature subtraction is bounded uniformly over the stop,
with the same ratio and inverse-wave-function factors as the grid error.
The two indices are those of the physical terminal geometry. -/
theorem physicalT3_nativeSelectedKineticResidual_le_of_chartBounds
    (M c L U I S d B a : ℝ) (hM : 0 < M) (hc : 0 < c) (hL : 0 < L)
    (hU : 0 ≤ U) (hI : 0 ≤ I) (hS : 0 ≤ S) (hd : 0 < d)
    (hB : 0 < B) (ha₀ : 0 ≤ a) (ha₂ : a < 2) :
    let margin := M / c + 2 * M * L / c^2 + 2 * M * L^2 / c^3
    ∃ K ≥ 0, ∀ (A : AdaptedInfraredCutoffData),
      ‖A.A.toContinuousLinearMap‖ ≤ U →
      2 * ‖A.A.symm.toContinuousLinearMap‖ ≤ I →
      (∀ x, ‖iteratedFDeriv ℝ 2 A.shell.D x‖ ≤ M) →
      (∀ w q, c * ‖q‖ ≤ ‖linearDispersion A.shell w q‖) →
      (∀ w, ‖A.shell.differential w‖ ≤ L) →
      A.shell.dStar.val ≤ d →
      ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
        (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi : ℝ),
      PhysicalT3TerminalGeometry G A u selected J lo hi →
      ∀ (z Z : ℕ → ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 / 4 →
      (∀ j < J, let s := infraredScale A.shell (j+1)
        ‖z (j+1)‖ ≤ ε ∧ Z j ≠ 0 ∧ ‖Z j‖⁻¹ ≤ B * a^j ∧
        s ≤ S * ‖Z j‖ ∧ margin * I * s ≤ ‖Z j‖ / 2 ∧
        ∀ w, I * s < shellLocalRadius A.shell.toShellDispersionData w) →
      ‖physicalT3NativeSelectedKineticResidual G A z Z J selected‖ ≤ K * ε := by
  intro margin
  obtain ⟨C, hC, hjet⟩ := physicalT3_nativeKineticResidual_jets_of_chartBounds M c L U I S
    hM hc hL hU hI hS
  let t := a / 2
  have ht₀ : 0 ≤ t := div_nonneg ha₀ (by norm_num)
  have ht₁ : t < 1 := by dsimp [t]; linarith
  refine ⟨C * B * I * d / (1 - t), by positivity, ?_⟩
  intro A hA hInv hHess hLin hLips hdStar T G u selected J lo hi hGeo z Z ε hε hεq hGuard
  let s j := infraredScale A.shell (j+1)
  have hone (j : ℕ) (hj : j ∈ Finset.range J) (w : Fin 2) :
      ‖physicalT3NativeKineticResidual A (j+1) (z (j+1)) (Z j)
          (G.grid (selected w)).1 (physicalT3NativeMomentum G A (selected w))‖ ≤
        (C * B * I * d / 2) * ε * t^j := by
    have hj' := Finset.mem_range.mp hj
    obtain ⟨hz, hZ, hwave, hsz, hmargin, hlocal⟩ := hGuard j hj'
    let q := physicalT3NativeMomentum G A (selected w)
    have hs : 0 < s j := div_pos A.shell.dStar.property (by positivity)
    have hcut : nativeAdaptedInfraredCutoff A (j+1) q = 1 := hGeo.outgoing_plateau hj' w
    have hq : ‖q‖ ≤ I * s j := by
      by_contra! hq
      have hz := (lastMode_adaptedCutoff_bounds (physicalNativeShellChart A) (j+1) q).2.2
        ((mul_le_mul_of_nonneg_right hInv hs.le).trans_lt hq)
      rw [show adaptedInfraredCutoff (physicalNativeShellChart A) (j+1) q = 1 from hcut] at hz
      exact one_ne_zero hz
    have hpoint : ‖physicalT3NativeKineticResidual A (j+1) (z (j+1)) (Z j)
        (G.grid (selected w)).1 q‖ ≤ C * ‖z (j+1)‖ * ‖Z j‖⁻¹ * ‖q‖ := by
      by_cases hq₀ : q = 0
      · simp [hq₀, physicalT3NativeKineticResidual, linearDispersion]
      · exact (hjet A hA hHess hLin hLips (j+1) _ _ (hz.trans hεq) hZ hsz hmargin
          _ q 0 hq₀ (hq.trans_lt (hlocal _)) hq).1
    have hsd : s j ≤ d / (2 : ℝ)^(j+1) := div_le_div_of_nonneg_right hdStar (by positivity)
    calc
      _ ≤ C * ‖z (j+1)‖ * ‖Z j‖⁻¹ * ‖q‖ := hpoint
      _ ≤ C * ε * (B * a^j) * (I * (d / (2 : ℝ)^(j+1))) := by
        gcongr
        exact hq.trans (mul_le_mul_of_nonneg_left hsd hI)
      _ = _ := by
        dsimp only [t]
        rw [div_pow, pow_succ]
        ring
  unfold physicalT3NativeSelectedKineticResidual
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range J, ∑ _ : Fin 2, (C * B * I * d / 2) * ε * t^j :=
      Finset.sum_le_sum fun j hj => (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => hone j hj w)
    _ = (C * B * I * d * ε) * ∑ j ∈ Finset.range J, t^j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_two]
      ring
    _ ≤ (C * B * I * d * ε) * (1 - t)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← tsum_geometric_of_lt_one ht₀ ht₁]
      exact (summable_geometric_of_lt_one ht₀ ht₁).sum_le_tsum _ (fun j _ => pow_nonneg ht₀ j)
    _ = _ := by ring

end

end TiltedIsing.Impl.RG.Packet3
