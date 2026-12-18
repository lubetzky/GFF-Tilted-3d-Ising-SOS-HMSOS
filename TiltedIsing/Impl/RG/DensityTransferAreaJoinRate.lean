-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferJoins
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingEvolution
import all TiltedIsing.Impl.RG.DensityMixedJoinRate

/-! # Area-normalized quarter-rate bounds from the signed transfer joins -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The area-normalized receiving column inherits the quarter-rate from
the terminal join, the propagated joint seed and the earlier joins. -/
theorem nativeReceivingMixed_areaTransferEvolution_eventually_le_of_join_bounds
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k j : ℕ} (hkj : k ≤ j)
    (n : ℝ → ℤ × ℤ)
    (Y : (L : ℝ) → (ℤ × ℤ) → ℕ → Alg (irDim (packet7InitialRadius D) L))
    (X H : (L : ℝ) → (ℤ × ℤ) → Alg (irDim (packet7InitialRadius D) L))
    {s A B C : ℝ} (hs : 0 ≤ s) (hsq : s < decay (1 / 4)) (hC : 0 ≤ C) :
    let q := decay (1 / 4)
    let E L := Alg (irDim (packet7InitialRadius D) L)
    let pair (L : ℝ) (t : ℕ) := LinearMap.pi fun m =>
      (nativeReceivingPairStep D g L t (Y L m t)).comp (LinearMap.proj m)
    let read (L : ℝ) (t : ℕ) := ((nativeOutgoingProbe D g w L t).comp
      (LinearMap.fst ℂ (E L) (E L))).comp (LinearMap.proj (0 : ℤ × ℤ))
    let unit (L : ℝ) (t : ℕ) (m : ℤ × ℤ) := (nativeSourceUnitAtTransfer D g w L t m, (0 : E L))
    let R L := trimSourceTransfer (pair L) (read L) (unit L)
    let first L t := (sourceRemainderEvolution (R L) k t (fun m => (X L m, 0)) (n L)).1
    let T L := nativeReceivingTransfer D g L
    let emit (L : ℝ) := ((L : ℂ)^2)⁻¹ • (scalarPart.comp (nativeReceivingMixed D g L j (Y L (n L) j)))
    let join L t := (nativeReceivingPairStep D g L t (Y L (n L) t) (first L t, 0)).2
    (∀ᶠ L in atTop, ‖emit L (sourceRemainderEvolution
      (nativeReceivingRemainderByTransfer D g w L) k j (X L) (n L), 0)‖ ≤ A * q^(j-k)) →
    (∀ᶠ L in atTop, ‖emit L (0, sourceRemainderEvolution (T L) k j (H L (n L)))‖ ≤ B * q^(j-k)) →
    (∀ t ∈ Ico k j, ∀ᶠ L in atTop, ‖emit L
      (0, sourceRemainderEvolution (T L) (t+1) j (join L t))‖ ≤ C * (s^(j-(t+1)) * q^(t-k))) →
    ∀ᶠ L in atTop, ‖emit L (sourceRemainderEvolution (R L) k j
      (fun m => (X L m, H L m)) (n L))‖ ≤ (A + B + C / (q * (1 - s/q))) * q^(j-k) := by
  intro q E pair read unit R first T emit join hTerminal hSeed hJoin
  have hq : 0 < q := decay_pos _
  have hSum := sum_joinWeights_le hq hs hsq hkj
  filter_upwards [hTerminal, hSeed, (eventually_all_finset (Ico k j)).mpr hJoin] with L hA hB hEach
  have hFirst : first L j = sourceRemainderEvolution
      (nativeReceivingRemainderByTransfer D g w L) k j (X L) (n L) :=
    congrFun (nativeReceivingMixed_first_eq_remainderByTransfer D g w L (Y L) (X L) k j) (n L)
  have hSigned :
      emit L (sourceRemainderEvolution (R L) k j (fun m => (X L m, H L m)) (n L)) =
        emit L (first L j, 0) + emit L (0, sourceRemainderEvolution (T L) k j (H L (n L))) +
        ∑ t ∈ Ico k j, emit L (0, sourceRemainderEvolution (T L) (t+1) j (join L t)) := by
    have h := nativeReceivingMixed_transferEvolution_scalar_eq_join_sum D g w L
      (Y L) (X L) (H L) k j (n L)
    simpa only [emit, LinearMap.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum] using
      congrArg (fun z : ℂ => ((L : ℂ)^2)⁻¹ * z) h
  have hCsum : ‖∑ t ∈ Ico k j, emit L (0, sourceRemainderEvolution (T L) (t+1) j (join L t))‖ ≤
      C * (q ^ (j - k) / (q * (1 - s / q))) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum hEach).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hSum hC
  rw [hSigned, hFirst]
  calc
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (A * q^(j-k) + B * q^(j-k)) + C * (q^(j-k) / (q * (1-s/q))) :=
      add_le_add (add_le_add hA hB) hCsum
    _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
