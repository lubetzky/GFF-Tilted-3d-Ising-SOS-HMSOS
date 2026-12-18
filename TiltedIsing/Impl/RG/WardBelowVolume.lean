-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardMaskedReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

/-- A finite period admits a depth beyond any fixed stop where the
receiving mask is empty. -/
theorem exists_ward_horizon_below_volume (c L : ℝ) (hc : 0 < c) (H : ℕ) :
    ∃ N ≥ H, L / (2 : ℝ)^N ≤ Real.pi / (2*c) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (L * (2*c) / Real.pi) (by norm_num : 1 < (2 : ℝ))
  refine ⟨max n H, le_max_right _ _, ?_⟩
  have hPow : (2 : ℝ)^n ≤ (2 : ℝ)^(max n H) :=
    pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm Real.pi]
  exact ((div_lt_iff₀ Real.pi_pos).mp hn).le.trans (mul_le_mul_of_nonneg_right hPow Real.pi_pos.le)

/-- When the requested stop still lies above the volume threshold,
the first later depth below it stays within a factor of two of that
threshold. This chooses a common terminal depth for all insertions. -/
theorem ward_horizon_at_volume (c L : ℝ) (hc : 0 < c) (H : ℕ)
    (hH : Real.pi / (2*c) < L / (2 : ℝ)^H) :
    ∃ N > H, Real.pi / (4*c) < L / (2 : ℝ)^N ∧
      L / (2 : ℝ)^N ≤ Real.pi / (2*c) := by
  obtain ⟨n, hn, hp⟩ := exists_ward_horizon_below_volume c L hc (H+1)
  have hex : ∃ n : ℕ, H < n ∧ L / (2 : ℝ)^n ≤ Real.pi / (2*c) := ⟨n, hn, hp⟩
  let N := Nat.find hex
  obtain ⟨hN, hCut⟩ : H < N ∧ L / (2 : ℝ)^N ≤ Real.pi / (2*c) := Nat.find_spec hex
  have hPrev : Real.pi / (2*c) < L / (2 : ℝ)^(N-1) := by
    by_cases h : H < N-1
    · exact lt_of_not_ge fun hle => Nat.find_min hex (show N-1 < N by omega) ⟨h, hle⟩
    · rwa [show N-1 = H by omega]
  have hPow : (2 : ℝ)^(N-1) * 2 = (2 : ℝ)^N := by
    rw [← pow_succ, show N-1+1 = N by omega]
  have hScale : L / (2 : ℝ)^(N-1) = 2 * (L / (2 : ℝ)^N) := by
    rw [← hPow]
    ring
  refine ⟨N, hN, ?_, hCut⟩
  rw [hScale] at hPrev
  rw [show Real.pi / (4*c) = (Real.pi / (2*c))/2 by ring]
  linarith

private theorem receivingModes_empty_below_volume (c L : ℝ) (hc : 0 < c) (hL : 0 < L)
    (j : ℕ) (hcut : L / (2 : ℝ)^j ≤ Real.pi / (2*c)) :
    lowShellModes c L j = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hlow := le_two_pow_mul_planeNorm_adaptedMode (2*c) (by positivity) hL j hcut
    ((irEquiv c L).symm i).1.val
  have hmode : planeNorm (adaptedMode L ((irEquiv c L).symm i).1.val) ≤ c / (2 : ℝ)^j := by
    simpa only [lowShellModes, Finset.mem_filter, Finset.mem_univ, true_and] using hi
  have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2^j)).mp hmode
  linarith only [hc, hlow, hmul]

private theorem receivingProjection_eq_zero_of_empty (c L : ℝ) (j : ℕ)
    (hmask : lowShellModes c L j = ∅) (X : Alg (irDim c L)) (hX : scalarPart X = 0) :
    nativeReceivingLowModeProjection c L j X = nativeReceivingLowModeProjection c L j 0 := by
  apply (basis _).ext_elem_iff.mpr
  intro u
  simp only [nativeReceivingLowModeProjection_eq, repr_torus, map_zero, Finsupp.zero_apply]
  rcases Finset.eq_empty_or_nonempty u with rfl | ⟨i, hi⟩
  · simpa only [Finset.prod_empty, one_mul, scalarPart, Module.Basis.coord_apply] using hX
  · rw [Finset.prod_eq_zero hi (by simp [hmask]), zero_mul]

/-- A horizon strictly below the volume scale has no remaining
contribution from insertions with zero constant coefficient. -/
theorem read_scalar_eq_zero_of_below_volume
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (j : ℕ)
    (hcut : L / (2 : ℝ)^j ≤ Real.pi / (2 * packet7InitialRadius D))
    (x y z : Field D L) (hx : scalarPart x = 0) (hy : scalarPart y = 0)
    (hz : scalarPart z = 0) :
    scalarPart (read D g L true j x y z) = 0 := by
  let c := packet7InitialRadius D
  let Q := nativeReceivingLowModeProjection c L j
  have hmask := receivingModes_empty_below_volume c L (packet7Radius_pos D) hL j hcut
  have hQ (X : Field D L) (hX : scalarPart X = 0) : Q X = Q 0 :=
    receivingProjection_eq_zero_of_empty c L j hmask X hX
  have h := read_eq_of_receivingMask D g L true j x y z 0 0 0 (hQ x hx) (hQ y hy) (hQ z hz)
  have hScalar (X : Field D L) : scalarPart (Q X) = scalarPart X := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      scalarPart_torus (m := irDim c L) (fun i => if blockMode i ∈ lowShellModes c L j then 1 else 0) X
  have hRead : read D g L true j 0 0 0 = 0 := by
    simp only [read, ite_true, packet7C3IntegrateMarks, Packet7C3MarkedWeight.mixedLog,
      map_zero, mul_zero, add_zero, sub_zero]
  calc
    _ = scalarPart (Q (read D g L true j x y z)) := (hScalar _).symm
    _ = scalarPart (Q (read D g L true j 0 0 0)) := congrArg scalarPart h
    _ = _ := (hScalar _).trans (by rw [hRead, map_zero])

end TiltedIsing.Impl.RG.Weak51.WardMerger
