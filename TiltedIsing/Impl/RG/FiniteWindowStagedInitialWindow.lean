-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowHistory
public import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import all TiltedIsing.Impl.Reference.SelectedOrdinaryInversion
import TiltedIsing.Impl.RG.UVProfileSampleMass

/-! # Cofinal native UV windows for stage zero -/

public section

open Filter TiltedIsing.Impl.Reference GMT20Parameters Packet7R1
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Along the native windows, the upper dilated UV cutoff, the retained
carrier inclusion, and the positive joint stop hold on the same event. -/
theorem packet9StageZero_eventually_nativeTop (D : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius D / 2
    ∃ k : ℤ, (2 : ℝ)^k ≤ s ∧ ∃ top : NativeUVC3TopDilation,
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, 1 ≤ s*L ∧ ∀ᶠ M : ℕ in atTop,
        0 < jointStop ⟨D,L,hL,M⟩ ∧ packet7InitialRadius D ≤ gmt20NativeUVRadius M ∧
        ∃ N : ℕ, 1 ≤ N ∧ (M : ℤ) = (N : ℤ)+k+1 ∧
          ∀ q, (packet7C3Parameters D).uvCutoff L ((N : ℤ)+k+1) q =
            nativeUVC3TopCutoff (s*L) top N q := by
  intro s
  obtain ⟨hs, k, hk, top, hTop⟩ := packet7C3_selectedTopCarrier D
  refine ⟨k, hk, top, ?_⟩
  have hT : Tendsto (fun L : ℝ => s*L) atTop atTop := by
    simpa only [s, id_eq, mul_comm] using (tendsto_id.atTop_mul_const hs)
  filter_upwards [hT.eventually_ge_atTop 16] with L hSize hL
  refine ⟨(by norm_num : (1 : ℝ) ≤ 16).trans hSize, ?_⟩
  have hN := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually
    (eventually_le_nativeUVRadius (packet7InitialRadius D))
  have hkN := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually (eventually_ge_atTop (k+2))
  filter_upwards [hN, hkN] with M hM hkM
  have hEq : packet9TorusSize D L 0 = s*L := by
    rw [packet9TorusSize_zero_eq_uvTorusSize]
    unfold s packet8UVTorusSize packet8UVLengthUnit packet7InitialRadius
    ring
  have hFloor : 2 ≤ ⌊packet9TorusSize D L 0 / 8⌋₊ := by
    rw [Nat.le_floor_iff' (by norm_num : 2 ≠ 0), hEq]
    norm_num
    linarith
  have hStop : 0 < jointStop ⟨D,L,hL,M⟩ := by
    change 1 ≤ Nat.log2 ⌊packet9TorusSize D L 0 / 8⌋₊
    have hFloorNZ : ⌊packet9TorusSize D L 0 / 8⌋₊ ≠ 0 :=
      (Nat.zero_lt_two.trans_le hFloor).ne'
    exact (Nat.le_log2 hFloorNZ).mpr (by simpa using hFloor : 2^1 ≤ _)
  let N := ((M : ℤ)-k-1).toNat
  have hCast : (N : ℤ) = (M : ℤ)-k-1 := Int.toNat_of_nonneg (by omega)
  exact ⟨hStop, hM, N, by omega, by omega, hTop L hL N⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
