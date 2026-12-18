-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagChecklist
import TiltedIsing.Impl.RG.AtomicDensityStoppedAssembly
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference GMT17Printed Packet7R1
open scoped Topology

/-- The short-lag guard excludes the initial column, so the signed stopped
memory is the limit of the moving birth column alone. -/
theorem packet8_shortLagBirth_tendsto_referenceMemory_on_stoppedSelection
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val) :
    Packet8AtomicEventuallyOn P (fun A J =>
      let D := A.trajectory.native
      let g := J.inverse A.trajectory.quarticLimit
      ∀ (flavor : Fin 2) j k, k ≤ j → 4 * (j - k) < j →
        ∀ slot : Fin 2 × Fin 2,
          let w := packet7C3Chirality (referenceLatticeOrientedFlavor D flavor)
          Tendsto (fun L : ℝ => if slot = (flavor, flavor) then nativeBirthColumn D g w L j k else 0)
            atTop (𝓝 (if slot = (flavor, flavor) then packet8ReferenceMemory D g flavor j k else 0))) := by
  filter_upwards [packet8_atomicDensityReferenceMemoryLimit_on_stoppedSelection
    P hPrinted hQuartic hScale] with β₀ hMemory
  intro hbase β hβ hb x y hx
  dsimp only
  intro flavor j k hk hLag slot
  have hk₀ : k ≠ 0 := by omega
  by_cases hSlot : slot = (flavor, flavor)
  · simpa only [ite_eq_left hSlot, ite_eq_right hk₀, add_zero] using
      hMemory hbase β hβ hb x y hx flavor j k hk
  · simpa only [ite_eq_right hSlot] using
      (tendsto_const_nhds (f := atTop) (x := (0 : ℂ)) : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

private theorem shortLag_bound_of_limit {u v : ℂ} {birth : ℝ → ℂ} {E q : ℝ}
    (hq : 0 < q) (hLimit : Tendsto birth atTop (𝓝 v)) (hBound : ‖u - v‖ ≤ E * q) :
    ∀ᶠ L in atTop, ‖u - birth L‖ ≤ (E + 1) * q := by
  have hStrict : ‖u - v‖ < (E + 1) * q := hBound.trans_lt (by linarith only [hq])
  exact ((tendsto_order.1 (tendsto_const_nhds.sub hLimit).norm).2 _ hStrict).mono
    fun _ h => h.le

/-- On the stopped selection, a signed plane estimate implies the moving
primitive estimate with one unit of slack in its uniform constant. -/
theorem packet8_shortLagPrimitiveComparison_of_planeBound
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val)
    {E : ℝ}
    (hPlane : Packet8AtomicEventuallyOn P (fun {β x y} {_ hx} A J =>
      let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      ∀ (r : Fin 3) j k, k ≤ j → 4 * (j - k) < j →
        ∀ (flavor : Fin 2) (slot : Fin 2 × Fin 2),
          let path := ∑ t ∈ Finset.range (j+1), decay (1 / 4)^(j-t) * decay (1 / 8)^t
          ‖(packet8NativeRunYPhysical T).toPrimitive.unitMatrix j k (0, r) (flavor, flavor) slot -
            (if slot = (flavor, flavor) then packet8ReferenceMemory T.native g flavor j k else 0)‖ ≤
            E * d * path * decay (1 / 4)^(j-k))) :
    Packet8ShortLagPrimitiveComparisonOn P := by
  refine ⟨E + 1, ?_⟩
  have hBirth := packet8_shortLagBirth_tendsto_referenceMemory_on_stoppedSelection
    P hPrinted hQuartic hScale
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  filter_upwards [hPlane, hBirth, eventually_ge_atTop P.hRun.cutoff] with β₀ hPlane hBirth hCut
  intro hbase β hβ hb x y hx
  dsimp only
  intro r j k hk hLag flavor slot
  have hβRun : (packet10_sectorLawSelection_traced_stoppedTrajectoryOn F hF Q P.hRun.cutoff).threshold ≤ β :=
    (max_le_max le_rfl hCut).trans hβ
  obtain ⟨_, _, hd, _⟩ := P.hRun.run_eq β hβRun hb x y hx
  have hdPos : 0 < P.nativeScale β ⟨(x, y), hx⟩ := by
    rw [← hd]
    exact mul_pos P.hRun.selection.B.property (Real.exp_pos _)
  let path := ∑ t ∈ Finset.range (j+1), decay (1 / 4)^(j-t) * decay (1 / 8)^t
  have hPath : 0 < path := by
    have hHead : decay (1 / 4)^j ≤ path := by
      simpa only [Nat.sub_zero, pow_zero, mul_one] using
        (Finset.single_le_sum (f := fun t => decay (1 / 4)^(j-t) * decay (1 / 8)^t)
          (fun t _ => mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _))
          (Finset.mem_range.mpr (Nat.zero_lt_succ j)))
    exact (pow_pos (decay_pos _) _).trans_le hHead
  have hq := mul_pos (mul_pos hdPos hPath) (pow_pos (decay_pos (1 / 4)) (j-k))
  have hB := hBirth hbase β hβ hb x y hx flavor j k hk hLag slot
  have hP := hPlane hbase β hβ hb x y hx r j k hk hLag flavor slot
  simp only [mul_assoc] at hP ⊢
  exact shortLag_bound_of_limit (by simpa only [mul_assoc] using hq) hB hP

end TiltedIsing.Impl.RG.Weak51
