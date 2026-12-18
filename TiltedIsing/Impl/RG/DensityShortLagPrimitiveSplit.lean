-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagPrimitivePlane
public import TiltedIsing.Impl.RG.DensityShortLagLinearPairing
public import TiltedIsing.Impl.RG.RouteBReferenceRestoredOrdinaryFlow
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference GMT17Printed Packet7R1
open scoped Topology

private theorem shortLag_split_bound {x z y : ℂ} {d B C K : ℝ} {j k : ℕ}
    (hd : 0 ≤ d) (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hLin : ‖z - x‖ ≤ C * memory (1 / 4) j k *
      activities j (1 / 4) (B * d) (fun t => B * d * decay (1/8)^t))
    (hCurv : ‖y - z‖ ≤ K * d * memory (1 / 4) j k * decay (1/8)^j) :
    ‖y - x‖ ≤ (2 * C * B + K) * d *
      (∑ t ∈ Finset.range (j+1), decay (1/4)^(j-t) * decay (1/8)^t) * decay (1/4)^(j-k) := by
  let p (t : ℕ) := decay (1/4)^(j-t) * decay (1/8)^t
  let path := ∑ t ∈ Finset.range (j+1), p t
  have hp (t : ℕ) : 0 ≤ p t := mul_nonneg (pow_nonneg (decay_pos _).le _) (pow_nonneg (decay_pos _).le _)
  have hFirst : decay (1/4)^j ≤ path := by
    simpa only [p, path, Nat.sub_zero, pow_zero, mul_one] using
      Finset.single_le_sum (f := p) (fun t _ => hp t) (Finset.mem_range.mpr (Nat.zero_lt_succ j))
  have hLast : decay (1/8)^j ≤ path := by
    simpa only [p, path, Nat.sub_self, pow_zero, one_mul] using
      Finset.single_le_sum (f := p) (fun t _ => hp t) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  have hAct : activities j (1/4) (B*d) (fun t => B*d*decay (1/8)^t) =
      B*d*(decay (1/4)^j + path) := by
    simp only [activities, memory, ← decay_pow, Nat.sub_zero, p, path, mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hMem : memory (1/4) j k = decay (1/4)^(j-k) := (decay_pow _ _).symm
  rw [hAct, hMem] at hLin
  rw [hMem] at hCurv
  have hSum := norm_add_le (y-z) (z-x)
  rw [sub_add_sub_cancel] at hSum
  refine hSum.trans ((add_le_add hCurv hLin).trans ?_)
  calc
    _ ≤ K * d * decay (1/4)^(j-k) * path +
        C * decay (1/4)^(j-k) * (B*d*(path + path)) :=
      add_le_add (mul_le_mul_of_nonneg_left hLast (by positivity [decay_pos (1/4 : ℝ)]))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hFirst le_rfl) (mul_nonneg hB hd))
          (mul_nonneg hC (pow_nonneg (decay_pos _).le _)))
    _ = _ := by change _ = (2 * C * B + K) * d * path * decay (1/4)^(j-k); ring

/-- Combine the signed reference read and the two Item 5 estimates on
the same stopped trajectory, keeping the moving birth column in the
conclusion. The ordinary comparison and the tagged curvature bound
can use different constants. -/
theorem packet8_shortLagPrimitiveComparison_of_unitSplit
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hScale : P.hRun.selection.s.val ≤ (packet8AtomicDensityStoppedScaleCap P.hRun.support hPrinted).val)
    {B C K : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hSplit : Packet8AtomicEventuallyOn P fun {β x y _ hx} A J =>
      let T := A.trajectory
      let D := movingNativeChart T.outer
      let g := J.inverse T.quarticLimit
      let d := P.nativeScale β ⟨(x, y), hx⟩
      let Z := (packet8NativeRunYLinearPairing T).toPrimitive
      let Y := (packet8NativeRunYPhysical T).toPrimitive
      0 ≤ d ∧ ∃ (b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin : _),
        let X := (routeBRestoreInitialOrdinaryQuartic D g
          (routeBOrientedTaylorRun D b g c V hfin)).toPrimitive
        ∀ (r : Fin 3) j k, k ≤ j → 4 * (j - k) < j → ∀ (flavor : Fin 2) (slot : Fin 2 × Fin 2),
          let x := X.unitMatrix j k (0,r) (flavor, flavor) slot
          let z := Z.unitMatrix j k (0,r) (flavor, flavor) slot
          let y := Y.unitMatrix j k (0,r) (flavor, flavor) slot
          x = (if slot = (flavor, flavor) then packet8ReferenceMemory T.native g flavor j k else 0) ∧
          ‖z - x‖ ≤ C * memory (1 / 4) j k *
            activities j (1 / 4) (B*d) (fun t => B*d*decay (1/8)^t) ∧
          ‖y - z‖ ≤ K * d * memory (1 / 4) j k * decay (1/8)^j) :
    Packet8ShortLagPrimitiveComparisonOn P := by
  apply packet8_shortLagPrimitiveComparison_of_planeBound P hPrinted hQuartic hScale
    (E := 2 * C * B + K)
  filter_upwards [hSplit] with β₀ hAt
  intro hbase β hβ hb x y hx
  dsimp only
  intro r j k hk hLag flavor slot
  obtain ⟨hd, b, c, V, hfin, hRead⟩ := hAt hbase β hβ hb x y hx
  obtain ⟨hSigned, hLinear, hCurv⟩ := hRead r j k hk hLag flavor slot
  have hBound := shortLag_split_bound hd hB hC hK hLinear hCurv
  rwa [hSigned] at hBound

end TiltedIsing.Impl.RG.Weak51
