-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Filter Metric Packet3
open TiltedIsing.Impl.Height

/-- A physical band read identifies projected calibration with cancellation of
the tested infinite-lattice difference on positive shells. -/
theorem packet8RouteBProjectedBandReadAt_iff_of_physicalRead
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {ell r : ℝ} (hell : 0 < ell)
    (hPoint : T.ShellPointwise) :
    let U := packet8NativeRunYPhysical T
    let v := ((ell : ℂ) ^ 2)⁻¹
    (∀ j i t p u, HasSum (fun z : ℤ × ℤ =>
      heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]) u →
      p180Item5Read v (U.routeBScale ell) j i t p u) →
    (Packet8RouteBProjectedBandReadAt T ell r ↔
      ∀ j, 0 < j → ∀ i t p, p ∈ ball 0 r →
        HasSum (fun z => heightTestPhase p (-z) *
          (p180Item5Kernel 1 U j i t z -
           p180Item5Kernel 1 U.withoutLocalMass j i t z)) 0) := by
  intro U v hRead
  have restore {D : KernelChart} (X : Item5PrescribedExpansion D) (j : ℕ)
      (i t : Fin 3) (z : ℤ × ℤ) :
      p180Item5Kernel v (X.routeBScale ell) j i t z = p180Item5Kernel 1 X j i t z := by
    have he : List.ofFn (![(0,i),(-z,t)] : Fin 2 → CoefficientRgEdge) =
        [(0,i),(-z,t)] := by simp [List.ofFn_succ]
    simp only [p180Item5Kernel, p180Item5Pair, Matrix.cons_val_zero, Matrix.cons_val_one,
      he, v, one_mul, X.routeBScale_restore_pair hell]
  let S (j : ℕ) (i t : Fin 3) (p : HeightTestPlane) (z : ℤ × ℤ) :=
    heightTestPhase p (-z) * T.shellPair j ![(z,i),(0,t)]
  let R (X : Item5PrescribedExpansion (physicalKernelChart (movingNativeChart T.outer) false))
      (j : ℕ) (i t : Fin 3) (p : HeightTestPlane) (z : ℤ × ℤ) :=
    heightTestPhase p (-z) * p180Item5Kernel v (X.routeBScale ell) j i t z
  have hs (j i t p) : Summable (S j i t p) := by
    apply Summable.of_norm
    simpa only [S, norm_mul, norm_heightTestPhase, one_mul] using hPoint.summable j i t
  have hu (j i t p) : HasSum (R U j i t p) (∑' z, S j i t p z) :=
    hRead j i t p _ (hs j i t p).hasSum
  constructor
  · intro h j _ i t p hp
    have ht : HasSum (R U.withoutLocalMass j i t p) (∑' z, S j i t p z) :=
      p180Item5Read_of_nativeYBandCalibration T _ _ h.1 h.2 j i t p hp _ (hs j i t p).hasSum
    have hd := (hu j i t p).sub ht
    rw [sub_self] at hd
    exact hd.congr_fun fun z => by simp only [R, restore, mul_sub]
  · intro h
    have ht (j i t p) (hp : p ∈ ball 0 r) :
        HasSum (R U.withoutLocalMass j i t p) (∑' z, S j i t p z) := by
      by_cases hj : j = 0
      · subst j
        refine (hu 0 i t p).congr_fun fun z => ?_
        simp only [R, restore]
        simp only [p180Item5Kernel, Item5PrescribedExpansion.withoutLocalMass_connectedOutput_zero]
      have hd := (hu j i t p).sub (h j (Nat.pos_of_ne_zero hj) i t p hp)
      rw [sub_zero] at hd
      exact hd.congr_fun fun z => by simp only [R, restore, mul_sub, sub_sub_cancel]
    exact ⟨fun j i t p hp => (ht j i t p hp).tsum_eq.symm,
      fun j i t p hp => (ht j i t p hp).summable.norm⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
