-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.RouteBReferenceRelativeFourier
import TiltedIsing.Impl.RG.EdgeProfileRepresentation

/-! # Absolute summability over the source pin and rooted placement -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height

/-- The first profile is summable along the source pin, uniformly in
all relative placements. The other sampled profiles may be bounded by
their own lattice masses. -/
theorem packet9RouteB_pinnedProfile_summable_norm
    {I : Type*} {n : ℕ} (a : Fin (n+1) → EdgeSourceProfiles) (k : ℕ+)
    (e : I → Pt → Fin (n+1) → CoefficientRgEdge)
    (hPin : ∀ y u, anchor (e y u 0) = u) (w : I → ℂ)
    (hw : Summable (fun y => ‖w y‖)) :
    Summable (fun y : I × Pt => ‖w y.1 * ∏ l, packet9LatticeProfiles a k l (e y.1 y.2 l)‖) := by
  classical
  let F (l : Fin (n+1)) (u : CoefficientRgEdge) := ‖packet9LatticeProfiles a k l u‖
  have hF (l) : Summable (F l) := packet9_latticeProfile_summable (a l) k
  let M (l : Fin (n+1)) := ∑' u, F l u
  have hM (l) : 0 ≤ M l := tsum_nonneg fun _ => norm_nonneg _
  have hLe (l) (u) : F l u ≤ M l := (hF l).le_tsum u (fun v _ => norm_nonneg _)
  let B := ∏ l : Fin n, M l.succ
  have hB : 0 ≤ B := Finset.prod_nonneg (fun _ _ => hM _)
  have hInj (y : I) : Function.Injective (fun u => e y u 0) := by
    intro u v h
    simpa only [hPin] using congrArg anchor h
  let major (y : I × Pt) := (‖w y.1‖ * B) * F 0 (e y.1 y.2 0)
  have hMaj (y : I × Pt) : 0 ≤ major y :=
    mul_nonneg (mul_nonneg (norm_nonneg _) hB) (norm_nonneg _)
  have hMass : Summable major := by
    apply (summable_prod_of_nonneg hMaj).mpr
    constructor
    · intro y
      change Summable (fun u => (‖w y‖ * B) * F 0 (e y u 0))
      exact ((hF 0).comp_injective (hInj y)).mul_left (‖w y‖ * B)
    · refine (hw.mul_right (B * M 0)).of_nonneg_of_le (fun y => tsum_nonneg fun u => hMaj (y,u)) ?_
      intro y
      have h := tsum_comp_le_tsum_of_inj (hF 0) (fun u => norm_nonneg _) (hInj y)
      change (∑' u, F 0 (e y u 0)) ≤ M 0 at h
      dsimp only [major]
      rw [tsum_mul_left, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) hB)
  apply hMass.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro y
  simp only [norm_mul, norm_prod, Fin.prod_univ_succ]
  unfold major
  change ‖w y.1‖ * (F 0 (e y.1 y.2 0) * ∏ l : Fin n, F l.succ (e y.1 y.2 l.succ)) ≤ _
  rw [mul_comm (F 0 _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hLe _ _))
    (norm_nonneg _)) (norm_nonneg _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
