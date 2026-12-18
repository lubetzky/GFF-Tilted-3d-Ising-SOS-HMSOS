-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalContactTranslation

/-! # A finite-prefix price for the regenerated physical source table -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- At a finite depth, a single constant controls every spatial translate
of each of the three physical source columns, including mixed contacts. -/
theorem packet8RouteBPhysical_sourcePrice_through_depth
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ J, ∀ e v u,
      ‖(packet8NativeRunYPhysical T).source j e v u‖ ≤ B := by
  let price (a : Fin J × Fin 3 × Fin 2 × Fin 2) :=
    ‖packet8NativeRunYContact T (a.1.val + 1) (0,a.2.1) a.2.2.1 a.2.2.2‖
  let B := ∑ a, price a
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨B,hB,?_⟩
  rintro (_ | j) hj ⟨z,r⟩ v u
  · exact norm_zero.trans_le hB
  · change ‖(packet8NativeRunY T).source (j + 1) (z,r) v u‖ ≤ B
    rw [packet8NativeRunY_source_succ, packet8NativeRunYContact_eq_origin_mul_character,
      norm_mul, renormalizedLatticeCharacter_norm, mul_one]
    let a : Fin J × Fin 3 × Fin 2 × Fin 2 := (⟨j, by omega⟩,r,v,u)
    exact Finset.single_le_sum (f := price) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
