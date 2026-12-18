-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.LocalFieldBorel
import Mathlib.Topology.Algebra.Module.Basic

public section

open Topology TopologicalSpace

namespace TiltedIsing.V2

private abbrev Mode := (ℤ × ℤ) × Bool
private abbrev ModeArray := lp (fun _ : Mode => ℝ) 2

instance instSeparableSpaceModeArray : SeparableSpace (lp (fun _ : (ℤ × ℤ) × Bool => ℝ) 2) := by
  rw [← isSeparable_univ_iff]
  let S : Set ModeArray := Set.range fun i : Mode => lp.single 2 i (1 : ℝ)
  have hS : IsSeparable S := (Set.countable_range _).isSeparable
  have hspan : IsSeparable (Submodule.span ℝ S : Set ModeArray) := hS.span
  refine hspan.closure.mono ?_
  intro f _
  have hf := lp.hasSum_single (E := fun _ : Mode => ℝ) (p := 2) (by norm_num) f
  refine mem_closure_of_tendsto hf (Filter.Eventually.of_forall fun t => ?_)
  refine Submodule.sum_mem _ fun i _ => ?_
  have he : lp.single 2 i (f i) = (f i) • (lp.single 2 i (1 : ℝ) : ModeArray) := by
    rw [← lp.single_smul]
    simp
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

instance instPolishSpaceLocalField (s : ℝ) (χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ) :
    PolishSpace (LocalField s χ) :=
  (isClosed_closure (X := WindowArrays)).polishSpace

end TiltedIsing.V2
