-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosSortingVolume
public import TiltedIsing.Impl.Transfer.PhysicalSosSorting

/-! # Both SOS sorting stages preserve the common volume.
Swapping the two physical axes reduces the inner
sorting stage to the unrestricted first-axis signed-spin-sum theorem.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris

private theorem volume_swap (n : ℕ+) (S : ℤ × ℤ → ℤ) :
    rootingVolume n (fun x => S (x.2,x.1)) = rootingVolume n S := by
  unfold rootingVolume
  exact Finset.sum_comm

/-- Both sorting maps preserve the same physical volume charge for every
periodic SOS height. -/
theorem physicalSosSorting_volume (n Θ₁ Θ₂ : ℕ+) (S : ℤ × ℤ → ℤ)
    (hS : S ∈ fGamma n Θ₁ Θ₂) :
    rootingVolume n S = rootingVolume n (physicalSosT2Height S) ∧
      rootingVolume n (physicalSosT2Height S) =
        rootingVolume n (physicalSosT1Height (physicalSosT2Height S)) := by
  have hp := SosSorting.physicalSosSortedStages n Θ₁ Θ₂ S hS
  have hc := SosSorting.physicalSosSorting_configurations n Θ₁ Θ₂ S hS
  have hswapS : (fun x : ℤ × ℤ => S (x.2,x.1)) ∈ fGamma n Θ₂ Θ₁ := by
    intro x
    exact ⟨(hS (x.2,x.1)).2, (hS (x.2,x.1)).1⟩
  have hswapH : (fun x : ℤ × ℤ => physicalSosT2Height S (x.2,x.1)) ∈
      fGamma n Θ₂ Θ₁ := by
    intro x
    exact ⟨(hp.1 (x.2,x.1)).2, (hp.1 (x.2,x.1)).1⟩
  have hswapConfig : rootingT1Config (fun x => S (x.2,x.1)) =
      occupiedCubeConfiguration (fun x => physicalSosT2Height S (x.2,x.1)) := by
    funext c
    exact congrFun hc.1.symm (c.2.1,c.1,c.2.2)
  have hv := SosVolume.physicalSosT1_volume_preserved n Θ₂ Θ₁ (fun x => S (x.2,x.1)) hswapS
    (fun x => physicalSosT2Height S (x.2,x.1)) hswapH hswapConfig
  rw [volume_swap,volume_swap] at hv
  refine ⟨hv, ?_⟩
  exact SosVolume.physicalSosT1_volume_preserved n Θ₁ Θ₂ (physicalSosT2Height S) hp.1
    (physicalSosT1Height (physicalSosT2Height S)) hp.2.1
    (by rw [rootingT1Config, hc.1]; exact hc.2.symm)

end TiltedIsing.Impl.Transfer
