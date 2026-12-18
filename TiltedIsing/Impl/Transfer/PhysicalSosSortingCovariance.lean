-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosTwoStageVolume
public import TiltedIsing.Impl.Transfer.PhysicalSosVolumeTranslation
import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Common translation covariance of the complete SOS history.
All three heights transform by the same physical
translation and the same additive constant.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris

private theorem occupied_translate (S : ℤ × ℤ → ℤ) (v : ℤ × ℤ × ℤ) :
    occupiedCubeConfiguration (physicalHmsosTranslate v S) =
      fun c => occupiedCubeConfiguration S (c-v) := by
  funext c
  simp only [occupiedCubeConfiguration, physicalHmsosTranslate, Prod.fst_sub, Prod.snd_sub]
  apply Bool.decide_congr
  omega

private theorem columnHeight_translate (σ : Cube → Bool) (hσ : HasFiberEnds 2 σ)
    (v : Cube) :
    TiltedIsing.columnHeight (fun c => σ (c-v)) =
      physicalHmsosTranslate v (TiltedIsing.columnHeight σ) := by
  funext x
  rw [← charge_column_eq_columnHeight _ x]
  change charge (fun z => σ (x.1-v.1,x.2-v.2.1,z-v.2.2)) =
    TiltedIsing.columnHeight σ (x.1-v.1,x.2-v.2.1) + v.2.2
  have he := charge_shift (fiber 2 σ (x.1-v.1,x.2-v.2.1,0))
    (hσ _) v.2.2
  rw [charge_column_eq_columnHeight σ (x.1-v.1,x.2-v.2.1)] at he
  exact he

/-- A sorting step, read as a physical height, commutes with every common
translation on the unrestricted periodic SOS carrier. -/
theorem physicalSosSortHeight_translate (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂)
    (i : Fin 3) (v : Cube) :
    TiltedIsing.columnHeight (tetris i
      (occupiedCubeConfiguration (physicalHmsosTranslate v S))) =
      physicalHmsosTranslate v
        (TiltedIsing.columnHeight (tetris i (occupiedCubeConfiguration S))) := by
  obtain ⟨M,hcfg⟩ := SosSorting.physicalSosSlab n Θ₁ Θ₂ S hS
  have he := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M _ hcfg i
  have ht : tetris i (occupiedCubeConfiguration (physicalHmsosTranslate v S)) =
      fun c => tetris i (occupiedCubeConfiguration S) (c-v) := by
    rw [occupied_translate]
    funext c
    simpa only [sub_eq_add_neg] using tetris_translate i _ he (-v) c
  rw [ht]
  exact columnHeight_translate _
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M _
      (tetris_mem_tiltedConfigs n Θ₁ Θ₂ M _ hcfg i) 2) v

private theorem physicalSosT2Height_eq_singleSort (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂) :
    physicalSosT2Height S =
      TiltedIsing.columnHeight (tetris 1 (occupiedCubeConfiguration S)) := by
  obtain ⟨M,hcfg⟩ := SosSorting.physicalSosSlab n Θ₁ Θ₂ S hS
  have ha : AntitoneIn 2 (occupiedCubeConfiguration S) := by
    intro c
    change decide (c.2.2+1 < S (c.1,c.2.1)) ≤ decide (c.2.2 < S (c.1,c.2.1))
    by_cases hh : c.2.2+1 < S (c.1,c.2.1)
    · simp [hh, show c.2.2 < S (c.1,c.2.1) by omega]
    · simp [hh]
  unfold physicalSosT2Height
  rw [tetris_eq_self_of_antitone 2 _
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M _ hcfg 2) ha]

/-- The intermediate and reference heights of an SOS history both follow
the same translation and additive constant. -/
theorem physicalSosSorting_translate (n Θ₁ Θ₂ : ℕ+)
    (S : ℤ × ℤ → ℤ) (hS : S ∈ fGamma n Θ₁ Θ₂) (v : Cube) :
    physicalSosT2Height (physicalHmsosTranslate v S) =
        physicalHmsosTranslate v (physicalSosT2Height S) ∧
      physicalSosT1Height (physicalSosT2Height (physicalHmsosTranslate v S)) =
        physicalHmsosTranslate v (physicalSosT1Height (physicalSosT2Height S)) := by
  have hK := physicalSosTranslate_mem n Θ₁ Θ₂ S hS v
  have hH := (SosSorting.physicalSosSortedStages n Θ₁ Θ₂ S hS).1
  have htwo : physicalSosT2Height (physicalHmsosTranslate v S) =
      physicalHmsosTranslate v (physicalSosT2Height S) := by
    rw [physicalSosT2Height_eq_singleSort n Θ₁ Θ₂ _ hK,
      physicalSosT2Height_eq_singleSort n Θ₁ Θ₂ S hS]
    exact physicalSosSortHeight_translate n Θ₁ Θ₂ S hS 1 v
  refine ⟨htwo, ?_⟩
  rw [htwo]
  exact physicalSosSortHeight_translate n Θ₁ Θ₂ (physicalSosT2Height S) hH 0 v

end TiltedIsing.Impl.Transfer
