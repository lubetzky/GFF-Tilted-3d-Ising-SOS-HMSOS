-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFrozenEnergy

/-! # Both stage excesses of a lifted history

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The relative energies of the two lifted configurations
are exactly the two frozen Ising energy differences of the actual history.
The inner comparison uses the actual lifted intermediate configuration.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Lifting an actual history preserves `E₁` and `E₂` separately, with the
source frozen torus energy on the right and the complete finite-modification
bond sums on the plane on the left. -/
theorem sosSmallLocality_historyLiftStates_stageEnergy
    {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S T : Set Cube) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (h : SosEmbeddedHistory φ hφ S) :
    (∑' b : Bond, sosLocalityBondWeight
        (sosSmallLocality_historyLiftStates h).1.1 φ.1 b) =
      (TiltedIsing.isingEnergy n h.1.intermediate : ℤ) - TiltedIsing.isingEnergy n φ.1 ∧
    (∑' b : Bond, sosLocalityBondWeight
        (sosSmallLocality_historyLiftStates h).2.1
        (sosSmallLocality_historyLiftStates h).1.1 b) =
      (TiltedIsing.isingEnergy n h.1.finalSurface : ℤ) -
        TiltedIsing.isingEnergy n h.1.intermediate := by
  let f := sosSmallLocality_surfaceSpin φ
  let π : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂ := QuotientAddGroup.mk
  let E := LocalCopy.equiv π f S (hT.mono hST)
  let baseQ : LocalCopy.QuotientState π f S := ⟨f, fun _ _ => rfl⟩
  let baseL := E.symm baseQ
  have hbase : baseL.1 = φ.1 := by
    funext c
    change (if c ∈ S then f (π c) else f (π c)) = φ.1 c
    split_ifs <;> rfl
  have hbaseCopy : LocalCopy.copy π f S baseL = baseQ := E.apply_symm_apply baseQ
  have hcopy := sosSmallLocality_historyLiftStates_copy (hT.mono hST) h
  have hH := congrArg Prod.fst hcopy
  have hF := congrArg Prod.snd hcopy
  change LocalCopy.copy π f S (sosSmallLocality_historyLiftStates h).1 =
    (sosSmallLocality_historyQuotientStates h).1 at hH
  change LocalCopy.copy π f S (sosSmallLocality_historyLiftStates h).2 =
    (sosSmallLocality_historyQuotientStates h).2 at hF
  have he₁ := sosSmallLocality_relativeBondEnergy_copy n Θ₁ Θ₂ f S T hST hT hnb
    (sosSmallLocality_historyLiftStates h).1 baseL
  have he₂ := sosSmallLocality_relativeBondEnergy_copy n Θ₁ Θ₂ f S T hST hT hnb
    (sosSmallLocality_historyLiftStates h).2 (sosSmallLocality_historyLiftStates h).1
  rw [hH, hbaseCopy, hbase] at he₁
  rw [hF, hH] at he₂
  exact ⟨he₁.symm.trans (sosSmallLocality_orbitBondWeight_tsum n Θ₁ Θ₂
      ⟨h.1.intermediate, h.1.intermediatePeriodic⟩ φ),
    he₂.symm.trans (sosSmallLocality_orbitBondWeight_tsum n Θ₁ Θ₂
      ⟨h.1.finalSurface, h.1.finalPeriodic⟩ ⟨h.1.intermediate, h.1.intermediatePeriodic⟩)⟩

end
end TiltedIsing.Impl.Sos
end
