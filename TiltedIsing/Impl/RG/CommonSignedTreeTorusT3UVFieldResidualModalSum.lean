-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualModalWedge

/-! # Sum the two orientations of each diagonal receiving mode -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "M[" T "]" => Fin 4 × AddChar Q[T] ℂ

/-- Index the two ordered quadratic words that can contribute to each
diagonal mode. The grid's character is used in both slots. -/
@[expose] def physicalT3UVResidualModeWord {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (i : Fin G.modes) (reverse : Bool) :
    Fin 2 → M[T] :=
  let b := (jetBlackLabel (G.grid i).1, (G.grid i).2)
  let w := (jetWhiteLabel (G.grid i).1, (G.grid i).2)
  if reverse then ![w,b] else ![b,w]

private theorem residual_modeWord_injective {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) :
    Function.Injective (fun z : Fin G.modes × Bool => physicalT3UVResidualModeWord G z.1 z.2) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have h₀ := congrFun h 0
  have hW : ∀ (i : Fin G.modes) (b : Bool),
      ((physicalT3UVResidualModeWord G i b) 0).1.val =
        2 * (G.grid i).1.val + b.toNat := by
    intro k d
    cases d <;> simp [physicalT3UVResidualModeWord, jetBlackLabel, jetWhiteLabel]
  have hLabels := congrArg (fun m : M[T] => m.1.val) h₀
  simp only [hW] at hLabels
  have hB : b = c := by
    cases b <;> cases c <;> simp_all only [Bool.toNat_false, Bool.toNat_true] <;> omega
  subst c
  have hFlavor : (G.grid i).1 = (G.grid j).1 := by
    apply Fin.ext
    omega
  have hChar : (G.grid i).2 = (G.grid j).2 := by
    cases b <;> simpa only [physicalT3UVResidualModeWord, Bool.false_eq_true, Bool.true_eq,
      ite_true, ite_false, Matrix.cons_val_zero] using congrArg Prod.snd h₀
  have hi : i = j := G.grid.injective (Prod.ext hFlavor hChar)
  exact Prod.ext hi rfl

/-- Once the projected modal summands are supported on the two orders
of each diagonal word, the two half coefficients assemble to one
deterministic quadratic. -/
theorem physicalT3_uvPlanarResidual_sum_modeWords
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (f : (Fin 2 → M[T]) → Algebra G.modes) (c : Fin G.modes → ℂ)
    (hOther : ∀ a, (¬ ∃ i b, a = physicalT3UVResidualModeWord G i b) → f a = 0)
    (hDiag : ∀ i b, f (physicalT3UVResidualModeWord G i b) = (c i / 2) • pair i i) :
    (∑ a, f a) = bilinearForm G.modes (Matrix.diagonal c) := by
  let e (z : Fin G.modes × Bool) := physicalT3UVResidualModeWord G z.1 z.2
  have hRestrict : (∑ a, f a) = ∑ a ∈ Finset.univ.image e, f a := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hOther a ?_
    rintro ⟨i,b,rfl⟩
    exact ha (Finset.mem_image_of_mem e (Finset.mem_univ (i,b)))
  rw [hRestrict, Finset.sum_image (fun _ _ _ _ h => residual_modeWord_injective G h),
    Fintype.sum_prod_type]
  have hRead : bilinearForm G.modes (Matrix.diagonal c) = ∑ i, c i • pair i i := by
    unfold bilinearForm
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [Matrix.diagonal_apply_eq]
    · intro j _ hji
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), zero_smul]
    · simp
  rw [hRead]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, hDiag, Fintype.sum_bool, ← add_smul, add_halves]

end TiltedIsing.Impl.RG.Packet3
