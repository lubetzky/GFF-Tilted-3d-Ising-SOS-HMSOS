-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPairAllocation
import Mathlib.Tactic

/-! # Grouping source owners by their nonempty image -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- For a nonempty labelled source tuple, grouping owner assignments by
their image is exactly the sum over nonempty marked child sets. -/
theorem ownerSum_eq_nonemptyImage_fibres {m r : ℕ} (hm : 0 < m)
    (f : (Fin m → Fin r) → ℂ) :
    (∑ owner : Fin m → Fin r, f owner) =
      ∑ M ∈ (Finset.univ : Finset (Finset (Fin r))).filter Finset.Nonempty,
        ∑ owner ∈ (Finset.univ : Finset (Fin m → Fin r)).filter
          (fun owner => ∀ i, i ∈ M ↔ ∃ l, owner l = i), f owner := by
  classical
  let image (owner : Fin m → Fin r) : Finset (Fin r) := Finset.univ.image owner
  let marked : Finset (Finset (Fin r)) := Finset.univ.filter Finset.Nonempty
  have himage (owner : Fin m → Fin r) (M : Finset (Fin r)) :
      image owner = M ↔ ∀ i, i ∈ M ↔ ∃ l, owner l = i := by
    constructor
    · intro h i
      rw [← h]
      simp [image]
    · intro h
      ext i
      simp only [image, Finset.mem_image, Finset.mem_univ, true_and]
      exact (h i).symm
  have hmap (owner : Fin m → Fin r) (_ : owner ∈ Finset.univ) :
      image owner ∈ marked := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨owner ⟨0, hm⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, hm⟩, Finset.mem_univ _, rfl⟩
  have hfilter (M : Finset (Fin r)) :
      (Finset.univ.filter (fun owner : Fin m → Fin r => image owner = M)) =
        (Finset.univ.filter (fun owner : Fin m → Fin r =>
          ∀ i, i ∈ M ↔ ∃ l, owner l = i)) := by
    ext owner
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact himage owner M
  rw [← Finset.sum_fiberwise_of_maps_to hmap f]
  dsimp only [marked]
  apply Finset.sum_congr rfl
  intro M hM
  rw [hfilter]

/-- The rooted BBF expansion can be indexed by its nonempty marked child
set. Each owner fibre retains the original child factorials and forest row. -/
theorem connectedScalarRoot_owner_forest_expansion_by_image {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) {k : ℕ}
    (d : SourceRGVacuumColorDatum (k + 1)) (e : SourceWord) (hne : e ≠ []) :
    connectedScalarRoot g U e ⟨k, d⟩ =
      ((k + 1).factorial : ℂ)⁻¹ * ((e.length.factorial : ℕ) : ℂ)⁻¹ *
        ∑ M ∈ (Finset.univ : Finset (Finset (Fin (k + 1)))).filter Finset.Nonempty,
          ∑ owner ∈ (Finset.univ : Finset (Fin e.length → Fin (k + 1))).filter
            (fun owner => ∀ i, i ∈ M ↔ ∃ l, owner l = i),
            (∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ)) *
              (jetKernelOneStepDatumNormalization d.family *
                ∑' z, sourceRGVacuumForestRow g d
                  (fun i => U (subword e owner i)) z) := by
  classical
  rw [connectedScalarRoot_owner_forest_expansion g U d e hne]
  have hlen : e.length ≠ 0 := by
    intro h
    cases e with
    | nil => exact hne rfl
    | cons a es => simp at h
  have hm : 0 < e.length := Nat.pos_of_ne_zero hlen
  let row (owner : Fin e.length → Fin (k + 1)) :=
    (∏ i, (((subword e owner i).length.factorial : ℕ) : ℂ)) *
      (jetKernelOneStepDatumNormalization d.family *
        ∑' z, sourceRGVacuumForestRow g d (fun i => U (subword e owner i)) z)
  have hgroup := ownerSum_eq_nonemptyImage_fibres hm row
  exact congrArg (fun z : ℂ =>
    ((k + 1).factorial : ℂ)⁻¹ * ((e.length.factorial : ℕ) : ℂ)⁻¹ * z) hgroup

end TiltedIsing.Impl.RG.Packet3

end
