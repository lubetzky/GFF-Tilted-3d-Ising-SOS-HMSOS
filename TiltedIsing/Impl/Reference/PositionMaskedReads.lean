-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.RecursiveShellReadout
import Mathlib.Tactic

/-! # Masked reads from masked coordinates

The receiving projection is diagonal in the monomial basis with
eigenvalues `0` and `1`. A row series therefore has the receiving
readout of a target under every invariant linear test as soon as it has
it under every invariant basis coordinate. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem coord_receivingProjection (c L : ℝ) (j : ℕ) (u : Finset (Fin (4*irDim c L))) :
    ∃ μ : ℂ, (μ = 0 ∨ μ = 1) ∧ ∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L j Z) =
      μ * (basis _).coord u Z := by
  classical
  have hMask : ∃ mask : Fin (4*irDim c L) → ℂ,
      nativeReceivingLowModeProjection c L j = torus mask ∧ ∀ i, mask i = 0 ∨ mask i = 1 := by
    unfold nativeReceivingLowModeProjection
    exact ⟨_, rfl, fun i => by dsimp only; split_ifs <;> simp [em']⟩
  obtain ⟨mask, hQ, h01⟩ := hMask
  refine ⟨∏ i ∈ u, mask i, ?_, fun Z => ?_⟩
  · by_cases h : ∃ i ∈ u, mask i = 0
    · obtain ⟨i, hi, h0⟩ := h
      exact Or.inl (Finset.prod_eq_zero hi h0)
    · refine Or.inr (Finset.prod_eq_one fun i hi => ?_)
      exact (h01 i).resolve_left fun h0 => h ⟨i, hi, h0⟩
  · rw [hQ, Module.Basis.coord_apply, repr_torus, Module.Basis.coord_apply]

/-- **Masked reads from masked coordinates.** If a row series reads out
to a target under every basis coordinate invariant under the receiving
projection, it has the receiving readout of that target under every
invariant linear test. -/
theorem hasSum_maskedRead_of_maskedCoordinates
    {ι : Type*} (c L : ℝ) (j : ℕ) (rows : ι → Alg (irDim c L)) (X : Alg (irDim c L))
    (h : ∀ u : Finset (Fin (4*irDim c L)),
      (∀ Z, (basis _).coord u (nativeReceivingLowModeProjection c L j Z) = (basis _).coord u Z) →
      HasSum (fun l => (basis _).coord u (rows l)) ((basis _).coord u X)) :
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
      (∀ Z, read (nativeReceivingLowModeProjection c L j Z) = read Z) →
      HasSum (fun l => read (rows l)) (read (nativeReceivingLowModeProjection c L j X)) := by
  classical
  intro read hRead
  let Q := nativeReceivingLowModeProjection c L j
  let b := basis (irDim c L)
  have hExpand (Z : Alg (irDim c L)) : read (Q Z) = ∑ u, b.coord u (Q Z) * read (b u) := by
    conv_lhs => rw [← b.sum_repr (Q Z)]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  have hRows (l : ι) : read (rows l) = ∑ u, b.coord u (Q (rows l)) * read (b u) := by
    rw [← hExpand, hRead]
  simp only [hRows]
  rw [hExpand]
  refine hasSum_sum fun u _ => ?_
  obtain ⟨μ, hμ, hcoord⟩ := coord_receivingProjection c L j u
  simp only [Q, b, hcoord]
  rcases hμ with rfl | rfl
  · simp only [zero_mul]
    exact hasSum_zero
  · have hu : ∀ Z, b.coord u (Q Z) = b.coord u Z := fun Z => by
      simp only [Q, b, hcoord, one_mul]
    simp only [one_mul]
    exact (h u hu).mul_right _

end TiltedIsing.Impl.Reference.Packet7R1
