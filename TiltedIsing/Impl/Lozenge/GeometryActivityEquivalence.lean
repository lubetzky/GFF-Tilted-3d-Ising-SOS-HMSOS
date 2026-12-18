-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityEnergy

/-!
# Equivalence under a change of exterior reference

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: equality of the local reference columns gives an
energy-preserving equivalence of the actual constrained preimage sets.
This file isolates that equivalence from the geometric lift argument.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Restoring the original exterior is inverse on its one-step preimages. -/
theorem replaceDefectExterior_inverse (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ OneStepPreimages h D E) :
    replaceDefectExterior h D (replaceDefectExterior g D σ) = σ := by
  funext c
  by_cases hc : squareOfCube c ∈ D
  · simp [replaceDefectExterior, hc]
  · have ho := congrFun (oneStepPreimage_column_outside hσ hc) c.2.2
    change σ c = sosSpin h c at ho
    simpa [replaceDefectExterior, hc] using ho.symm

/-- The preimage equivalence for equal reference columns on D†,
with no assumption on the references outside D† (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
def hmsosPreimageEquivOfLocalEq (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), h x = g x)
    (hh : HMSOSLocalMonotonicity (sosSpin h)) (hg : HMSOSLocalMonotonicity (sosSpin g)) :
    HMSOSOneStepPreimages h D E ≃ HMSOSOneStepPreimages g D E where
  toFun σ := ⟨replaceDefectExterior g D σ.val,
    replaceDefectExterior_mem_of_local_eq h g D E σ.val σ.property heq hg⟩
  invFun τ := ⟨replaceDefectExterior h D τ.val,
    replaceDefectExterior_mem_of_local_eq g h D E τ.val τ.property
      (fun x hx => (heq x hx).symm) hh⟩
  left_inv σ := Subtype.ext (replaceDefectExterior_inverse h g D E σ.val σ.property.1)
  right_inv τ := Subtype.ext (replaceDefectExterior_inverse g h D E τ.val τ.property.1)

/-- The actual constrained counts are unchanged by replacing the exterior. -/
theorem hmsosPreimageCount_eq_of_local_eq (h g : Square → ℤ) (D : Finset Square) (E : ℕ)
    (heq : ∀ x ∈ nbhd1 (D : Set Square), h x = g x)
    (hh : HMSOSLocalMonotonicity (sosSpin h)) (hg : HMSOSLocalMonotonicity (sosSpin g)) :
    (HMSOSOneStepPreimages h D E).ncard = (HMSOSOneStepPreimages g D E).ncard := by
  exact Nat.card_congr (hmsosPreimageEquivOfLocalEq h g D E heq hh hg)

/-- The HMSOS activity is determined by the actual reference columns
on D† (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). The common-shift geometric recovery remains
separate from this helper. -/
theorem hmsosDefectActivity_eq_of_local_eq (φ ψ : PlanarFootprintReference)
    (β : ℝ) (D : Finset Square)
    (heq : ∀ x ∈ nbhd1 (D : Set Square),
      TiltedIsing.columnHeight φ.spin x = TiltedIsing.columnHeight ψ.spin x) :
    hmsosDefectActivity φ β D = hmsosDefectActivity ψ β D := by
  have hmono (ρ : PlanarFootprintReference) :
      HMSOSLocalMonotonicity (sosSpin (TiltedIsing.columnHeight ρ.spin)) := by
    have hgraph := footprintStack_graph ρ.spin ρ.monotone (ρ.ends 2)
    have he : sosSpin (TiltedIsing.columnHeight ρ.spin) = ρ.spin := by
      funext c
      exact (hgraph (c.1, c.2.1) c.2.2).symm
    rw [he]
    constructor <;> intro c
    · cases hc : ρ.spin (stepCube c 0)
      · simp
      · have hh := ρ.monotone (stepCube c 0) 0 hc
        have hs : stepCube c 0 - TiltedIsing.unitVec 0 = c := by
          ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
        rw [hs] at hh
        simp [hc, hh]
    · cases hc : ρ.spin (stepCube c 1)
      · simp
      · have hh := ρ.monotone (stepCube c 1) 1 hc
        have hs : stepCube c 1 - TiltedIsing.unitVec 1 = c := by
          ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
        rw [hs] at hh
        simp [hc, hh]
  unfold hmsosDefectActivity
  apply tsum_congr
  intro E
  rw [hmsosPreimageCount_eq_of_local_eq _ _ D E heq (hmono φ) (hmono ψ)]

end
end TiltedIsing.Impl.Lozenge
