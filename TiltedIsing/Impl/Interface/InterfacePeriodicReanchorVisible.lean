-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceReanchoredChartWindowGeometry
public import TiltedIsing.Impl.Interface.InterfaceChartReanchorObservation

/-! # Visibility of the reanchored physical groups -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

private theorem reanchoredGroupVisible
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (O : Finset (QuotientHexVertex (diagonalLattice n a b)))
    (G : Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))) :
    interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O
      (mixedFamilyPattern (interfaceWitnessEnlargementAtReference U β)
        (G.image (Finset.image (fun z => z.diagonalTranslate K)))) ↔
    interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O
      (mixedFamilyPattern (interfaceWitnessEnlargementAtReference U β) G) := by
  unfold interfacePerturbedWindowVisible EnlargedGas.mixedFamilyPattern
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨q, ⟨_, ⟨D, hD, rfl⟩, hq⟩, v, hv, hO⟩
    rw [interfaceWitnessEnlargementAtReference_diagonalTranslate] at hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact ⟨p, ⟨D, hD, hp⟩, v, (interfaceDiagonalFaceEquiv_triangles n a b K p) ▸ hv, hO⟩
  · rintro ⟨p, ⟨D, hD, hp⟩, v, hv, hO⟩
    refine ⟨interfaceDiagonalFaceEquiv n a b K p, ⟨_, ⟨D, hD, rfl⟩, ?_⟩,
      v, (interfaceDiagonalFaceEquiv_triangles n a b K p).symm ▸ hv, hO⟩
    rw [interfaceWitnessEnlargementAtReference_diagonalTranslate]
    exact Finset.mem_map.mpr ⟨p, hp, rfl⟩

/-- An observation selects exactly the same actual regrouped components
after reanchoring the reference and all atoms. -/
theorem interfaceWindowObservation_diagonalTranslate_of_atoms
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (O : Finset (QuotientHexVertex (diagonalLattice n a b)))
    {W W' : Finset (InterfaceFaceOf n a b)}
    (X : InterfacePerturbedWindowHistories (interfaceWitnessEnlargementAtReference (φ := φ) (hφ := hφ) U β) W)
    (X' : InterfacePerturbedWindowHistories
      (interfaceWitnessEnlargementAtReference (φ := sosMixedLiftTranslateReference K φ)
        (hφ := sosMixedLiftTranslate_monotone K φ hφ) U β) W')
    (hX : X'.1.1 = X.1.1.image (fun z => z.diagonalTranslate K)) :
    interfacePerturbedWindowObservation (interfaceWitnessEnlargementAtReference U β)
        (interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O) X' =
      (interfacePerturbedWindowObservation (interfaceWitnessEnlargementAtReference U β)
        (interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b) O) X).image
          (Finset.image (Finset.image (fun z => z.diagonalTranslate K))) := by
  unfold interfacePerturbedWindowObservation
  rw [hX, interfacePerturbedRegroupedComponents_diagonalTranslate]
  ext G
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨D, hD, rfl⟩, hv⟩
    exact ⟨D, ⟨hD, (reanchoredGroupVisible U β K O D).mp hv⟩, rfl⟩
  · rintro ⟨D, ⟨hD, hv⟩, rfl⟩
    exact ⟨⟨D, hD, rfl⟩, (reanchoredGroupVisible U β K O D).mpr hv⟩

end
end TiltedIsing.Impl.Interface
