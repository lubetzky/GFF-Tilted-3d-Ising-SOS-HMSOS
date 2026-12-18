-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualWeightedMarkPair

/-! # Eligible labels on a common reference patch -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- On an actual common pattern, physical label transport gives a bijection
of the labels whose mark footprints lie in the pattern. -/
theorem interfaceMarkedGas_actualPattern_eligibleLabelEquiv
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (hp : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    ∃ e : {x : InterfaceContactLabelOf U hn M // interfaceMarkFaces U hn M x ⊆
          (interfaceMarkedGasData U hn M β t).pattern g} ≃
        {y : InterfaceContactLabelOf U hn N // interfaceMarkFaces U hn N y ⊆
          (interfaceMarkedGasData U hn M β t).pattern g},
      (∀ x, (e x).1 = interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2 x.1) ∧
      ∀ x, interfaceMarkFaces U hn M x.1 = interfaceMarkFaces U hn N (e x).1 := by
  let P := (interfaceMarkedGasData U hn M β t).pattern g
  have hM : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface M).1 := by
    intro q hq
    have h := interfaceMarkedGas_pattern_subset_patch U hn M β t g hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h
  have hN : (↑P : Set (InterfaceFaceOf n Θ₁ Θ₂)) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1 := by
    intro q hq
    have h := hp hq
    rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe] at h
    exact h
  let E := interfaceInputPhysicalCylinderLabelEquiv U hn M.1 N.1 M.2 N.2
  have hsub (x : InterfaceContactLabelOf U hn M) :
      interfaceMarkFaces U hn M x ⊆ P ↔ interfaceMarkFaces U hn N (E x) ⊆ P := by
    constructor
    · intro hx
      exact interfaceMarkedGas_actualMarkFaces_subset_commonPatch U hn M N x P hx hN
    · intro hy q hq
      rw [interfaceMarkedGas_actualMarkFaces_eq_projected] at hq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨v, hv, hvs⟩ := (Finset.mem_filter.mp hs).2
      obtain ⟨w, rfl⟩ := quotientHex_surjective (diagonalLattice n Θ₁ Θ₂) v
      have hw := interfaceReferenceTilingClosure_covers (sosPhysicalImageReference_monotone N)
        ({w} : Set HexVertex) (Set.mem_singleton w)
      obtain ⟨r, hr, hwr⟩ := hw
      let qN := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r
      have hrN : qN ∈ interfaceQuotientFaces n Θ₁ Θ₂ (interfaceReferenceSurface N).1 :=
        ⟨r, hr.1, rfl⟩
      have htri : quotientHex (diagonalLattice n Θ₁ Θ₂) w ∈
          interfaceQuotientPlaquetteTriangles qN.1 := by
        exact quotientHex_mem_interfaceQuotientPlaquetteTriangles r.1 w (by
          simpa [projectedPlaquetteTriangles] using hwr)
      have hqN : qN ∈ interfaceMarkFaces U hn N (E x) := by
        rw [interfaceMarkedGas_actualMarkFaces_eq_projected,
          interfaceMarkedGas_actualLabel_triangles_transport]
        exact Finset.mem_image.mpr ⟨⟨qN, hrN⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨_, hv, htri⟩⟩, rfl⟩
      have hqM := hM (hy hqN)
      have he : s.1 = qN := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (interfaceReferenceFaces_triangles_disjoint (sosPhysicalImageReference_monotone M)
            s.2 hqM hne) hvs htri
      simpa [he] using hy hqN
  let e : {x : InterfaceContactLabelOf U hn M // interfaceMarkFaces U hn M x ⊆ P} ≃
      {y : InterfaceContactLabelOf U hn N // interfaceMarkFaces U hn N y ⊆ P} :=
    E.subtypeEquiv hsub
  refine ⟨e, (fun _ => rfl), ?_⟩
  intro x
  exact (interfaceMarkedGas_actualMarkFaces_eq_commonPatch U hn M N x.1 P x.2 hM hN).symm

end
end TiltedIsing.Impl.Interface
