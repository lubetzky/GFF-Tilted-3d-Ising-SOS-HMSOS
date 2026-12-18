-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMarkedClosure
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicPresentationFatness

/-! # Changing the reference of a marked core

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] takes all constituent core closures in the containing
partial matching. This module transports open-core closures between
periodic references agreeing on the selected triangles.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- An incident matching edge is determined, up to endpoint order, by
its vertex and its periodic mate. -/
theorem periodicMatching_incident_edge {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) {e : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) (hM : M.val e.1 = edgeOrientation e.1 e.2)
    {v : HexVertex} (hv : v = e.1 ∨ v = e.2) :
    e = (v, M.mate v) ∨ e = (M.mate v, v) := by
  have hm := (periodicMatching_mate_of_edge M he hM).1
  rcases hv with rfl | rfl
  · exact Or.inl (by simp only [hm])
  · have hi := M.involutive e.1
    rw [hm] at hi
    exact Or.inr (by simp only [hi])

/-- Tiling closures of an open region agree when the periodic references
agree on the first closure's triangles. This uses actual selected tiles,
including their boundary, rather than agreement outside the core. -/
theorem quotientTilingClosureSupport_eq_of_agreement (n Θ₁ Θ₂ : ℕ+)
    (φ ψ : Set (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hψ : IsPerfectHoneycombMatching ψ)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (hN : ∀ e ∈ ψ, N.val e.1 = edgeOrientation e.1 e.2)
    (A : Set (FlatDiagonalTorus n Θ₁ Θ₂))
    (hA : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A))
    (hagree : ∀ v : HexVertex,
      quotientHex (diagonalLattice n Θ₁ Θ₂) v ∈ quotientTilingClosureSupport n Θ₁ Θ₂ φ A →
      M.val v = N.val v) :
    quotientTilingClosureSupport n Θ₁ Θ₂ φ A =
      quotientTilingClosureSupport n Θ₁ Θ₂ ψ A := by
  classical
  have hregion {e f : HexVertex × HexVertex}
      (h : e = f ∨ e = (f.2, f.1)) : lozengeRegion e = lozengeRegion f := by
    rcases h with rfl | rfl
    · rfl
    · exact Set.union_comm _ _
  have hpair {e f : HexVertex × HexVertex} {v : HexVertex}
      (he : e = (v, M.mate v) ∨ e = (M.mate v, v))
      (hf : f = (v, N.mate v) ∨ f = (N.mate v, v))
      (ha : M.val v = N.val v) : e = f ∨ e = (f.2, f.1) := by
    have hm : M.mate v = N.mate v := by
      exact congrArg (fun i => lozengeNeighbor v i) ha
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> simp [hm]
  have hforward {e : HexVertex × HexVertex}
      (he : e ∈ tilingClosure φ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A)) :
      ∃ f ∈ tilingClosure ψ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A),
        e = f ∨ e = (f.2, f.1) := by
    obtain ⟨f, ⟨hf, hvf⟩, _⟩ := hψ.2 e.1
    have hv : quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 ∈
        quotientTilingClosureSupport n Θ₁ Θ₂ φ A :=
      (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A _).mpr ⟨e.1,e,he,Or.inl rfl,rfl⟩
    have hp := hpair (periodicMatching_incident_edge M (hφ.1 e he.1) (hM e he.1) (Or.inl rfl))
      (periodicMatching_incident_edge N (hψ.1 f hf) (hN f hf) hvf) (hagree _ hv)
    exact ⟨f,⟨hf,by simpa only [hregion hp] using he.2⟩,hp⟩
  have hbackward {f : HexVertex × HexVertex}
      (hf : f ∈ tilingClosure ψ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A)) :
      ∃ e ∈ tilingClosure φ ((flatTorusProjection n Θ₁ Θ₂) ⁻¹' A),
        e = f ∨ e = (f.2, f.1) := by
    obtain ⟨_,x,hxf,hxA⟩ := (mem_tilingClosure_open_iff ψ hA f).mp hf
    obtain ⟨v,hv,hxv⟩ : ∃ v : HexVertex, (v = f.1 ∨ v = f.2) ∧ x ∈ triangleRegion v := by
      rcases hxf with hx | hx
      · exact ⟨f.1,Or.inl rfl,hx⟩
      · exact ⟨f.2,Or.inr rfl,hx⟩
    obtain ⟨e, ⟨he,hve⟩, _⟩ := hφ.2 v
    have hxe : x ∈ lozengeRegion e := by
      rcases hve with rfl | rfl
      · exact Or.inl hxv
      · exact Or.inr hxv
    have heA := (mem_tilingClosure_open_iff φ hA e).mpr ⟨he,x,hxe,hxA⟩
    have hvA := (mem_quotientTilingClosureSupport n Θ₁ Θ₂ φ A _).mpr ⟨v,e,heA,hve,rfl⟩
    exact ⟨e,heA,hpair (periodicMatching_incident_edge M (hφ.1 e he) (hM e he) hve)
      (periodicMatching_incident_edge N (hψ.1 f hf.1) (hN f hf.1) hv) (hagree _ hvA)⟩
  ext z
  simp only [mem_quotientTilingClosureSupport]
  constructor
  · rintro ⟨u,e,he,hu,hz⟩
    obtain ⟨f,hf,h⟩ := hforward he
    refine ⟨u,f,hf,?_,hz⟩
    rcases h with rfl | rfl
    · exact hu
    · exact hu.symm
  · rintro ⟨u,f,hf,hu,hz⟩
    obtain ⟨e,he,h⟩ := hbackward hf
    refine ⟨u,e,he,?_,hz⟩
    rcases h with rfl | rfl
    · exact hu
    · exact hu.symm

/-- The periodic mate commutes with quotient projection. -/
theorem periodicMatching_quotient_mate {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (v : HexVertex) :
    quotientHex L (M.mate v) = quotientNeighbor L (quotientHex L v) (M.val v) := by
  exact (quotientNeighbor_mk L v (M.val v)).symm

/-- A shared quotient edge fixes the periodic orientation at either of
its endpoint triangles. The positive physical periods distinguish all
three neighbors, so no lower bound on n is needed. -/
theorem periodicMatching_val_eq_of_common_projected_edge (n Θ₁ Θ₂ : ℕ+)
    (M N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    {e f : HexVertex × HexVertex}
    (he : honeycomb.Adj e.1 e.2) (hf : honeycomb.Adj f.1 f.2)
    (hM : M.val e.1 = edgeOrientation e.1 e.2)
    (hN : N.val f.1 = edgeOrientation f.1 f.2)
    (hproj : Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(e.1,e.2) =
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(f.1,f.2))
    {v : HexVertex}
    (hv : quotientHex (diagonalLattice n Θ₁ Θ₂) v = quotientHex (diagonalLattice n Θ₁ Θ₂) e.1 ∨
      quotientHex (diagonalLattice n Θ₁ Θ₂) v = quotientHex (diagonalLattice n Θ₁ Θ₂) e.2) :
    M.val v = N.val v := by
  let q := quotientHex (diagonalLattice n Θ₁ Θ₂)
  have hm := (periodicMatching_mate_of_edge M he hM).1
  have hn := (periodicMatching_mate_of_edge N hf hN).1
  have hm' : M.mate e.2 = e.1 := by simpa only [hm] using M.involutive e.1
  have hn' : N.mate f.2 = f.1 := by simpa only [hn] using N.involutive f.1
  have hm₁ := periodicMatching_quotient_mate M e.1
  have hm₂ := periodicMatching_quotient_mate M e.2
  have hn₁ := periodicMatching_quotient_mate N f.1
  have hn₂ := periodicMatching_quotient_mate N f.2
  rw [hm] at hm₁
  rw [hm'] at hm₂
  rw [hn] at hn₁
  rw [hn'] at hn₂
  rcases Sym2.eq_iff.mp hproj with h | h
  · rcases hv with hv | hv
    · apply quotientNeighbor_injective_positive n Θ₁ Θ₂ (q v)
      dsimp only [q]
      rw [M.property.1 v e.1 hv, N.property.1 v f.1 (hv.trans h.1), hv, ← hm₁, h.1, ← hn₁, h.2]
    · apply quotientNeighbor_injective_positive n Θ₁ Θ₂ (q v)
      dsimp only [q]
      rw [M.property.1 v e.2 hv, N.property.1 v f.2 (hv.trans h.2), hv, ← hm₂, h.2, ← hn₂, h.1]
  · rcases hv with hv | hv
    · apply quotientNeighbor_injective_positive n Θ₁ Θ₂ (q v)
      dsimp only [q]
      rw [M.property.1 v e.1 hv, N.property.1 v f.2 (hv.trans h.1), hv, ← hm₁, h.1, ← hn₂, h.2]
    · apply quotientNeighbor_injective_positive n Θ₁ Θ₂ (q v)
      dsimp only [q]
      rw [M.property.1 v e.2 hv, N.property.1 v f.1 (hv.trans h.2), hv, ← hm₂, h.2, ← hn₁, h.1]

/-- A constituent class can be closed in any periodic tiling containing
its actual lozenges. This discharges the common-reference requirement
in the proof of Lemma 4.12 [`lem:marked-union-envelopes`] instead of imposing it on the marked decomposition. -/
theorem PeriodicSixUnionPresentation.closure_eq_in_containing_tiling
    {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ s root)
    (ψ : Set (HexVertex × HexVertex)) (hψ : IsPerfectHoneycombMatching ψ)
    (N : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hN : ∀ e ∈ ψ, N.val e.1 = edgeOrientation e.1 e.2)
    (hsub : ∀ e ∈ p.tiles, ∃ a ∈ ψ,
      Sym2.map (quotientHex (diagonalLattice n Θ₁ Θ₂)) s(a.1,a.2) = e)
    (i : Fin 6) :
    TorusPatterns.lozengePatternSupport (p.classes i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ ψ
        (flatTorusBallUnion n Θ₁ Θ₂ (p.centers i : Set _) R) := by
  have hA : IsOpen ((flatTorusProjection n Θ₁ Θ₂) ⁻¹'
      flatTorusBallUnion n Θ₁ Θ₂ (p.centers i : Set _) R) :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_flatTorusBall n Θ₁ Θ₂ _ R).preimage continuous_quotient_mk'
  rw [p.closure_eq]
  apply quotientTilingClosureSupport_eq_of_agreement n Θ₁ Θ₂ p.tiling ψ p.perfect hψ
    p.periodic N p.agreement hN _ hA
  intro v hv
  rw [← p.closure_eq] at hv
  obtain ⟨e,he,hve⟩ := Finset.mem_biUnion.mp hv
  have het := p.subsets.1 i he
  obtain ⟨a,ha,hae⟩ := p.subset_tiling e het
  obtain ⟨b,hb,hbe⟩ := hsub e het
  apply periodicMatching_val_eq_of_common_projected_edge n Θ₁ Θ₂ p.periodic N
    (p.perfect.1 a ha) (hψ.1 b hb) (p.agreement a ha) (hN b hb) (hae.trans hbe.symm)
  rw [← hae] at hve
  simpa using hve

end
end TiltedIsing.Impl.Lozenge
end
