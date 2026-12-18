-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapContact
public import TiltedIsing.Impl.Interface.InterfaceBallKeep
import TiltedIsing.Impl.Interface.QuotientCrossingCarrier
import TiltedIsing.Impl.Interface.InterfaceBallBox

/-! # Contact weights from a common diagonal reference patch

For contact terms in the restricted kernel, use the full diagonal fibers
of the reference. Their spins are fixed by the crossing face over the
corresponding black triangle, at every height (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; eq. (6.35) [`eq:interface-perturbed-restricted-kernel`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

private theorem chartDiagonalBond_endpoints_le_or_ge (p : HexCoord) (k z : ℤ) (j i : Fin 3) :
    let b := diagonalFiberBond (blackVertex p) k j
    let d := diagonalFiberBond (blackVertex p) z i
    (d.1 ≤ b.1 ∨ b.1 + TiltedIsing.unitVec b.2 ≤ d.1) ∧
    (d.1 + TiltedIsing.unitVec d.2 ≤ b.1 ∨
      b.1 + TiltedIsing.unitVec b.2 ≤ d.1 + TiltedIsing.unitVec d.2) := by
  intro b d
  dsimp only [b, d]
  fin_cases j <;> fin_cases i <;>
    simp [diagonalFiberBond, diagonalFiberCube, diagonalFiberOffset, diagonalFiberAxis,
      blackVertex, TiltedIsing.unitVec, Prod.le_def] <;> omega

/-- The reference spin at either end of a contact bond is read along the
diagonal staircase through its incident black triangle. A common crossing
face on this staircase fixes the two spins, including at arbitrary heights. -/
theorem interfaceReference_bond_eq_of_common_diagonal_faces
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (Z : Set HexVertex)
    (hcommon : ∀ q ∈ orientedReferenceFaces φ.1, (plaquetteEdge q.1.1 q.1.2).1 ∈ Z →
      q ∈ orientedReferenceFaces ψ.1)
    (g : Bond) (hg : (plaquetteEdge g.1 g.2).1 ∈ Z) :
    φ.1 g.1 = ψ.1 g.1 ∧
      φ.1 (g.1 + TiltedIsing.unitVec g.2) = ψ.1 (g.1 + TiltedIsing.unitVec g.2) := by
  let v := (plaquetteEdge g.1 g.2).1
  have hvcolor : v = blackVertex v.1 := by
    rcases g with ⟨x, i⟩
    fin_cases i <;> rfl
  obtain ⟨d, i, hd₁, hd₂, hv⟩ := interfaceReference_triangle_cover φ hφ v
  have hblack : v = (plaquetteEdge d i).1 := by
    rcases hv with h | h
    · exact h
    · rw [hvcolor] at h
      have hcolor := congrArg Prod.snd h
      fin_cases i <;> simp [plaquetteEdge, blackVertex, whiteVertex] at hcolor
  have hd : ((d, i), true) ∈ orientedReferenceFaces φ.1 := ⟨by
    change φ.1 d ≠ φ.1 (d + TiltedIsing.unitVec i)
    rw [hd₁, hd₂]
    decide, hd₁⟩
  have hm := periodicReference_monotone3 φ hφ
  have hm' := periodicReference_monotone3 ψ hψ
  obtain ⟨hd₁', hd₂'⟩ := orientedReferenceFace_occupied hm'
    (hcommon ((d, i), true) hd (hblack ▸ hg))
  obtain ⟨⟨k, j⟩, hk, _⟩ := diagonalFiberBond_unique_black_incidence (d, i)
  obtain ⟨⟨z, l⟩, hz, _⟩ := diagonalFiberBond_unique_black_incidence g
  change diagonalFiberBond (plaquetteEdge d i).1 k j = (d, i) at hk
  change diagonalFiberBond v z l = g at hz
  have hkc : diagonalFiberBond (blackVertex v.1) k j = (d, i) :=
    (congrArg (fun w => diagonalFiberBond w k j) (hvcolor.symm.trans hblack)).trans hk
  have hzc : diagonalFiberBond (blackVertex v.1) z l = g :=
    (congrArg (fun w => diagonalFiberBond w z l) hvcolor.symm).trans hz
  have he := chartDiagonalBond_endpoints_le_or_ge v.1 k z j l
  dsimp only at he
  rw [hkc, hzc] at he
  have agree (x : Cube) (hx : x ≤ d ∨ d + TiltedIsing.unitVec i ≤ x) : φ.1 x = ψ.1 x := by
    rcases hx with h | h
    · exact (hm.downward _ _ h hd₁).trans (hm'.downward _ _ h hd₁').symm
    · have vac {σ : Cube → Bool} (hσ : Monotone3 σ)
          (hσ₀ : σ (d + TiltedIsing.unitVec i) = false) : σ x = false := by
        cases hz' : σ x
        · rfl
        · have ht := hσ.downward _ _ h hz'
          rw [hσ₀] at ht
          contradiction
      exact (vac hm hd₂).trans (vac hm' hd₂').symm
  exact ⟨agree _ he.1, agree _ he.2⟩

/-- Carrier triangles inside a common patch give equal planar history
weights. The carrier plaquette height is unrestricted. -/
theorem interfacePlanarSwap_weight_eq_of_carrier_triangles
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (keep : U.family.Label none → Prop)
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1) (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (H : InterfacePlanarPatternHistory (planarHistory_reference φ hφ) P)
    (Z : Set HexVertex)
    (hcommon : ∀ q ∈ orientedReferenceFaces φ.1, (plaquetteEdge q.1.1 q.1.2).1 ∈ Z →
      q ∈ orientedReferenceFaces ψ.1)
    (hcarrier : ∀ x, keep x → U.projectedCarrier none x ⊆ Z) :
    interfacePerturbedPlanarHistoryWeight U β keep (interfacePlanarSwap_equiv
      (planarHistory_reference φ hφ) (planarHistory_reference ψ hψ) P hφP hψP H).1 =
      interfacePerturbedPlanarHistoryWeight U β keep H.1 := by
  apply interfacePlanarSwap_weight_eq_of_reference_agreement
  intro x hx p hp
  exact interfaceReference_bond_eq_of_common_diagonal_faces φ hφ ψ hψ Z hcommon
    (U.family.planarPlaquetteEquiv p)
    (hcarrier x hx ⟨p, hp, by simp [projectedPlaquetteTriangles]⟩)

end
end TiltedIsing.Impl.Interface
