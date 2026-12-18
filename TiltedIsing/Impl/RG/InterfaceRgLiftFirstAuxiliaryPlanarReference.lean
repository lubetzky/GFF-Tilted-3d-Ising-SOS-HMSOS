-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryEnlargedPattern
public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPlanarBridge
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRowEnlargement

/-! # A proper planar reference extending a finite auxiliary patch -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def coordSum (c : Cube) : ℤ := c.1 + c.2.1 + c.2.2

private theorem coordSum_sub_unit (c : Cube) (i : Fin 3) :
    coordSum (c - TiltedIsing.unitVec i) = coordSum c - 1 := by
  fin_cases i <;> simp [coordSum, TiltedIsing.unitVec, Prod.sub_def] <;> omega

private theorem coordSum_set (c : Cube) (i : Fin 3) (z : ℤ) :
    coordSum (setCubeCoord c i z) = coordSum (setCubeCoord c i 0) + z := by
  fin_cases i <;> simp [coordSum, setCubeCoord] <;> omega

private def boundedReferenceSpin (σ : Cube → Bool) (L : ℤ) (c : Cube) : Bool :=
  if coordSum c ≤ -L then true else if coordSum c ≤ L then σ c else false

private theorem boundedReferenceSpin_monotone (σ : Cube → Bool) (hσ : Monotone3 σ) (L : ℤ) :
    Monotone3 (boundedReferenceSpin σ L) := by
  intro c i h
  unfold boundedReferenceSpin at h ⊢
  rw [coordSum_sub_unit]
  by_cases hl : coordSum c ≤ -L
  · exact ite_eq_left (by omega)
  · by_cases hu : coordSum c ≤ L
    · have hc : σ c = true := by simpa only [ite_eq_right hl, ite_eq_left hu] using h
      by_cases hlow : coordSum c - 1 ≤ -L
      · exact ite_eq_left hlow
      · rw [ite_eq_right hlow, ite_eq_left (show coordSum c - 1 ≤ L by omega)]
        exact hσ c i hc
    · have he : False := by simpa only [ite_eq_right hl, ite_eq_right hu, Bool.false_eq_true] using h
      exact he.elim

private theorem boundedReferenceSpin_ends (σ : Cube → Bool) (L : ℤ) (hL : 0 ≤ L) (i : Fin 3) :
    HasFiberEnds i (boundedReferenceSpin σ L) := by
  intro c
  let l := coordSum (setCubeCoord c i 0)
  refine ⟨⟨-L - l, ?_⟩, ⟨L - l + 1, ?_⟩⟩
  · intro z hz
    change boundedReferenceSpin σ L (setCubeCoord c i z) = true
    rw [boundedReferenceSpin, coordSum_set]
    exact ite_eq_left (show l + z ≤ -L by omega)
  · intro z hz
    change boundedReferenceSpin σ L (setCubeCoord c i z) = false
    rw [boundedReferenceSpin, coordSum_set]
    rw [ite_eq_right (show ¬ l + z ≤ -L by omega), ite_eq_right (show ¬ l + z ≤ L by omega)]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], For any auxiliary
-- reference and finite cube window there is a proper planar reference
-- agreeing on the whole window. Properness includes all three fibre ends.
/-- Extend any finite patch of an auxiliary matching spin reference to a
proper planar reference, even if an original cylinder direction is frozen. -/
theorem auxiliaryLiftFirst_exists_planarReference
    (S : InterfaceMatchingSector) (D : Set Cube) (hD : D.Finite) :
    ∃ φ : PlanarFootprintReference, Set.EqOn φ.spin (auxiliaryReference S) D := by
  obtain ⟨k, hk⟩ := (hD.image (fun c => |coordSum c|)).bddAbove
  let L := max k 0 + 1
  have hL : 0 ≤ L := by dsimp [L]; omega
  let σ := auxiliaryReference S
  refine ⟨⟨boundedReferenceSpin σ L,
    boundedReferenceSpin_monotone σ (matchingSurface_monotone S.planeMatching) L,
    boundedReferenceSpin_ends σ L hL⟩, ?_⟩
  intro c hc
  have hb : |coordSum c| ≤ k := hk ⟨c, hc, rfl⟩
  have hu := abs_le.mp hb
  change boundedReferenceSpin σ L c = σ c
  unfold boundedReferenceSpin
  rw [ite_eq_right (show ¬ coordSum c ≤ -L by dsimp [L]; omega),
    ite_eq_left (show coordSum c ≤ L by dsimp [L]; omega)]

private theorem line_spin_eq_of_face (σ τ : Cube → Bool) (hσ : Monotone3 σ) (hτ : Monotone3 τ)
    (v : HexVertex) (b : Bond) (c : Cube)
    (hb : v ∈ projectedPlaquetteTriangles b) (hc : v ∈ cubeProjectionTriangles c)
    (hσb : IsSurfacePlaquette σ b.1 b.2) (hτb : IsSurfacePlaquette τ b.1 b.2) :
    σ c = τ c := by
  obtain ⟨k, hk⟩ := (projectedPlaquette_mem_iff_lineBond v b).mp hb
  obtain ⟨j, hj⟩ := (cubeProjection_mem_iff_lineCube v c).mp hc
  have h0 : diagonalLineCube v k = b.1 := congrArg Prod.fst hk
  have h1 : diagonalLineCube v (k + 1) = b.1 + TiltedIsing.unitVec b.2 := by
    rw [← diagonalLineBond_target, hk]
  have value (f : Cube → Bool) (hf : Monotone3 f) (hfb : IsSurfacePlaquette f b.1 b.2) :
      f c = decide (j ≤ k) := by
    rw [← hj]
    have anti := diagonalLine_reference_antitone f hf v
    by_cases h : j ≤ k
    · rw [decide_eq_true h]
      have htrue : f (diagonalLineCube v k) = true := (congrArg f h0).trans hfb.1
      exact anti h htrue
    · rw [decide_eq_false (by exact h)]
      cases he : f (diagonalLineCube v j)
      · rfl
      · have bad := anti (show k + 1 ≤ j by omega) he
        change f (diagonalLineCube v (k + 1)) = true at bad
        rw [h1, hfb.2] at bad
        cases bad
  exact (value σ hσ hσb).trans (value τ hτ hτb).symm

/-- The finite tile lift of a trivial-stabilizer torus pattern has a
proper planar continuation agreeing on every cube whose projection meets it. -/
theorem auxiliaryLiftFirst_exists_planarReference_on_component
    (S : InterfaceMatchingSector)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) (root : P.liftSupport)
    (htrivial : P.componentStabilizer root = ⊥) :
    ∃ φ : PlanarFootprintReference,
      ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c := by
  let W := P.liftComponent root
  let σ := auxiliaryReference S
  have face (v : W) : ∃ b : Bond, IsSurfacePlaquette σ b.1 b.2 ∧ v.val ∈ projectedPlaquetteTriangles b := by
    obtain ⟨q, ⟨hq, hv⟩, _⟩ := (auxiliaryMatchingSurface_perfect S).2 v.val
    obtain ⟨b, rfl⟩ := hq
    exact ⟨b.val, b.property, (mem_projectedPlaquetteTriangles_iff b.val v.val).mpr hv⟩
  choose b hb using face
  haveI : Finite W := (liftComponent_finite_of_trivial P root htrivial).to_subtype
  let D := Set.range (fun v : W => (b v).1) ∪
    Set.range (fun v : W => (b v).1 + TiltedIsing.unitVec (b v).2)
  have hD : D.Finite := (Set.finite_range _).union (Set.finite_range _)
  obtain ⟨φ, hφ⟩ := auxiliaryLiftFirst_exists_planarReference S D hD
  refine ⟨φ, fun c hc => ?_⟩
  obtain ⟨j, hj⟩ := hc
  let v : W := ⟨hexTri c j, hj⟩
  have hface : IsSurfacePlaquette φ.spin (b v).1 (b v).2 :=
    ⟨(hφ (Or.inl (Set.mem_range_self v))).trans (hb v).1.1,
      (hφ (Or.inr (Set.mem_range_self v))).trans (hb v).1.2⟩
  exact line_spin_eq_of_face φ.spin σ φ.monotone (matchingSurface_monotone S.planeMatching)
    v.val (b v) c (hb v).2 (hexTri_mem_projection c j) hface (hb v).1

end
end TiltedIsing.Impl.RG
