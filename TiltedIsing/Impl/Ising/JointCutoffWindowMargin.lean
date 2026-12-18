-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffTranslateError
public import TiltedIsing.Impl.Ising.ContourKernelMixingTransport
public import TiltedIsing.Impl.Ising.ContourKernelLocalCarrier
public import TiltedIsing.Impl.Ising.RestrictedGasFiniteHeightImage
import Mathlib.Tactic

/-! # Geometric margin of a rooted window in the finite cylinder

This module proves the geometric statement used in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]
(proof of `prop:ising-joint-cutoff`, joint spin assertion): the root charge of a translate of
the interface lies between the extreme transitions of its column, whence a fixed window around
the rooted column is at quotient distance at least `c j_k - C_A` from the two cutoff slabs,
where `j_k` is the index of the translate in the interval of admissible translates. A radius-`r`
local contour around such a window cannot meet the slab boundary, hence lies in the finite-height
contour carrier.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Ising.MatchingCylinder
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The slope-uniform Lipschitz constant of the tilted height. -/
def jointWindowSlopeConstant (n Θ₁ Θ₂ : ℕ+) : ℝ :=
  1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)

theorem jointWindowSlopeConstant_pos (n Θ₁ Θ₂ : ℕ+) :
    1 ≤ jointWindowSlopeConstant n Θ₁ Θ₂ := by
  unfold jointWindowSlopeConstant
  have ha : 0 ≤ ((Θ₁ : ℕ) : ℝ) / (n : ℕ) := by positivity
  have hb : 0 ≤ ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := by positivity
  linarith

/-- The tilted height on the matching-sector quotient. -/
def matchingSectorTiltedHeight {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (x : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) : ℝ :=
  physicalQuotientTiltedHeight n Θ₁ Θ₂ ((physicalMatchingCubeEquiv M hM).symm x)

theorem matchingSectorTiltedHeight_mk {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (c : Cube) :
    matchingSectorTiltedHeight M hM (QuotientAddGroup.mk c) =
      interfaceTiltedHeight n Θ₁ Θ₂ c := by
  unfold matchingSectorTiltedHeight
  rw [physicalMatchingCubeEquiv_symm_mk, physicalQuotientTiltedHeight_mk]

/-- The tilted height is Lipschitz for the quotient `ℓ∞` metric, with the slope-uniform
constant (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem matchingSectorTiltedHeight_diff_le {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    {x y : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)} {r : ℕ}
    (hxy : matchingSectorDistanceWithin x y r) :
    |matchingSectorTiltedHeight M hM x - matchingSectorTiltedHeight M hM y| ≤
      jointWindowSlopeConstant n Θ₁ Θ₂ * r := by
  have hphys : matchingSectorDistanceWithin
      ((physicalMatchingCubeEquiv M hM).symm x)
      ((physicalMatchingCubeEquiv M hM).symm y) r := by
    apply (physicalMatchingDistanceWithin_iff M hM _ _ r).mp
    simpa using hxy
  exact physicalQuotientHeight_diff_le_of_distance n Θ₁ Θ₂ hphys

theorem matchingSectorDistanceWithin_trans {L : AddSubgroup Cube}
    {x y z : CubeClass L} {r s : ℕ}
    (hxy : matchingSectorDistanceWithin x y r)
    (hyz : matchingSectorDistanceWithin y z s) :
    matchingSectorDistanceWithin x z (r + s) := by
  rcases hxy with ⟨d, hd, hdx, hdy, hdz⟩
  rcases hyz with ⟨e, he, hex, hey, hez⟩
  refine ⟨d + e, ?_, ?_, ?_, ?_⟩
  · calc
      QuotientAddGroup.mk (d + e) = QuotientAddGroup.mk d + QuotientAddGroup.mk e :=
        by rw [QuotientAddGroup.mk_add]
      _ = (x - y) + (y - z) := congrArg₂ (fun a b => a + b) hd he
      _ = x - z := by abel
  · change |d.1 + e.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.1 + e.1| ≤ |d.1| + |e.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdx hex
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.1 + e.2.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.1 + e.2.1| ≤ |d.2.1| + |e.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdy hey
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.2 + e.2.2| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.2 + e.2.2| ≤ |d.2.2| + |e.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hdz hez
      _ = ((r + s : ℕ) : ℤ) := by simp

theorem matchingSectorDistanceWithin_symm' {L : AddSubgroup Cube}
    {x y : CubeClass L} {r : ℕ}
    (h : matchingSectorDistanceWithin x y r) : matchingSectorDistanceWithin y x r := by
  rcases h with ⟨d, hd, h₁, h₂, h₃⟩
  refine ⟨-d, ?_, ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_neg, hd]
    abel
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

/-- Plaquettes joined by an edge of the plaquette graph have base cubes at quotient distance at
most two. -/
theorem matchingSector_graphAdj_distanceWithin_two
    {L : AddSubgroup Cube} {p q : Plaquette L}
    (h : (graph L).Adj p q) : matchingSectorDistanceWithin p.1 q.1 2 := by
  have key : ∀ {p q : Plaquette L}, Adjacent L p q →
      matchingSectorDistanceWithin p.1 q.1 2 := by
    intro p q h
    rcases h with ⟨b, b', hb, hb', hadj⟩
    have hbase : cubeL1Distance b.1 b'.1 ≤ 2 := plaquetteAdj_base_l1_le_two hadj
    have hcoord :
        |b.1.1 - b'.1.1| + |b.1.2.1 - b'.1.2.1| +
          |b.1.2.2 - b'.1.2.2| ≤ 2 := by
      simpa [cubeL1Distance] using hbase
    have hx : |b.1.1 - b'.1.1| ≤ 2 := by
      have hnonneg₁ : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
      have hnonneg₂ : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
      linarith
    have hy : |b.1.2.1 - b'.1.2.1| ≤ 2 := by
      have hnonneg₁ : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
      have hnonneg₂ : 0 ≤ |b.1.2.2 - b'.1.2.2| := abs_nonneg _
      linarith
    have hz : |b.1.2.2 - b'.1.2.2| ≤ 2 := by
      have hnonneg₁ : 0 ≤ |b.1.1 - b'.1.1| := abs_nonneg _
      have hnonneg₂ : 0 ≤ |b.1.2.1 - b'.1.2.1| := abs_nonneg _
      linarith
    refine ⟨b.1 - b'.1, ?_, ?_, ?_, ?_⟩
    · change QuotientAddGroup.mk (b.1 - b'.1) = p.1 - q.1
      calc
        QuotientAddGroup.mk (b.1 - b'.1) =
            QuotientAddGroup.mk b.1 - QuotientAddGroup.mk b'.1 := by
          rw [QuotientAddGroup.mk_sub]
        _ = p.1 - q.1 := by
          have hb0 : QuotientAddGroup.mk b.1 = p.1 := congrArg Prod.fst hb
          have hb1 : QuotientAddGroup.mk b'.1 = q.1 := congrArg Prod.fst hb'
          rw [hb0, hb1]
    · simpa using hx
    · simpa using hy
    · simpa using hz
  have hrel : Adjacent L p q ∨ Adjacent L q p := by
    have h' : p ≠ q ∧ (Adjacent L p q ∨ Adjacent L q p) := h
    exact h'.2
  rcases hrel with h1 | h2
  · exact key h1
  · exact matchingSectorDistanceWithin_symm' (key h2)

/-- A contour that does not touch the slab boundary belongs to the finite-height carrier
(§6.6.1 [`sec:ising-bubbles`]). -/
theorem matchingSectorContour_mem_heightCylinder_of_not_touching
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (hno : ∀ p ∈ γ.val, ∀ q ∈ matchingSectorUrsellTupleBoundary M N,
      ¬ (q = p ∨ (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj q p)) :
    γ ∈ matchingSectorHeightCylinderContours M N := by
  classical
  let K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M := ⟨0, fun _ => γ⟩
  have hadm : matchingSectorUrsellTupleAdmitted M N K = true := by
    by_contra hmiss
    have hfalse : matchingSectorUrsellTupleAdmitted M N K = false := by
      simpa using hmiss
    obtain ⟨x, hxB, hxT⟩ :=
      matchingSectorUrsellTuple_missing_touchesBoundary M hM N K hfalse
    obtain ⟨q, hq, hqx⟩ := (matchingSectorUrsellTupleTouches_iff K x).1 hxT
    have hqγ : q ∈ γ.val := by
      have hqs : q ∈ matchingSectorUrsellTupleSupport K := hq
      simpa [matchingSectorUrsellTupleSupport, K] using hqs
    rcases hqx with hq' | hadj
    · exact hno q hqγ x hxB (Or.inl hq'.symm)
    · exact hno q hqγ x hxB (Or.inr hadj.symm)
  have := (matchingSectorUrsellTupleAdmitted_iff M N K).1 hadm
  exact ⟨fun c hc => this 0 c (Or.inl hc), fun c hc => this 0 c (Or.inr hc)⟩

/-- Every plaquette of a radius-`r` local contour has its base cube within `r` of the window. -/
theorem matchingSectorLocalContour_support_distance
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    {γ : MatchingSectorContour n Θ₁ Θ₂ M}
    (hγ : γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M A r)
    {p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)} (hp : p ∈ γ.val) :
    ∃ a ∈ A, matchingSectorDistanceWithin p.1 a r := by
  have hsub := matchingSectorLocalContours_supported n Θ₁ Θ₂ M A r γ hγ
  have hmem := hsub hp
  unfold matchingSectorWindowPlaquettes matchingSectorWindowCubes at hmem
  obtain ⟨hcube, -⟩ := Finset.mem_product.mp hmem
  obtain ⟨a, ha, hd⟩ := Finset.mem_biUnion.mp hcube
  obtain ⟨d, hdmem, hdeq⟩ := Finset.mem_image.mp hd
  obtain ⟨hd1, hd23⟩ := Finset.mem_product.mp hdmem
  obtain ⟨hd2, hd3⟩ := Finset.mem_product.mp hd23
  refine ⟨a, ha, d, ?_, ?_, ?_, ?_⟩
  · rw [← hdeq]
    abel
  · exact abs_le.mpr ⟨(Finset.mem_Icc.mp hd1).1, (Finset.mem_Icc.mp hd1).2⟩
  · exact abs_le.mpr ⟨(Finset.mem_Icc.mp hd2).1, (Finset.mem_Icc.mp hd2).2⟩
  · exact abs_le.mpr ⟨(Finset.mem_Icc.mp hd3).1, (Finset.mem_Icc.mp hd3).2⟩

theorem matchingSectorDistanceWithin_mono' {L : AddSubgroup Cube}
    {x y : CubeClass L} {r s : ℕ}
    (h : matchingSectorDistanceWithin x y r) (hrs : r ≤ s) :
    matchingSectorDistanceWithin x y s := by
  rcases h with ⟨d, hd, h₁, h₂, h₃⟩
  exact ⟨d, hd, h₁.trans (by exact_mod_cast hrs),
    h₂.trans (by exact_mod_cast hrs), h₃.trans (by exact_mod_cast hrs)⟩

/-- Window clearance implies that every radius-`r` local contour avoids the slab boundary, so
the local family is contained in the physical finite-height cutoff of the same reference
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem matchingSectorFixedInterfaceLocalContours_subset_finiteHeightCutoff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hlow : ∀ a ∈ A, -(N : ℝ) + jointWindowSlopeConstant n Θ₁ Θ₂ * ((r : ℝ) + 2) ≤
      matchingSectorTiltedHeight M hM a)
    (hhigh : ∀ a ∈ A, matchingSectorTiltedHeight M hM a ≤
      (N : ℝ) - jointWindowSlopeConstant n Θ₁ Θ₂ * ((r : ℝ) + 2)) :
    matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
      matchingSectorFiniteHeightReferenceCutoff M hM N reference := by
  classical
  intro γ hγ
  rw [matchingSectorFixedInterfaceLocalContours, Finset.mem_filter] at hγ
  obtain ⟨hloc, hcompat⟩ := hγ
  have hlocal := (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r γ).1 hloc
  have hK0 : 0 ≤ jointWindowSlopeConstant n Θ₁ Θ₂ :=
    le_trans zero_le_one (jointWindowSlopeConstant_pos n Θ₁ Θ₂)
  have hcyl : γ ∈ matchingSectorHeightCylinderContours M N := by
    apply matchingSectorContour_mem_heightCylinder_of_not_touching M hM N γ
    intro p hp q hq hrel
    obtain ⟨a, ha, hpa⟩ := matchingSectorLocalContour_support_distance M A r hlocal hp
    have hqa : matchingSectorDistanceWithin q.1 a (r + 2) := by
      rcases hrel with rfl | hadj
      · exact matchingSectorDistanceWithin_mono' hpa (by omega)
      · have h2 := matchingSector_graphAdj_distanceWithin_two hadj
        have := matchingSectorDistanceWithin_trans h2 hpa
        simpa [Nat.add_comm] using this
    have hdiff := matchingSectorTiltedHeight_diff_le M hM hqa
    have hcast : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
    rw [hcast] at hdiff
    obtain ⟨c, hqc, hslab⟩ := hq
    have hqh : matchingSectorTiltedHeight M hM q.1 = interfaceTiltedHeight n Θ₁ Θ₂ c := by
      rw [hqc, matchingSectorTiltedHeight_mk]
    have hla := hlow a ha
    have hha := hhigh a ha
    rcases hslab with hb | ht
    · have := (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N c).mp hb
      rw [hqh] at hdiff
      have h1 := (abs_le.mp hdiff).1
      linarith
    · have := (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N c).mp ht
      rw [hqh] at hdiff
      have h1 := (abs_le.mp hdiff).2
      linarith
  letI : Finite (IsingContour n Θ₁ Θ₂ N) := isingContours_finite n Θ₁ Θ₂ N
  let e := isingFiniteHeightContourEquiv M hM N
  letI : Finite (MatchingSectorFiniteHeightContour M N) :=
    Finite.of_injective e.symm e.symm.injective
  letI : Fintype (MatchingSectorFiniteHeightContour M N) := Fintype.ofFinite _
  let η : MatchingSectorFiniteHeightContour M N := ⟨γ, hcyl⟩
  change γ ∈ matchingSectorFiniteHeightReferenceCutoff M hM N reference
  unfold matchingSectorFiniteHeightReferenceCutoff
  apply Finset.mem_map.mpr
  refine ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  simpa using hcompat

/-- A fiber of charge zero has a vacant site at or below the origin and an occupied site at or
above `-1`: the origin is between the extreme transitions of the column
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem fiber_exists_transitions_of_charge_zero
    (ω : ℤ → Bool) (hω : HasEnds ω) (hc : charge ω = 0) :
    (∃ z ≤ 0, ω z = false) ∧ ∃ z ≥ -1, ω z = true := by
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hω
  have hfinP : {z : ℤ | 0 ≤ z ∧ ω z = true}.Finite := by
    apply (Set.finite_Ico 0 R).subset
    intro z hz
    refine ⟨hz.1, ?_⟩
    by_contra hnot
    have := hR z (le_of_not_gt hnot)
    rw [hz.2] at this
    cases this
  have hfinN : {z : ℤ | z < 0 ∧ ω z = false}.Finite := by
    apply (Set.finite_Ico L 0).subset
    intro z hz
    refine ⟨?_, hz.1⟩
    by_contra hnot
    have := hL z (lt_of_not_ge hnot)
    rw [hz.2] at this
    cases this
  constructor
  · by_contra hcon
    push_neg at hcon
    have hempty : {z : ℤ | z < 0 ∧ ω z = false} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hw
      exact hcon z hz.le hw
    have hpos : 0 < {z : ℤ | 0 ≤ z ∧ ω z = true}.ncard := by
      apply (Set.ncard_pos hfinP).2
      refine ⟨0, le_rfl, ?_⟩
      cases h : ω 0
      · exact absurd h (hcon 0 le_rfl)
      · rfl
    unfold charge at hc
    rw [hempty, Set.ncard_empty] at hc
    omega
  · by_contra hcon
    push_neg at hcon
    have hempty : {z : ℤ | 0 ≤ z ∧ ω z = true} = ∅ := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hw
      exact hcon z (by omega) hw
    have hpos : 0 < {z : ℤ | z < 0 ∧ ω z = false}.ncard := by
      apply (Set.ncard_pos hfinN).2
      refine ⟨-1, by norm_num, ?_⟩
      cases h : ω (-1)
      · rfl
      · exact absurd h (hcon (-1) le_rfl)
    unfold charge at hc
    rw [hempty, Set.ncard_empty] at hc
    omega

/-- A fiber of charge `h` has a vacant site at or below `h` and an occupied site at or above
`h - 1`. -/
theorem fiber_exists_transitions_of_charge
    (ω : ℤ → Bool) (hω : HasEnds ω) :
    (∃ z ≤ charge ω, ω z = false) ∧ ∃ z ≥ charge ω - 1, ω z = true := by
  let h := charge ω
  let ω' : ℤ → Bool := fun z => ω (z - (-h))
  have hω' : HasEnds ω' := by
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hω
    refine ⟨⟨A + (-h), ?_⟩, ⟨B + (-h), ?_⟩⟩
    · intro z hz; exact hA _ (by omega)
    · intro z hz; exact hB _ (by omega)
  have hc' : charge ω' = 0 := by
    have := charge_shift ω hω (-h)
    change charge ω' = charge ω + -h at this
    simpa [h] using this
  obtain ⟨⟨z₁, hz₁, hf⟩, ⟨z₂, hz₂, ht⟩⟩ := fiber_exists_transitions_of_charge_zero ω' hω' hc'
  refine ⟨⟨z₁ + h, by omega, ?_⟩, ⟨z₂ + h, by omega, ?_⟩⟩
  · simpa [ω'] using hf
  · simpa [ω'] using ht

/-- The root column of a physically rooted interface has charge zero, hence contains a vacant
cube at or below the origin and an occupied cube at or above `-1`. -/
theorem physicalRoot_column_transitions {n Θ₁ Θ₂ : ℕ+}
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (∃ z ≤ (0 : ℤ), J.1.1 (0, 0, z) = false) ∧ ∃ z ≥ (-1 : ℤ), J.1.1 (0, 0, z) = true := by
  obtain ⟨N, hN, _⟩ := J.1.2
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ N J.1.1 hN 2 (0, 0, 0)
  have hcharge : charge (fiber 2 J.1.1 (0, 0, 0)) = 0 := by
    have h := charge_column_eq_columnHeight J.1.1 (0, 0)
    have hroot : TiltedIsing.columnHeight J.1.1 (0, 0) = 0 := J.2
    simpa [hroot] using h
  have := fiber_exists_transitions_of_charge_zero _ hends hcharge
  simpa [fiber, setCubeCoord] using this

/-- Clearance of the root cube of the `k`-th translate from the two cutoff levels: with `lo` and
`hi` the extreme admissible translates, the root charge lies between the extreme transitions of
its column, so the translated root cube is at tilted height at least `k - lo` above the lower
cutoff and at least `hi - k - 1` below the upper one (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem physicalRoot_translate_clearance {n Θ₁ Θ₂ : ℕ+}
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (N : ℕ) (lo hi k : ℤ)
    (hfitLo : InterfaceFitsBand n Θ₁ Θ₂ J.1.1 N lo)
    (hfitHi : InterfaceFitsBand n Θ₁ Θ₂ J.1.1 N hi) :
    ((k - lo : ℤ) : ℝ) ≤ interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, k) + N ∧
      ((hi - k : ℤ) : ℝ) - 1 ≤ (N : ℝ) - interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, k) := by
  obtain ⟨⟨z₁, hz₁, hf⟩, ⟨z₂, hz₂, ht⟩⟩ := physicalRoot_column_transitions J
  have hvert (z : ℤ) : interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, z) =
      interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, 0) + z := by
    have := interfaceTiltedHeight_vertical n Θ₁ Θ₂ (0, 0, 0) z
    simpa using this
  have h1 := hfitLo.2 _ hf
  have h2 := hfitHi.1 _ ht
  rw [hvert] at h1 h2
  rw [hvert k]
  have hz₁' : (z₁ : ℝ) ≤ 0 := by exact_mod_cast hz₁
  have hz₂' : (-1 : ℝ) ≤ z₂ := by exact_mod_cast hz₂
  push_cast
  constructor <;> linarith

/-- The tilted height of a planar window cube differs from that of the root cube by at most
`K ρ`, where `ρ` bounds the coordinates of the window. -/
theorem interfaceTiltedHeight_window_diff_le (n Θ₁ Θ₂ : ℕ+) (a : Cube) (k : ℤ) (ρ : ℕ)
    (h1 : |a.1| ≤ ρ) (h2 : |a.2.1| ≤ ρ) (h3 : |a.2.2| ≤ ρ) :
    |interfaceTiltedHeight n Θ₁ Θ₂ (a + (0, 0, k)) -
        interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, k)| ≤
      jointWindowSlopeConstant n Θ₁ Θ₂ * ρ := by
  have hdist : matchingSectorDistanceWithin
      (QuotientAddGroup.mk (a + (0, 0, k)) : CubeClass (physicalLattice n Θ₁ Θ₂))
      (QuotientAddGroup.mk (0, 0, k)) ρ := by
    refine ⟨a, ?_, h1, h2, h3⟩
    rw [← QuotientAddGroup.mk_sub]
    congr 1
    ext <;> simp
  have := physicalQuotientHeight_diff_le_of_distance n Θ₁ Θ₂ hdist
  rw [physicalQuotientTiltedHeight_mk, physicalQuotientTiltedHeight_mk] at this
  exact this

/-- The window of the `k`-th translate, as a finite set of quotient cubes: the planar window `A`
placed on the root column at height `k` (the vertical reroot of the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
def jointWindowQuotientImage {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (A : Finset Cube) (k : ℤ) :
    Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
  A.image fun a => QuotientAddGroup.mk (a + (0, 0, k))

/-- **Geometric margin of the rooted window** (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).
Let `lo ≤ k ≤ hi` be admissible translates of the physically rooted interface `J` and let `A`
be a window whose coordinates are bounded by `ρ`.  If the index `j_k = min (k - lo) (hi - k)` of
the translate is at least `1 + K (ρ + r + 2)`, then every radius-`r` local contour around the
window `A + k` lies in the physical finite-height carrier of every compatible reference. -/
theorem jointWindow_localContours_subset_cutoff_of_margin
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (J : PhysicalInterfaceRoot n Θ₁ Θ₂) (N : ℕ) (lo hi k : ℤ)
    (hfitLo : InterfaceFitsBand n Θ₁ Θ₂ J.1.1 N lo)
    (hfitHi : InterfaceFitsBand n Θ₁ Θ₂ J.1.1 N hi)
    (A : Finset Cube) (ρ r : ℕ)
    (hA : ∀ a ∈ A, |a.1| ≤ ρ ∧ |a.2.1| ≤ ρ ∧ |a.2.2| ≤ ρ)
    (hjLo : 1 + jointWindowSlopeConstant n Θ₁ Θ₂ * ((ρ : ℝ) + r + 2) ≤ ((k - lo : ℤ) : ℝ))
    (hjHi : 1 + jointWindowSlopeConstant n Θ₁ Θ₂ * ((ρ : ℝ) + r + 2) ≤ ((hi - k : ℤ) : ℝ))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference
        (jointWindowQuotientImage M A k) r ⊆
      matchingSectorFiniteHeightReferenceCutoff M hM N reference := by
  obtain ⟨hcl, hch⟩ := physicalRoot_translate_clearance J N lo hi k hfitLo hfitHi
  have hK0 : 0 ≤ jointWindowSlopeConstant n Θ₁ Θ₂ :=
    le_trans zero_le_one (jointWindowSlopeConstant_pos n Θ₁ Θ₂)
  have hwin (a' : CubeClass (contourSectorLattice n Θ₁ Θ₂ M))
      (ha' : a' ∈ jointWindowQuotientImage M A k) :
      ∃ a ∈ A, matchingSectorTiltedHeight M hM a' =
        interfaceTiltedHeight n Θ₁ Θ₂ (a + (0, 0, k)) := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    exact ⟨a, ha, matchingSectorTiltedHeight_mk M hM _⟩
  apply matchingSectorFixedInterfaceLocalContours_subset_finiteHeightCutoff M hM N reference
  · intro a' ha'
    obtain ⟨a, ha, hh⟩ := hwin a' ha'
    obtain ⟨b1, b2, b3⟩ := hA a ha
    have hd := interfaceTiltedHeight_window_diff_le n Θ₁ Θ₂ a k ρ b1 b2 b3
    rw [hh]
    have hl := (abs_le.mp hd).1
    push_cast at hjLo hcl hch
    nlinarith
  · intro a' ha'
    obtain ⟨a, ha, hh⟩ := hwin a' ha'
    obtain ⟨b1, b2, b3⟩ := hA a ha
    have hd := interfaceTiltedHeight_window_diff_le n Θ₁ Θ₂ a k ρ b1 b2 b3
    rw [hh]
    have hu := (abs_le.mp hd).2
    push_cast at hjHi hcl hch
    nlinarith

/-- **Exceptional translates are boundedly many** (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`],
at an inner shift the cylinder contains `D_r(A)` for `r=⌊c j_k−C_A⌋≥1`, and "The remaining shifts cost `O_A(H_n+1)`"): at most
`2 m` integers `k` of an interval `[lo, hi]` have index `min (k - lo) (hi - k) < m`. -/
theorem jointWindow_exceptionalTranslates_card_le (lo hi : ℤ) (m : ℕ) :
    ((Finset.Icc lo hi).filter fun k => min (k - lo) (hi - k) < (m : ℤ)).card ≤ 2 * m := by
  have hsub : (Finset.Icc lo hi).filter (fun k => min (k - lo) (hi - k) < (m : ℤ)) ⊆
      Finset.Ico lo (lo + m) ∪ Finset.Ioc (hi - m) hi := by
    intro k hk
    obtain ⟨hkI, hkm⟩ := Finset.mem_filter.mp hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hkI
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
    by_cases hc : k - lo < (m : ℤ)
    · left; omega
    · right
      have : hi - k < (m : ℤ) := by
        rcases lt_or_ge (k - lo) (hi - k) with h | h
        · rw [min_eq_left h.le] at hkm; exact absurd hkm hc
        · rw [min_eq_right h] at hkm; exact hkm
      omega
  calc
    _ ≤ (Finset.Ico lo (lo + m) ∪ Finset.Ioc (hi - m) hi).card := Finset.card_le_card hsub
    _ ≤ (Finset.Ico lo (lo + m)).card + (Finset.Ioc (hi - m) hi).card :=
      Finset.card_union_le _ _
    _ = 2 * m := by
      rw [Int.card_Ico, Int.card_Ioc]
      omega

/- Statement — `jointWindow_localContours_subset_cutoff_of_margin`
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]: "The root charge lies between the extreme transitions in its column, so at an inner shift the cylinder contains `D_r(A)` for `r=⌊c j_k−C_A⌋≥1`, after increasing `C_A` by one").

Lean statement (see the declaration above): for a compatible matching `M`, a physically rooted
interface `J`, the height cutoff `N`, the extreme admissible translates `lo`, `hi` (both fit the
band, `hfitLo`, `hfitHi`), any translate `k`, a planar window `A` with coordinates bounded by `ρ`,
and a radius `r`: if `1 + K (ρ + r + 2) ≤ min (k - lo) (hi - k)`, with `K` the slope constant
`1 + Θ₁/n + Θ₂/n`, then for every reference the radius-`r` local contour family around the window
`A + k` (placed on the root column at height `k`) is contained in the physical finite-height
contour carrier of that reference.

* `j_k = min (k - lo) (hi - k)`: the two hypotheses `hjLo`, `hjHi`.
* The root charge lies between the extreme transitions in its column:
  `physicalRoot_column_transitions` and `physicalRoot_translate_clearance`.
* distance `≥ c j_k - C_A`: with `c = 1/K` and `C_A = (1 + K (ρ + 2))/K`; the contrapositive is
  the margin hypothesis (`matchingSectorFixedInterfaceLocalContours_subset_finiteHeightCutoff`
  turns clearance of the window into non-contact of local contours with the slab boundary).
* constants uniform on the compact slope range: `K ≤ 1 + 2 s` for slopes at most `s`.
* bounded number of exceptional translates: `jointWindow_exceptionalTranslates_card_le`.
No premise is added: the statement is unconditional. -/

end TiltedIsing.Impl.Ising

end
