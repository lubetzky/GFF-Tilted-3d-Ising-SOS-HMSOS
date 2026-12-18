-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalCarrier
public import TiltedIsing.Impl.Ising.ContourSpinComparison

import Mathlib.Tactic

/-! # A concrete finite exhaustion of the matching cylinder

The box cutoffs below exhaust the quotient cubes and hence the finite contour carriers used in
the local gas. They give a concrete height exhaustion for the local-limit argument
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]); the restricted-gas and reconstruction estimates are
proved separately. -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Quotient cubes represented by the integer box `[-m,m]^3`. -/
@[expose] def matchingSectorExhaustionCubes (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ) :
    Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) := by
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  exact (I.product (I.product I)).image fun c => QuotientAddGroup.mk c

/-- The coordinate boxes are nested. -/
theorem matchingSectorExhaustionCubes_mono (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    {m k : ℕ} (hmk : m ≤ k) :
    matchingSectorExhaustionCubes n Θ₁ Θ₂ M m ⊆
      matchingSectorExhaustionCubes n Θ₁ Θ₂ M k := by
  classical
  let I (j : ℕ) : Finset ℤ := Finset.Icc (-(j : ℤ)) (j : ℤ)
  have hI : I m ⊆ I k := by
    apply Finset.Icc_subset_Icc
    · exact neg_le_neg (by exact_mod_cast hmk)
    · exact_mod_cast hmk
  unfold matchingSectorExhaustionCubes
  dsimp only
  exact Finset.image_subset_image (Finset.product_subset_product hI
    (Finset.product_subset_product hI hI))

private theorem matchingSectorExhaustionCubes_contains_point (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (x : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    ∃ m, x ∈ matchingSectorExhaustionCubes n Θ₁ Θ₂ M m := by
  classical
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  rcases c with ⟨x, y, z⟩
  let m := max x.natAbs (max y.natAbs z.natAbs)
  have hx : |x| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast le_max_left x.natAbs (max y.natAbs z.natAbs)
  have hy : |y| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_trans (le_max_left y.natAbs z.natAbs)
      (le_max_right x.natAbs (max y.natAbs z.natAbs)))
  have hz : |z| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_trans (le_max_right y.natAbs z.natAbs)
      (le_max_right x.natAbs (max y.natAbs z.natAbs)))
  have hxi : x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) :=
    Finset.mem_Icc.mpr (abs_le.mp hx)
  have hyi : y ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) :=
    Finset.mem_Icc.mpr (abs_le.mp hy)
  have hzi : z ∈ Finset.Icc (-(m : ℤ)) (m : ℤ) :=
    Finset.mem_Icc.mpr (abs_le.mp hz)
  refine ⟨m, ?_⟩
  unfold matchingSectorExhaustionCubes
  apply Finset.mem_image.mpr
  exact ⟨(x, y, z), Finset.mem_product.mpr ⟨hxi,
    Finset.mem_product.mpr ⟨hyi, hzi⟩⟩, rfl⟩

/-- Every finite set of quotient cubes is contained in a coordinate cutoff. -/
theorem matchingSectorExhaustionCubes_eventually_contains (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    ∃ m, A ⊆ matchingSectorExhaustionCubes n Θ₁ Θ₂ M m := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert a A ha ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨k, hk⟩ := matchingSectorExhaustionCubes_contains_point n Θ₁ Θ₂ M a
      refine ⟨max m k, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact matchingSectorExhaustionCubes_mono n Θ₁ Θ₂ M
          (Nat.le_max_right m k) hk
      · exact matchingSectorExhaustionCubes_mono n Θ₁ Θ₂ M
          (Nat.le_max_left m k) (hm hx)

private theorem matchingSectorWindowNeighborhood_mono_local
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    {A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))}
    {r s : ℕ} (hAB : A ⊆ B) (hrs : r ≤ s) :
    matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r ⊆
      matchingSectorWindowNeighborhood n Θ₁ Θ₂ M B s := by
  intro x hx
  rcases hx with ⟨a, ha, d, hd, h₁, h₂, h₃⟩
  refine ⟨a, hAB ha, d, hd, ?_, ?_, ?_⟩
  · exact h₁.trans (by exact_mod_cast hrs)
  · exact h₂.trans (by exact_mod_cast hrs)
  · exact h₃.trans (by exact_mod_cast hrs)

/-- Local contour supports are monotone in both the window and its radius. -/
theorem matchingSectorLocalContourFinset_mono (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    {A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))}
    {r s : ℕ} (hAB : A ⊆ B) (hrs : r ≤ s) :
    matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r ⊆
      matchingSectorLocalContourFinset n Θ₁ Θ₂ M B s := by
  intro γ hγ
  rw [mem_matchingSectorLocalContourFinset] at hγ ⊢
  change matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
    matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r at hγ
  change matchingSectorContourHat n Θ₁ Θ₂ M γ ⊆
    matchingSectorWindowNeighborhood n Θ₁ Θ₂ M B s
  exact hγ.trans (matchingSectorWindowNeighborhood_mono_local hAB hrs)

/-- The `m`th finite contour carrier: all contours whose enlarged filling region lies in the
coordinate box `[-m,m]^3` enlarged by radius `m`. -/
@[expose] def matchingSectorHeightExhaustionCutoff (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ) :
    Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
  matchingSectorLocalContourFinset n Θ₁ Θ₂ M
    (matchingSectorExhaustionCubes n Θ₁ Θ₂ M m) m

/-- The finite contour carriers increase with the height cutoff. -/
theorem matchingSectorHeightExhaustionCutoff_mono (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    {m k : ℕ} (hmk : m ≤ k) :
    matchingSectorHeightExhaustionCutoff n Θ₁ Θ₂ M m ⊆
      matchingSectorHeightExhaustionCutoff n Θ₁ Θ₂ M k := by
  apply matchingSectorLocalContourFinset_mono n Θ₁ Θ₂ M
  · exact matchingSectorExhaustionCubes_mono n Θ₁ Θ₂ M hmk
  · exact hmk

/-- Every finite-window contour family is eventually contained in the concrete height
exhaustion. This is the cutoff-carrier step for the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem matchingSectorLocalContourFinset_eventually_in_heightExhaustion
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    ∃ m, r ≤ m ∧
      matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r ⊆
        matchingSectorHeightExhaustionCutoff n Θ₁ Θ₂ M m := by
  obtain ⟨m₀, hm₀⟩ := matchingSectorExhaustionCubes_eventually_contains n Θ₁ Θ₂ M A
  refine ⟨max m₀ r, Nat.le_max_right _ _, ?_⟩
  change matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r ⊆
    matchingSectorLocalContourFinset n Θ₁ Θ₂ M
      (matchingSectorExhaustionCubes n Θ₁ Θ₂ M (max m₀ r)) (max m₀ r)
  exact matchingSectorLocalContourFinset_mono n Θ₁ Θ₂ M
    (hm₀.trans (matchingSectorExhaustionCubes_mono n Θ₁ Θ₂ M
      (Nat.le_max_left m₀ r))) (Nat.le_max_right m₀ r)

/-- Plaquettes where a fixed reference configuration disagrees across the corresponding bond
(§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def matchingSectorReferenceDisagreementPlaquettes
    {L : AddSubgroup Cube} (reference : CubeClass L → Bool) : Set (Plaquette L) :=
  {p | reference p.1 ≠ reference (p.1 + QuotientAddGroup.mk (TiltedIsing.unitVec p.2))}

/-- Source compatibility of one contour with the fixed interface: no contour plaquette overlaps
or shares an edge with an interface disagreement plaquette (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def matchingSectorContourCompatibleWithReference
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (reference : CubeClass L → Bool) (γ : Contour L height) : Prop :=
  ¬ ∃ p ∈ γ.val, ∃ q ∈ matchingSectorReferenceDisagreementPlaquettes reference,
    p = q ∨ (graph L).Adj p q

/-- The finite-height contour family after enforcing compatibility with the fixed interface. -/
@[expose] def matchingSectorFixedInterfaceCutoff (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
  (matchingSectorHeightExhaustionCutoff n Θ₁ Θ₂ M m).filter
    (matchingSectorContourCompatibleWithReference reference)

/-- The common restricted contour family near a finite window for the fixed interface. -/
@[expose] def matchingSectorFixedInterfaceLocalContours (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
  (matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r).filter
    (matchingSectorContourCompatibleWithReference reference)

/-- A local compatible contour is eventually present in the concrete compatible cutoff. -/
theorem matchingSectorFixedInterfaceLocalContours_eventually_subset
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    ∃ m, r ≤ m ∧ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
      reference A r ⊆ matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference := by
  obtain ⟨m, hr, hsub⟩ :=
    matchingSectorLocalContourFinset_eventually_in_heightExhaustion n Θ₁ Θ₂ M A r
  refine ⟨m, hr, ?_⟩
  intro γ hγ
  exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hγ).1,
    (Finset.mem_filter.mp hγ).2⟩

/-- Once the local family is present in a cutoff, restricting that cutoff's gas to the window
gives exactly the common fixed-interface local gas. -/
theorem matchingSectorContoursNear_fixedInterfaceCutoff_eq
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r m : ℕ)
    (hlocal : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
      reference A r ⊆ matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference) :
    matchingSectorContoursNear n Θ₁ Θ₂ M
      (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference) A r =
        matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r := by
  classical
  ext γ
  rw [matchingSectorContoursNear, Finset.mem_filter,
    matchingSectorFixedInterfaceCutoff, Finset.mem_filter,
    matchingSectorFixedInterfaceLocalContours, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hcutoff, hcompatible⟩, hnear⟩
    exact ⟨(mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r γ).2 hnear,
      hcompatible⟩
  · rintro ⟨hlocalγ, hcompatible⟩
    refine ⟨?_, (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r γ).1 hlocalγ⟩
    have hfixed : γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
        reference A r := Finset.mem_filter.mpr ⟨hlocalγ, hcompatible⟩
    exact ⟨(Finset.mem_filter.mp (hlocal hfixed)).1, hcompatible⟩

private theorem matchingSectorGasExpectation_bounds
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (E : Set (Finset G.Carrier)) :
    0 ≤ expectation π (eventObservable E) ∧ expectation π (eventObservable E) ≤ 1 := by
  constructor
  · unfold expectation
    apply tsum_nonneg
    intro F
    exact mul_nonneg ENNReal.toReal_nonneg (by
      dsimp [eventObservable]
      split_ifs <;> norm_num)
  · have hpoint (F : GasAllowedFamily (G := G) L) :
        probability π F * eventObservable E F.val.val ≤ probability π F := by
      by_cases hF : F.val.val ∈ E <;> simp [eventObservable, hF, probability]
    have hleft : Summable (fun F : GasAllowedFamily (G := G) L =>
        probability π F * eventObservable E F.val.val) :=
      Summable.of_nonneg_of_le (fun F => mul_nonneg ENNReal.toReal_nonneg (by
        dsimp [eventObservable]
        split_ifs <;> norm_num)) hpoint (probability_summable π)
    calc
      expectation π (eventObservable E) ≤
          ∑' F : GasAllowedFamily (G := G) L, probability π F :=
        hleft.tsum_le_tsum hpoint (probability_summable π)
      _ = 1 := probability_sum π

theorem matchingSectorContourWindowTV_event_le
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    {z : Contour L height → NNReal} {C C' : Set (Contour L height)}
    (π : Law (G := cylinderContourGas L height) z C)
    (ρ : Law (G := cylinderContourGas L height) z C')
    (reference : CubeClass L → Bool) (A : Finset (CubeClass L))
    (E : Set (A → Bool)) :
    |expectation π (eventObservable (contourSpinEvent reference A E)) -
      expectation ρ (eventObservable (contourSpinEvent reference A E))| ≤
        contourWindowTV π ρ reference A := by
  unfold contourWindowTV
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨E', rfl⟩
    obtain ⟨hπ₀, hπ₁⟩ := matchingSectorGasExpectation_bounds π
      (contourSpinEvent reference A E')
    obtain ⟨hρ₀, hρ₁⟩ := matchingSectorGasExpectation_bounds ρ
      (contourSpinEvent reference A E')
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact ⟨E, rfl⟩

private theorem matchingSectorContourWindowTV_symm
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    {z : Contour L height → NNReal} {C C' : Set (Contour L height)}
    (π : Law (G := cylinderContourGas L height) z C)
    (ρ : Law (G := cylinderContourGas L height) z C')
    (reference : CubeClass L → Bool) (A : Finset (CubeClass L)) :
    contourWindowTV π ρ reference A = contourWindowTV ρ π reference A := by
  have hrange :
      Set.range (fun E : Set (A → Bool) =>
        |expectation π (eventObservable (contourSpinEvent reference A E)) -
          expectation ρ (eventObservable (contourSpinEvent reference A E))|) =
      Set.range (fun E : Set (A → Bool) =>
        |expectation ρ (eventObservable (contourSpinEvent reference A E)) -
          expectation π (eventObservable (contourSpinEvent reference A E))|) := by
    ext x
    constructor <;> rintro ⟨E, rfl⟩ <;> exact ⟨E, abs_sub_comm _ _⟩
  unfold contourWindowTV
  rw [hrange]

private theorem matchingSectorContourWindowTV_triangle
    {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    {z : Contour L height → NNReal} {C C' C'' : Set (Contour L height)}
    (π : Law (G := cylinderContourGas L height) z C)
    (ρ : Law (G := cylinderContourGas L height) z C')
    (τ : Law (G := cylinderContourGas L height) z C'')
    (reference : CubeClass L → Bool) (A : Finset (CubeClass L)) :
    contourWindowTV π τ reference A ≤
      contourWindowTV π ρ reference A + contourWindowTV ρ τ reference A := by
  unfold contourWindowTV
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨E, rfl⟩
  let a := expectation π (eventObservable (contourSpinEvent reference A E))
  let b := expectation ρ (eventObservable (contourSpinEvent reference A E))
  let c := expectation τ (eventObservable (contourSpinEvent reference A E))
  have h₁ : |a - b| ≤ contourWindowTV π ρ reference A :=
    matchingSectorContourWindowTV_event_le π ρ reference A E
  have h₂ : |b - c| ≤ contourWindowTV ρ τ reference A :=
    matchingSectorContourWindowTV_event_le ρ τ reference A E
  calc
    |a - c| = |(a - b) + (b - c)| := by congr 1 <;> ring
    _ ≤ |a - b| + |b - c| := abs_add_le _ _
    _ ≤ contourWindowTV π ρ reference A + contourWindowTV ρ τ reference A :=
      add_le_add h₁ h₂

/-- Cauchy estimate for the actual fixed-interface gas along the concrete height exhaustion.
For cutoffs containing the common local contour carrier, both laws restrict to the same gas;
the two applications of the source switching estimate give the bound below
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedInterfaceFiniteGasWindowTV_twoCutoffs :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (r m k : ℕ),
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference →
            let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
              (contourSectorHeight n Θ₁ Θ₂ M)
            let z := contourBoltzmannActivity β
            contourWindowTV
              (ContourGas.finiteLaw (G := G) z
                (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference))
              (ContourGas.finiteLaw (G := G) z
                (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference))
              reference A ≤ 2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hrestricted⟩ := isingContourKernel_restrictedGasTV
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A r m k hm hk
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
    fun γ => contourBoltzmannActivity β γ
  let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
  let T := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  have hnearS : matchingSectorContoursNear n Θ₁ Θ₂ M S A r = U :=
    matchingSectorContoursNear_fixedInterfaceCutoff_eq n Θ₁ Θ₂ M reference A r m hm
  have hnearT : matchingSectorContoursNear n Θ₁ Θ₂ M T A r = U :=
    matchingSectorContoursNear_fixedInterfaceCutoff_eq n Θ₁ Θ₂ M reference A r k hk
  have hleft : contourWindowTV
      (ContourGas.finiteLaw (G := G) z S)
      (ContourGas.finiteLaw (G := G) z U) reference A ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    simpa [G, z, S, U, hnearS] using hrestricted β hβ n Θ₁ Θ₂ M S r A reference
  have hright : contourWindowTV
      (ContourGas.finiteLaw (G := G) z T)
      (ContourGas.finiteLaw (G := G) z U) reference A ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    simpa [G, z, T, U, hnearT] using hrestricted β hβ n Θ₁ Θ₂ M T r A reference
  have hright' : contourWindowTV
      (ContourGas.finiteLaw (G := G) z U)
      (ContourGas.finiteLaw (G := G) z T) reference A ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    calc
      contourWindowTV (ContourGas.finiteLaw (G := G) z U)
          (ContourGas.finiteLaw (G := G) z T) reference A =
        contourWindowTV (ContourGas.finiteLaw (G := G) z T)
          (ContourGas.finiteLaw (G := G) z U) reference A :=
            matchingSectorContourWindowTV_symm _ _ reference A
      _ ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) := hright
  calc
    _ ≤ contourWindowTV (ContourGas.finiteLaw (G := G) z S)
          (ContourGas.finiteLaw (G := G) z U) reference A +
        contourWindowTV (ContourGas.finiteLaw (G := G) z U)
          (ContourGas.finiteLaw (G := G) z T) reference A :=
      matchingSectorContourWindowTV_triangle _ _ _ reference A
    _ ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) +
        C * (A.card : ℝ) * Real.exp (-c * β * r) := add_le_add hleft hright'
    _ = 2 * C * (A.card : ℝ) * Real.exp (-c * β * r) := by ring

/- Statement — `matchingSectorFixedInterfaceFiniteGasWindowTV_twoCutoffs`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedInterfaceFiniteGasWindowTV_twoCutoffs :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (r m k : ℕ),
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference →
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference →
            let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
              (contourSectorHeight n Θ₁ Θ₂ M)
            let z := contourBoltzmannActivity β
            contourWindowTV
              (ContourGas.finiteLaw (G := G) z
                (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference))
              (ContourGas.finiteLaw (G := G) z
                (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M k reference))
              reference A ≤ 2 * C * (A.card : ℝ) * Real.exp (-c * β * r)
```

- `reference` supplies the fixed interface disagreement set; it is built into each allowed gas.
- `A` and `r` are the observed window and common restriction radius.
- `m,k` are the two finite cutoffs, each containing the common local compatible family.
- `β₀,C,c` are uniform over the reference, windows, periods and cutoffs.
- The conclusion compares the two reconstructed-spin window laws through the same restricted gas.
-/

end TiltedIsing.Impl.Ising
end
