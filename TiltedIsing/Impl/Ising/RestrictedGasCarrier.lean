-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelExhaustionCarrier
public import TiltedIsing.Impl.Ising.MatchingSectorFillingBridge
public import TiltedIsing.Impl.Ising.FiberMarginal
public import TiltedIsing.Impl.Ising.RestrictedGasClusterHelpers
public import TiltedIsing.Impl.Ising.FiniteCylinderMatchingBridge
public import TiltedIsing.Impl.Lozenge.CanonicalExtension
public import TiltedIsing.Impl.PhaseTree.Finiteness
public import TiltedIsing.Impl.PhaseTree.Periods
import Mathlib.Tactic

/-!
# One interface and one contour carrier at every height cutoff

The source's fixed periodic interface is a finite plaquette support on the matching cylinder.
Every finite-height gas is then a finite subfamily of the same infinite-cylinder contour type;
its restriction map is the subtype inclusion. This removes the cutoff index from both the
interface and the contour type (§6.6.1 [`sec:ising-bubbles`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open scoped Filter

/-- Triangle inequality for quotient-coordinate boxes on the matching cylinder. -/
theorem restrictedGasDistanceWithin_triangle {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    {x y z : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)} {r s : ℕ}
    (hxy : matchingCylinderDistanceWithin x y r)
    (hyz : matchingCylinderDistanceWithin y z s) :
    matchingCylinderDistanceWithin x z (r + s) := by
  rcases hxy with ⟨d, hd, hcoord⟩
  rcases hyz with ⟨e, he, hcoord'⟩
  refine ⟨d + e, ?_, ?_, ?_, ?_⟩
  · calc
      QuotientAddGroup.mk (d + e) = QuotientAddGroup.mk d + QuotientAddGroup.mk e :=
        by rw [QuotientAddGroup.mk_add]
      _ = (x - y) + (y - z) := congrArg₂ (fun a b => a + b) hd he
      _ = x - z := by abel
  · change |d.1 + e.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.1 + e.1| ≤ |d.1| + |e.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.1 hcoord'.1
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.1 + e.2.1| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.1 + e.2.1| ≤ |d.2.1| + |e.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.2.1 hcoord'.2.1
      _ = ((r + s : ℕ) : ℤ) := by simp
  · change |d.2.2 + e.2.2| ≤ ((r + s : ℕ) : ℤ)
    calc
      |d.2.2 + e.2.2| ≤ |d.2.2| + |e.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hcoord.2.2 hcoord'.2.2
      _ = ((r + s : ℕ) : ℤ) := by simp

/-- A fixed finite-area interface on a matching cylinder. Its support is independent of any
height cutoff and is exactly the disagreement support of its reference configuration. -/
structure MatchingCylinderFiniteInterface (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) where
  reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool
  support : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))
  support_eq : (support : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) =
    matchingSectorReferenceDisagreementPlaquettes reference

namespace MatchingCylinderFiniteInterface

variable {n Θ₁ Θ₂ : ℕ+}
variable {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}

/-- The unnormalized gas carrier at cutoff `N`, viewed as a finite subset of the common
infinite-height contour carrier. -/
@[expose] def cutoff (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ) :
    Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
  matchingSectorHeightExhaustionCutoff n Θ₁ Θ₂ M N

/-- Restrict a finite-cutoff contour to the common contour carrier. This is the actual inclusion,
so its support and activity are unchanged. -/
@[expose] def restrictCutoff (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ) :
    {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.cutoff N} →
      MatchingSectorContour n Θ₁ Θ₂ M :=
  Subtype.val

theorem restrictCutoff_injective (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ) :
    Function.Injective (I.restrictCutoff N) := Subtype.val_injective

theorem restrictCutoff_mass (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ)
    (γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.cutoff N}) :
    MatchingCylinder.mass (I.restrictCutoff N γ) = MatchingCylinder.mass γ.val := rfl

theorem restrictCutoff_activity (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M)
    (N : ℕ) (β : ℝ)
    (γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.cutoff N}) :
    MatchingCylinder.activity β (I.restrictCutoff N γ) =
      MatchingCylinder.activity β γ.val := rfl

/-- A cutoff contour is admitted by the restricted gas exactly when the same common-carrier
contour is compatible with the fixed interface. -/
@[expose] def restrictedCutoff (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M)
    (N : ℕ) : Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
  matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M N I.reference

theorem mem_restrictedCutoff (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M)
    (N : ℕ) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    γ ∈ I.restrictedCutoff N ↔
      γ ∈ I.cutoff N ∧
        matchingSectorContourCompatibleWithReference I.reference γ := by
  simp [restrictedCutoff, cutoff, matchingSectorFixedInterfaceCutoff]

/-- Restriction map for the gas with contours incompatible with the fixed interface removed.
Its domain is the restricted cutoff family and its codomain remains the same common cylinder. -/
@[expose] def restrictRestrictedCutoff
    (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ) :
    {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.restrictedCutoff N} →
      MatchingSectorContour n Θ₁ Θ₂ M :=
  Subtype.val

theorem restrictRestrictedCutoff_injective
    (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ) :
    Function.Injective (I.restrictRestrictedCutoff N) := Subtype.val_injective

theorem restrictRestrictedCutoff_mass
    (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ)
    (γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.restrictedCutoff N}) :
    MatchingCylinder.mass (I.restrictRestrictedCutoff N γ) =
      MatchingCylinder.mass γ.val := rfl

theorem restrictRestrictedCutoff_activity
    (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ) (β : ℝ)
    (γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.restrictedCutoff N}) :
    MatchingCylinder.activity β (I.restrictRestrictedCutoff N γ) =
      MatchingCylinder.activity β γ.val := rfl

theorem restrictRestrictedCutoff_compatible
    (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) (N : ℕ)
    (γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.restrictedCutoff N}) :
    matchingSectorContourCompatibleWithReference I.reference
      (I.restrictRestrictedCutoff N γ) :=
  (I.mem_restrictedCutoff N γ.val).mp γ.property |>.2

theorem cutoff_mono (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M)
    {N K : ℕ} (hNK : N ≤ K) : I.cutoff N ⊆ I.cutoff K :=
  matchingSectorHeightExhaustionCutoff_mono n Θ₁ Θ₂ M hNK

theorem restrictedCutoff_mono (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M)
    {N K : ℕ} (hNK : N ≤ K) : I.restrictedCutoff N ⊆ I.restrictedCutoff K := by
  intro γ hγ
  rw [mem_restrictedCutoff] at hγ ⊢
  exact ⟨I.cutoff_mono hNK hγ.1, hγ.2⟩

/-- The inclusion from one restricted cutoff into a larger cutoff uses the monotone family. -/
@[expose] def restrictRestrictedCutoffTo
    (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M) {N K : ℕ} (hNK : N ≤ K) :
    {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.restrictedCutoff N} →
      {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ I.restrictedCutoff K} :=
  fun γ => ⟨γ.val, I.restrictedCutoff_mono hNK γ.property⟩

theorem compatible_iff_support (I : MatchingCylinderFiniteInterface n Θ₁ Θ₂ M)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingSectorContourCompatibleWithReference I.reference γ ↔
      ¬ ∃ p ∈ γ.val, ∃ q ∈ I.support,
        p = q ∨ (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj p q := by
  rw [matchingSectorContourCompatibleWithReference]
  constructor
  · intro h ⟨p, hp, q, hq, hrel⟩
    exact h ⟨p, hp, q, (Set.ext_iff.mp I.support_eq q).mp
      (Finset.mem_coe.mpr hq), hrel⟩
  · intro h ⟨p, hp, q, hq, hrel⟩
    apply h
    refine ⟨p, hp, q, ?_, hrel⟩
    exact Finset.mem_coe.mp ((Set.ext_iff.mp I.support_eq q).mpr hq)

end MatchingCylinderFiniteInterface

/-- The period lattice of a matching in the physical torus sector is the physical tilted-period
lattice. This lets a finite-cylinder erasure configuration descend to the matching cylinder.
§6.6.1 [`sec:ising-bubbles`]. -/
theorem contourSectorLattice_eq_physicalLattice
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    contourSectorLattice n Θ₁ Θ₂ M = Lozenge.physicalLattice n Θ₁ Θ₂ := by
  change matchingPeriodLattice
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) =
    Lozenge.physicalLattice n Θ₁ Θ₂
  rw [matchingPeriodLattice]
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨p, hp⟩ := t.property
    have ht : t = ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ := by
      apply Subtype.ext
      exact hp.symm
    rw [ht]
    have hgamma : matchingPeriodHom
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
        ⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩ = Lozenge.physicalPeriods n Θ₁ Θ₂ p := by
      simpa [physicalMatchingEquiv, matchingEquiv_of_injective] using hM p
    rw [hgamma]
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨diagonalPeriods n Θ₁ Θ₂ p, ⟨p, rfl⟩⟩, hM p⟩

/-- Turn the actual finite one-sheet erasure interface into the common matching-cylinder
interface carrier. Its finite support is the image of the fundamental-cell bonds counted by the
Ising energy; the equality proof shows that this image is the full disagreement boundary on the
quotient cylinder. The reference and support no longer depend on the finite height cutoff.
§6.6.1 [`sec:ising-bubbles`]. -/
@[expose] noncomputable def oneSheetInterfaceMatchingCylinderFiniteInterface
    (n Θ₁ Θ₂ : ℕ+) (M₀ : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M₀)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    MatchingCylinderFiniteInterface n Θ₁ Θ₂ M := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let τ : Cube → Bool := I.1.1
  have hperiod : ∀ v ∈ matchingPeriodLattice P, Function.Periodic τ v := by
    intro v hv c
    have hper : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v := by
      apply (Lozenge.mem_physicalLattice n Θ₁ Θ₂ v).mp
      rw [← contourSectorLattice_eq_physicalLattice n Θ₁ Θ₂ M hM]
      exact hv
    exact (TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M₀ τ I.1.2
      (show TiltedIsing.InPeriodLattice n Θ₁ Θ₂ ((c + v) - c) by simpa using hper)).symm
  let reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool :=
    finiteCylinderConfigDescend P τ
  let support : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :=
    (oneSheetInterfaceSupport n Θ₁ Θ₂ M₀ I).image (matchingCylinderPlaquetteMk P)
  have hsupport : (support : Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) =
      matchingSectorReferenceDisagreementPlaquettes reference := by
    ext p
    rcases p with ⟨q, i⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
    constructor
    · intro hp
      change reference (QuotientAddGroup.mk c) ≠
        reference (QuotientAddGroup.mk c + QuotientAddGroup.mk (TiltedIsing.unitVec i))
      obtain ⟨b, hb, hproj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      rcases b with ⟨d, j⟩
      have hji : j = i := congrArg Prod.snd hproj
      subst j
      have hquot : (QuotientAddGroup.mk d : CubeClass
          (contourSectorLattice n Θ₁ Θ₂ M)) = QuotientAddGroup.mk c :=
        congrArg Prod.fst hproj
      have hquotNext : (QuotientAddGroup.mk (d + TiltedIsing.unitVec i) : CubeClass
          (contourSectorLattice n Θ₁ Θ₂ M)) =
          QuotientAddGroup.mk (c + TiltedIsing.unitVec i) := by
        have h := congrArg (fun q : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) =>
          q + QuotientAddGroup.mk (TiltedIsing.unitVec i)) hquot
        simpa only [← QuotientAddGroup.mk_add] using h
      have hcoords : 0 ≤ d.1 ∧ d.1 < ((n : ℕ) : ℤ) ∧
          0 ≤ d.2.1 ∧ d.2.1 < ((n : ℕ) : ℤ) ∧
            τ d ≠ τ (d + TiltedIsing.unitVec i) := by
        change (d, i) ∈
          (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M₀ τ I.1.2).toFinset at hb
        exact (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M₀ τ I.1.2).mem_toFinset.mp hb
      have hdref : reference (QuotientAddGroup.mk d) = τ d :=
        finiteCylinderConfigDescend_mk P τ hperiod d
      have hcRef : reference (QuotientAddGroup.mk c) = τ c :=
        finiteCylinderConfigDescend_mk P τ hperiod c
      have hdrefNext : reference (QuotientAddGroup.mk (d + TiltedIsing.unitVec i)) =
          τ (d + TiltedIsing.unitVec i) :=
        finiteCylinderConfigDescend_mk P τ hperiod (d + TiltedIsing.unitVec i)
      have hcRefNext : reference (QuotientAddGroup.mk (c + TiltedIsing.unitVec i)) =
          τ (c + TiltedIsing.unitVec i) :=
        finiteCylinderConfigDescend_mk P τ hperiod (c + TiltedIsing.unitVec i)
      intro heq
      exact hcoords.2.2.2.2 (by
        calc
          τ d = reference (QuotientAddGroup.mk d) := hdref.symm
          _ = reference (QuotientAddGroup.mk c) := congrArg reference hquot
          _ = reference (QuotientAddGroup.mk (c + TiltedIsing.unitVec i)) := heq
          _ = reference (QuotientAddGroup.mk (d + TiltedIsing.unitVec i)) :=
            congrArg reference hquotNext.symm
          _ = τ (d + TiltedIsing.unitVec i) := hdrefNext)
    · intro hp
      change reference (QuotientAddGroup.mk c) ≠
        reference (QuotientAddGroup.mk c + QuotientAddGroup.mk (TiltedIsing.unitVec i)) at hp
      rw [← QuotientAddGroup.mk_add] at hp
      change finiteCylinderConfigDescend P τ (QuotientAddGroup.mk c) ≠
        finiteCylinderConfigDescend P τ (QuotientAddGroup.mk (c + TiltedIsing.unitVec i)) at hp
      rw [finiteCylinderConfigDescend_mk P τ hperiod c,
        finiteCylinderConfigDescend_mk P τ hperiod (c + TiltedIsing.unitVec i)] at hp
      have hdis : τ c ≠ τ (c + TiltedIsing.unitVec i) := hp
      obtain ⟨d, hdc, hdx₀, hdxn, hdy₀, hdyn⟩ :=
        TiltedIsing.Impl.exists_fundamental_cube n Θ₁ Θ₂ c
      have hperiodDC : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (d - c) := hdc
      have hspin : τ c = τ d :=
        TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M₀ τ I.1.2 hperiodDC
      have hspinNext : τ (c + TiltedIsing.unitVec i) =
          τ (d + TiltedIsing.unitVec i) := by
        apply TiltedIsing.Impl.spin_eq_of_period n Θ₁ Θ₂ M₀ τ I.1.2
        convert hperiodDC using 1 <;> abel
      have hdisD : τ d ≠ τ (d + TiltedIsing.unitVec i) := by
        intro heq
        apply hdis
        rw [hspin, hspinNext, heq]
      have hbond : (d, i) ∈ oneSheetInterfaceSupport n Θ₁ Θ₂ M₀ I := by
        change (d, i) ∈ (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M₀ τ I.1.2).toFinset
        exact (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ M₀ τ I.1.2).mem_toFinset.mpr
          ⟨hdx₀, hdxn, hdy₀, hdyn, hdisD⟩
      have hquot : (QuotientAddGroup.mk d : CubeClass
          (contourSectorLattice n Θ₁ Θ₂ M)) = QuotientAddGroup.mk c := by
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        rw [contourSectorLattice_eq_physicalLattice n Θ₁ Θ₂ M hM]
        exact (Lozenge.mem_physicalLattice n Θ₁ Θ₂ (d - c)).mpr hperiodDC
      refine Finset.mem_coe.mpr ?_
      apply Finset.mem_image.mpr
      refine ⟨(d, i), hbond, ?_⟩
      exact Prod.ext hquot rfl
  exact ⟨reference, support, hsupport⟩

end TiltedIsing.Impl.Ising

end
