-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffRootedWeight
public import TiltedIsing.Impl.Ising.RestrictedGasReserve
public import TiltedIsing.Impl.Interface.TranslateBoundary
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Algebra of the rooted cutoff error

The final comparison in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`], separates into the
summed logarithmic boundary tail and the error in the number of fitting translates. This
module records the exponential and normalization algebra used after those two estimates.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft

/-- Plaquettes on the physical quotient cylinder. -/
abbrev PhysicalQuotientPlaquette (n Θ₁ Θ₂ : ℕ+) :=
  Plaquette (physicalLattice n Θ₁ Θ₂)

/-- Identify the physical tilted quotient with the matching-sector quotient. The period
subgroup equality is the physical-sector theorem, so this is only a change of carrier. -/
@[expose] noncomputable def physicalMatchingCubeEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    CubeClass (physicalLattice n Θ₁ Θ₂) ≃+
      CubeClass (contourSectorLattice n Θ₁ Θ₂ M) := by
  let hsub : (physicalLattice n Θ₁ Θ₂).map (AddEquiv.refl Cube) =
      contourSectorLattice n Θ₁ Θ₂ M := by
    rw [← contourSectorLattice_eq_physicalLattice n Θ₁ Θ₂ M hM]
    exact AddSubgroup.map_id _
  exact QuotientAddGroup.congr _ _ (AddEquiv.refl Cube) hsub

/-- The induced equivalence on quotient plaquettes. -/
@[expose] noncomputable def physicalMatchingPlaquetteEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) :
    PhysicalQuotientPlaquette n Θ₁ Θ₂ ≃
      Plaquette (contourSectorLattice n Θ₁ Θ₂ M) := by
  exact Equiv.prodCongr (physicalMatchingCubeEquiv M hM).toEquiv (Equiv.refl _)

@[simp] theorem physicalMatchingPlaquetteEquiv_mk
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (c : Cube) (i : Fin 3) :
    physicalMatchingPlaquetteEquiv M hM
      (QuotientAddGroup.mk c, i) =
        (QuotientAddGroup.mk c, i) := by
  simp [physicalMatchingPlaquetteEquiv, physicalMatchingCubeEquiv,
    QuotientAddGroup.congr]

@[simp] theorem physicalMatchingCubeEquiv_mk
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (c : Cube) :
    physicalMatchingCubeEquiv M hM (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk c := by
  simp [physicalMatchingCubeEquiv, QuotientAddGroup.congr]

@[simp] theorem physicalMatchingCubeEquiv_symm_mk
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (c : Cube) :
    (physicalMatchingCubeEquiv M hM).symm (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk c := by
  apply (physicalMatchingCubeEquiv M hM).injective
  simp

theorem physicalMatchingDistanceWithin_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (x y : CubeClass (physicalLattice n Θ₁ Θ₂)) (r : ℕ) :
    matchingSectorDistanceWithin
        (physicalMatchingCubeEquiv M hM x)
        (physicalMatchingCubeEquiv M hM y) r ↔
      matchingSectorDistanceWithin x y r := by
  constructor
  · rintro ⟨d, hd, hx, hy, hz⟩
    refine ⟨d, ?_, hx, hy, hz⟩
    have h := congrArg (physicalMatchingCubeEquiv M hM).symm hd
    simpa only [physicalMatchingCubeEquiv_symm_mk, map_sub,
      AddEquiv.symm_apply_apply] using h
  · rintro ⟨d, hd, hx, hy, hz⟩
    refine ⟨d, ?_, hx, hy, hz⟩
    have h := congrArg (physicalMatchingCubeEquiv M hM) hd
    simpa only [physicalMatchingCubeEquiv_mk, map_sub,
      AddEquiv.apply_symm_apply] using h

/-- The linear part of the physical tilted height, which is additive on cube translations.
The constant half-cell offset in `interfaceTiltedHeight` is deliberately removed. -/
@[expose] def physicalTiltedHeightDelta (n Θ₁ Θ₂ : ℕ+) : Cube →+ ℝ where
  toFun c := (c.2.2 : ℝ) +
    (((Θ₁ : ℕ) : ℝ) / (n : ℕ)) * c.1 +
    (((Θ₂ : ℕ) : ℝ) / (n : ℕ)) * c.2.1
  map_zero' := by simp
  map_add' c d := by
    simp only [Prod.add_def, Int.cast_add]
    ring

private theorem physicalTiltedHeightDelta_zero_of_period
    (n Θ₁ Θ₂ : ℕ+) {v : Cube} (hv : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ v) :
    physicalTiltedHeightDelta n Θ₁ Θ₂ v = 0 := by
  rcases hv with ⟨a, b, rfl⟩
  dsimp [physicalTiltedHeightDelta]
  have hn : (0 : ℝ) < (n : ℕ) := by positivity
  field_simp
  push_cast
  ring

/-- The tilted-height increment descends to the physical quotient by the period lattice. -/
@[expose] def physicalTiltedHeightDeltaQuotient (n Θ₁ Θ₂ : ℕ+) :
    CubeClass (physicalLattice n Θ₁ Θ₂) →+ ℝ :=
  QuotientAddGroup.lift (physicalLattice n Θ₁ Θ₂)
    (physicalTiltedHeightDelta n Θ₁ Θ₂) (by
      intro v hv
      exact physicalTiltedHeightDelta_zero_of_period n Θ₁ Θ₂
        ((mem_physicalLattice n Θ₁ Θ₂ v).mp hv))

@[simp] theorem physicalTiltedHeightDeltaQuotient_mk (n Θ₁ Θ₂ : ℕ+)
    (c : Cube) :
    physicalTiltedHeightDeltaQuotient n Θ₁ Θ₂ (QuotientAddGroup.mk c) =
      physicalTiltedHeightDelta n Θ₁ Θ₂ c := by
  simp [physicalTiltedHeightDeltaQuotient]

/-- The actual tilted height on physical quotient plaquettes. -/
@[expose] def physicalQuotientTiltedHeight (n Θ₁ Θ₂ : ℕ+)
    (x : CubeClass (physicalLattice n Θ₁ Θ₂)) : ℝ :=
  interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, 0) +
    physicalTiltedHeightDeltaQuotient n Θ₁ Θ₂ x

@[simp] theorem physicalQuotientTiltedHeight_mk (n Θ₁ Θ₂ : ℕ+)
    (c : Cube) :
    physicalQuotientTiltedHeight n Θ₁ Θ₂ (QuotientAddGroup.mk c) =
      interfaceTiltedHeight n Θ₁ Θ₂ c := by
  simp [physicalQuotientTiltedHeight, physicalTiltedHeightDelta,
    interfaceTiltedHeight]
  ring

/-- The physical quotient ℓ∞ metric controls tilted-height differences with the slope-uniform
Lipschitz constant (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem physicalQuotientHeight_diff_le_of_distance
    (n Θ₁ Θ₂ : ℕ+) {x y : CubeClass (physicalLattice n Θ₁ Θ₂)} {r : ℕ}
    (hxy : matchingSectorDistanceWithin x y r) :
    |physicalQuotientTiltedHeight n Θ₁ Θ₂ x -
      physicalQuotientTiltedHeight n Θ₁ Θ₂ y| ≤
      (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) * r := by
  rcases hxy with ⟨d, hd, hdx, hdy, hdz⟩
  have hmap := congrArg (physicalTiltedHeightDeltaQuotient n Θ₁ Θ₂) hd
  simp only [physicalTiltedHeightDeltaQuotient_mk, map_sub] at hmap
  have hheight :
      physicalQuotientTiltedHeight n Θ₁ Θ₂ x -
        physicalQuotientTiltedHeight n Θ₁ Θ₂ y =
      physicalTiltedHeightDelta n Θ₁ Θ₂ d := by
    dsimp [physicalQuotientTiltedHeight]
    calc
      (interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, 0) +
          physicalTiltedHeightDeltaQuotient n Θ₁ Θ₂ x) -
          (interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, 0) +
            physicalTiltedHeightDeltaQuotient n Θ₁ Θ₂ y) =
        physicalTiltedHeightDeltaQuotient n Θ₁ Θ₂ x -
          physicalTiltedHeightDeltaQuotient n Θ₁ Θ₂ y := by ring
      _ = physicalTiltedHeightDelta n Θ₁ Θ₂ d := hmap.symm
  rw [hheight]
  have hx : |(d.1 : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hdx
  have hy : |(d.2.1 : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hdy
  have hz : |(d.2.2 : ℝ)| ≤ (r : ℝ) := by exact_mod_cast hdz
  have ha : 0 ≤ ((Θ₁ : ℕ) : ℝ) / (n : ℕ) := by positivity
  have hb : 0 ≤ ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := by positivity
  have hr : 0 ≤ (r : ℝ) := by positivity
  unfold physicalTiltedHeightDelta
  calc
    |(d.2.2 : ℝ) + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) * d.1 +
        ((Θ₂ : ℕ) : ℝ) / (n : ℕ) * d.2.1| ≤
      |(d.2.2 : ℝ)| +
        |((Θ₁ : ℕ) : ℝ) / (n : ℕ) * d.1| +
        |((Θ₂ : ℕ) : ℝ) / (n : ℕ) * d.2.1| := by
          calc
            |((d.2.2 : ℝ) + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) * d.1) +
                ((Θ₂ : ℕ) : ℝ) / (n : ℕ) * d.2.1| ≤
                |(d.2.2 : ℝ) + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) * d.1| +
                  |((Θ₂ : ℕ) : ℝ) / (n : ℕ) * d.2.1| := abs_add_le _ _
            _ ≤ |(d.2.2 : ℝ)| +
                |((Θ₁ : ℕ) : ℝ) / (n : ℕ) * d.1| +
                |((Θ₂ : ℕ) : ℝ) / (n : ℕ) * d.2.1| := by
                  nlinarith [abs_add_le ((d.2.2 : ℝ))
                    (((Θ₁ : ℕ) : ℝ) / (n : ℕ) * d.1)]
    _ ≤ (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) +
          ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) * r := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [mul_le_mul_of_nonneg_left hx ha,
        mul_le_mul_of_nonneg_left hy hb]

/-- Cutoff boundary on the physical quotient cylinder. -/
@[expose] def physicalQuotientSlabBoundary (n Θ₁ Θ₂ : ℕ+) (N : ℕ) :
    Set (PhysicalQuotientPlaquette n Θ₁ Θ₂) :=
  {q | ∃ c, q.1 = QuotientAddGroup.mk c ∧
    (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c ∨
      TiltedIsing.InTopSlab n Θ₁ Θ₂ N c)}

/-- Vertical translation on the physical quotient cylinder. -/
@[expose] def physicalQuotientVerticalShift (n Θ₁ Θ₂ : ℕ+) (k : ℤ)
    (p : PhysicalQuotientPlaquette n Θ₁ Θ₂) : PhysicalQuotientPlaquette n Θ₁ Θ₂ :=
  (p.1 + QuotientAddGroup.mk (0, 0, k), p.2)

@[simp] theorem physicalQuotientTiltedHeight_verticalShift
    (n Θ₁ Θ₂ : ℕ+) (k : ℤ) (p : PhysicalQuotientPlaquette n Θ₁ Θ₂) :
    physicalQuotientTiltedHeight n Θ₁ Θ₂
        (physicalQuotientVerticalShift n Θ₁ Θ₂ k p).1 =
      physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + k := by
  change interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, 0) +
      physicalTiltedHeightDeltaQuotient n Θ₁ Θ₂
        (p.1 + QuotientAddGroup.mk (0, 0, k)) = _
  rw [map_add, physicalTiltedHeightDeltaQuotient_mk]
  simp [physicalQuotientTiltedHeight, physicalTiltedHeightDelta]
  ring

/-- Source target for the geometry used in the translate-tail summation: for every pair of a
vertically shifted interface plaquette and a top/bottom slab plaquette, quotient distance is at
least the distance to the nearer allowed-shift endpoint, up to one local height increment. -/
theorem physicalInterface_shift_distance_to_slab
    (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (S : Finset (PhysicalQuotientPlaquette n Θ₁ Θ₂)) (lo hi k : ℤ)
    (_hlo : lo ≤ k) (_hhi : k ≤ hi)
    (K : ℝ)
    (hK : K = 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
    (hUpper : ∀ p ∈ S,
      physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + hi ≤ N + K)
    (hLower : ∀ p ∈ S,
      -(N : ℝ) - K ≤ physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + lo) :
    ∀ p ∈ S, ∀ q ∈ physicalQuotientSlabBoundary n Θ₁ Θ₂ N,
      ∀ r : ℕ, matchingSectorDistanceWithin
        (physicalQuotientVerticalShift n Θ₁ Θ₂ k p).1 q.1 r →
        (min (k - lo) (hi - k) : ℝ) ≤
          (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) * r +
            (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) := by
  intro p hp q hq r hdist
  change ∃ c, q.1 = QuotientAddGroup.mk c ∧
    (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c ∨
      TiltedIsing.InTopSlab n Θ₁ Θ₂ N c) at hq
  rcases hq with ⟨c, hqeq, hboundary⟩
  have hqheight := congrArg (physicalQuotientTiltedHeight n Θ₁ Θ₂) hqeq
  rw [physicalQuotientTiltedHeight_mk] at hqheight
  have hK' : 0 ≤ K := by rw [hK]; positivity
  have hKshift :
      K = 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := hK
  have hLipschitz := physicalQuotientHeight_diff_le_of_distance n Θ₁ Θ₂ hdist
  rcases hboundary with hbottom | htop
  · have hq : interfaceTiltedHeight n Θ₁ Θ₂ c <
      -(N : ℝ) := (inBottomSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N c).mp hbottom
    have hp' := hLower p hp
    rw [physicalQuotientTiltedHeight_verticalShift] at hLipschitz
    have hLipschitz' :
        |physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + k -
          interfaceTiltedHeight n Θ₁ Θ₂ c| ≤
          (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) * r := by
      simpa [hqheight] using hLipschitz
    have hsep :
        (k - lo : ℝ) - K ≤
          |physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + k -
            interfaceTiltedHeight n Θ₁ Θ₂ c| := by
      have hdelta :
          (k - lo : ℝ) - K ≤
            physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + k -
              interfaceTiltedHeight n Θ₁ Θ₂ c := by
        linarith [hp', hq]
      exact hdelta.trans (le_abs_self _)
    have hdist' := hsep.trans hLipschitz'
    have hkcast : (min (k - lo) (hi - k) : ℝ) ≤ (k - lo : ℝ) := by
      exact_mod_cast min_le_left (k - lo) (hi - k)
    nlinarith [hKshift]
  · have hq : (N : ℝ) < interfaceTiltedHeight n Θ₁ Θ₂ c :=
        (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N c).mp htop
    have hp' := hUpper p hp
    rw [physicalQuotientTiltedHeight_verticalShift] at hLipschitz
    have hLipschitz' :
        |physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + k -
          interfaceTiltedHeight n Θ₁ Θ₂ c| ≤
          (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) * r := by
      simpa [hqheight] using hLipschitz
    have hsep :
        (hi - k : ℝ) - K ≤
          |physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + k -
            interfaceTiltedHeight n Θ₁ Θ₂ c| := by
      have hdelta :
          (hi - k : ℝ) - K ≤
            interfaceTiltedHeight n Θ₁ Θ₂ c -
              (physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + k) := by
        linarith [hp', hq]
      rw [abs_sub_comm]
      exact hdelta.trans (le_abs_self _)
    have hdist' := hsep.trans hLipschitz'
    have hkcast : (min (k - lo) (hi - k) : ℝ) ≤ (hi - k : ℝ) := by
      exact_mod_cast min_le_right (k - lo) (hi - k)
    nlinarith [hKshift]

/-- Every pair of physical quotient anchors has finite quotient box distance. -/
private theorem physicalQuotientDistance_exists
    (n Θ₁ Θ₂ : ℕ+) (x y : CubeClass (physicalLattice n Θ₁ Θ₂)) :
    ∃ r : ℕ, matchingSectorDistanceWithin x y r := by
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (x - y)
  let r := max ((|d.1|).toNat)
    (max ((|d.2.1|).toNat) ((|d.2.2|).toNat))
  have hdx : |d.1| ≤ (r : ℤ) := by
    have hcast : ((|d.1|).toNat : ℤ) = |d.1| := Int.toNat_of_nonneg (abs_nonneg _)
    rw [← hcast]
    exact_mod_cast (le_max_left ((|d.1|).toNat)
      (max ((|d.2.1|).toNat) ((|d.2.2|).toNat)))
  have hdy : |d.2.1| ≤ (r : ℤ) := by
    have hcast : ((|d.2.1|).toNat : ℤ) = |d.2.1| := Int.toNat_of_nonneg (abs_nonneg _)
    rw [← hcast]
    exact_mod_cast (le_trans (le_max_left ((|d.2.1|).toNat) ((|d.2.2|).toNat))
      (le_max_right ((|d.1|).toNat)
        (max ((|d.2.1|).toNat) ((|d.2.2|).toNat))))
  have hdz : |d.2.2| ≤ (r : ℤ) := by
    have hcast : ((|d.2.2|).toNat : ℤ) = |d.2.2| := Int.toNat_of_nonneg (abs_nonneg _)
    rw [← hcast]
    exact_mod_cast (le_trans (le_max_right ((|d.2.1|).toNat) ((|d.2.2|).toNat))
      (le_max_right ((|d.1|).toNat)
        (max ((|d.2.1|).toNat) ((|d.2.2|).toNat))))
  exact ⟨r, d, hd, hdx, hdy, hdz⟩

/-- Distance on the physical quotient cylinder between a finite support and a boundary set. -/
@[expose] def physicalQuotientInterfaceBoundaryDistance
    (n Θ₁ Θ₂ : ℕ+)
    (S : Finset (PhysicalQuotientPlaquette n Θ₁ Θ₂))
    (B : Set (PhysicalQuotientPlaquette n Θ₁ Θ₂)) : ℕ :=
  sInf {r : ℕ | ∃ p ∈ S, ∃ q ∈ B,
    matchingSectorDistanceWithin p.1 q.1 r}

theorem physicalQuotientSlabBoundary_nonempty
    (n Θ₁ Θ₂ : ℕ+) (N : ℕ) :
    (physicalQuotientSlabBoundary n Θ₁ Θ₂ N).Nonempty := by
  let c : Cube := (0, 0, (N : ℤ) + 1)
  refine ⟨(QuotientAddGroup.mk c, 0), ⟨c, rfl, Or.inr ?_⟩⟩
  apply (inTopSlab_iff_interfaceTiltedHeight n Θ₁ Θ₂ N c).mpr
  dsimp [interfaceTiltedHeight, c]
  push_cast
  have hθ₁ : 0 ≤ ((Θ₁ : ℕ) : ℝ) / (n : ℕ) := by positivity
  have hθ₂ : 0 ≤ ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := by positivity
  have hN : 0 ≤ (N : ℝ) := by positivity
  have hfrac : 0 ≤ (((Θ₁ : ℕ) : ℝ) * (0 + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * (0 + 1 / 2)) / (n : ℕ) := by positivity
  nlinarith

/-- For a nonempty finite support and nonempty exterior, the quotient distance is attained. -/
private theorem physicalQuotientInterfaceBoundaryDistance_attained
    (n Θ₁ Θ₂ : ℕ+)
    (S : Finset (PhysicalQuotientPlaquette n Θ₁ Θ₂))
    (B : Set (PhysicalQuotientPlaquette n Θ₁ Θ₂))
    (hS : S.Nonempty) (hB : B.Nonempty) :
    ∃ p ∈ S, ∃ q ∈ B,
      matchingSectorDistanceWithin p.1 q.1
        (physicalQuotientInterfaceBoundaryDistance n Θ₁ Θ₂ S B) := by
  classical
  obtain ⟨p, hp⟩ := hS
  obtain ⟨q, hq⟩ := hB
  obtain ⟨r, hr⟩ := physicalQuotientDistance_exists n Θ₁ Θ₂ p.1 q.1
  let R : Set ℕ := {r | ∃ p ∈ S, ∃ q ∈ B,
    matchingSectorDistanceWithin p.1 q.1 r}
  have hR : R.Nonempty := ⟨r, p, hp, q, hq, hr⟩
  have hmin : physicalQuotientInterfaceBoundaryDistance n Θ₁ Θ₂ S B ∈ R :=
    Nat.sInf_mem hR
  simpa [R, physicalQuotientInterfaceBoundaryDistance] using hmin

/-- Translate a finite physical interface support by an integer vertical displacement. -/
@[expose] noncomputable def physicalQuotientShiftedSupport
    (n Θ₁ Θ₂ : ℕ+) (k : ℤ)
    (S : Finset (PhysicalQuotientPlaquette n Θ₁ Θ₂)) :
    Finset (PhysicalQuotientPlaquette n Θ₁ Θ₂) := by
  classical
  exact S.image (physicalQuotientVerticalShift n Θ₁ Θ₂ k)

/-- Pairwise quotient-distance clearance under uniform endpoint height bounds. -/
theorem physicalInterface_shift_quotientDistance
    (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (S : Finset (PhysicalQuotientPlaquette n Θ₁ Θ₂)) (lo hi k : ℤ)
    (_hlo : lo ≤ k) (_hhi : k ≤ hi) (hS : S.Nonempty)
    (K : ℝ)
    (hK : K = 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
    (hUpper : ∀ p ∈ S,
      physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + hi ≤ N + K)
    (hLower : ∀ p ∈ S,
      -(N : ℝ) - K ≤ physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + lo) :
    (min (k - lo) (hi - k) : ℝ) ≤
      K * (physicalQuotientInterfaceBoundaryDistance n Θ₁ Θ₂
        (physicalQuotientShiftedSupport n Θ₁ Θ₂ k S)
        (physicalQuotientSlabBoundary n Θ₁ Θ₂ N) : ℝ) + K := by
  classical
  let Sshift := physicalQuotientShiftedSupport n Θ₁ Θ₂ k S
  let B := physicalQuotientSlabBoundary n Θ₁ Θ₂ N
  let D := physicalQuotientInterfaceBoundaryDistance n Θ₁ Θ₂ Sshift B
  have hSshift : Sshift.Nonempty := by
    obtain ⟨p, hp⟩ := hS
    refine ⟨physicalQuotientVerticalShift n Θ₁ Θ₂ k p, ?_⟩
    simpa [Sshift, physicalQuotientShiftedSupport] using
      (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  have hB := physicalQuotientSlabBoundary_nonempty n Θ₁ Θ₂ N
  obtain ⟨p', hp', q', hq', hdist⟩ :=
    physicalQuotientInterfaceBoundaryDistance_attained n Θ₁ Θ₂ Sshift B hSshift hB
  rcases Finset.mem_image.mp (show p' ∈
      S.image (physicalQuotientVerticalShift n Θ₁ Θ₂ k) by
        simpa [Sshift, physicalQuotientShiftedSupport] using hp') with ⟨p, hp, hshift⟩
  subst p'
  have hpair := physicalInterface_shift_distance_to_slab n Θ₁ Θ₂ N S lo hi k
    _hlo _hhi K hK hUpper hLower p hp q' hq' D hdist
  simpa [D, B, Sshift, hK] using hpair

/-- A coordinate-bond height increment is nonnegative and at most the slope-uniform local
constant. -/
private theorem physicalTiltedHeight_unit_increment_bounds
    (n Θ₁ Θ₂ : ℕ+) (c : Cube) (i : Fin 3) :
    0 ≤ interfaceTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) -
        interfaceTiltedHeight n Θ₁ Θ₂ c ∧
      interfaceTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) -
        interfaceTiltedHeight n Θ₁ Θ₂ c ≤
          1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := by
  let K : ℝ := 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)
  have hinc (j : Fin 3) :
      0 ≤ ![((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ), 1] j ∧
        ![((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ), 1] j ≤
          K := by
    have ha : 0 ≤ ((Θ₁ : ℕ) : ℝ) / (n : ℕ) := by positivity
    have hb : 0 ≤ ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := by positivity
    fin_cases j <;>
      norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      dsimp [K] <;> constructor <;> linarith
  rw [interfaceTiltedHeight_unit]
  simpa [K] using hinc i

/-- Quotient-cylinder plaquettes of the physical disagreement bonds in one horizontal period
cell. The support is finite and counts each source area plaquette once. -/
@[expose] noncomputable def physicalInterfaceRootSupport
    (n Θ₁ Θ₂ : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    Finset (PhysicalQuotientPlaquette n Θ₁ Θ₂) := by
  classical
  let N := I.1.2.choose
  have hcfg : I.1.1 ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N := I.1.2.choose_spec.1
  exact (interfaceCellBonds_finite n Θ₁ Θ₂ N I.1.1 hcfg).toFinset.image
    (fun b => (QuotientAddGroup.mk b.1, b.2))

theorem physicalInterfaceRootSupport_mem
    (n Θ₁ Θ₂ : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (p : PhysicalQuotientPlaquette n Θ₁ Θ₂) :
    p ∈ physicalInterfaceRootSupport n Θ₁ Θ₂ I ↔
      ∃ b ∈ interfaceCellBonds n I.1.1, p = (QuotientAddGroup.mk b.1, b.2) := by
  classical
  simp only [physicalInterfaceRootSupport, Finset.mem_image,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨b, hb, hp⟩
    exact ⟨b, hb, hp.symm⟩
  · rintro ⟨b, hb, hp⟩
    exact ⟨b, hb, hp.symm⟩

/-- The rooted surface support transported to the matching-sector plaquette carrier. -/
@[expose] noncomputable def physicalMatchingShiftedSupport
    {n Θ₁ Θ₂ : ℕ+} (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (root : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (k : ℤ) : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := by
  classical
  exact (physicalQuotientShiftedSupport n Θ₁ Θ₂ k
    (physicalInterfaceRootSupport n Θ₁ Θ₂ root)).map
      (physicalMatchingPlaquetteEquiv M hM).toEmbedding

/-- The common-carrier support of a band translate is the image of the rooted physical
disagreement support under the quotient identification and the same vertical shift. -/
theorem physicalMatchingFiniteInterface_support_eq_shiftedRoot
    {n Θ₁ Θ₂ : ℕ+} (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) (root : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (k : ℤ)
    (hspin : I.1.1 = interfaceVerticalTranslate root.1.1 k) :
    physicalMatchingShiftedSupport M hM root k =
      (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).support := by
  classical
  let P := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM
  have hF : F.support = (oneSheetInterfaceSupport n Θ₁ Θ₂ N I).image
      (matchingCylinderPlaquetteMk P) := rfl
  let v : Cube := (0, 0, k)
  have hbondMem (c : Cube) (i : Fin 3) :
      (c, i) ∈ interfaceCellBonds n I.1.1 ↔
        (c - v, i) ∈ interfaceCellBonds n root.1.1 := by
    constructor
    · intro hb
      rcases hb with ⟨hc₀, hcₙ, hd₀, hdₙ, hdis⟩
      have hdis' : root.1.1 (c - v) ≠
          root.1.1 (c - v + TiltedIsing.unitVec i) := by
        have h := hdis
        rw [hspin] at h
        change interfaceVerticalTranslate root.1.1 k c ≠
          interfaceVerticalTranslate root.1.1 k (c + TiltedIsing.unitVec i) at h
        have hleft : c - v = c + (0, 0, -k) := by
          dsimp [v]
          ext <;> simp [Prod.add_def] <;> ring
        have hright : c - v + TiltedIsing.unitVec i =
            c + TiltedIsing.unitVec i + (0, 0, -k) := by
          dsimp [v]
          ext <;> simp [Prod.add_def] <;> abel
        have h' := h
        simp only [interfaceVerticalTranslate] at h'
        rw [← hleft, ← hright] at h'
        exact h'
      refine ⟨?_, ?_, ?_, ?_, hdis'⟩
      · simpa [v, Prod.add_def] using hc₀
      · simpa [v, Prod.add_def] using hcₙ
      · simpa [v, Prod.add_def] using hd₀
      · simpa [v, Prod.add_def] using hdₙ
    · intro hb
      rcases hb with ⟨hc₀, hcₙ, hd₀, hdₙ, hdis⟩
      have hdis' : I.1.1 c ≠ I.1.1 (c + TiltedIsing.unitVec i) := by
        rw [hspin]
        change interfaceVerticalTranslate root.1.1 k c ≠
          interfaceVerticalTranslate root.1.1 k (c + TiltedIsing.unitVec i)
        have hleft : c - v = c + (0, 0, -k) := by
          dsimp [v]
          ext <;> simp [Prod.add_def] <;> ring
        have hright : c + TiltedIsing.unitVec i - v =
            c - v + TiltedIsing.unitVec i := by
          dsimp [v]
          ext <;> simp [Prod.add_def] <;> abel
        have hright' : c + TiltedIsing.unitVec i + (0, 0, -k) =
            c - v + TiltedIsing.unitVec i := by
          calc
            c + TiltedIsing.unitVec i + (0, 0, -k) =
                c + TiltedIsing.unitVec i - v := by
                  dsimp [v]
                  ext <;> simp [Prod.add_def] <;> ring
            _ = c - v + TiltedIsing.unitVec i := hright
        simp only [interfaceVerticalTranslate]
        rw [← hleft, hright']
        exact hdis
      refine ⟨?_, ?_, ?_, ?_, hdis'⟩
      · simpa [v, Prod.add_def] using hc₀
      · simpa [v, Prod.add_def] using hcₙ
      · simpa [v, Prod.add_def] using hd₀
      · simpa [v, Prod.add_def] using hdₙ
  apply Finset.ext
  intro q
  constructor
  · intro hq
    rcases Finset.mem_map.mp hq with ⟨p, hp, hqp⟩
    rcases Finset.mem_image.mp hp with ⟨p₀, hp₀, hpShift⟩
    obtain ⟨b, hb, rfl⟩ := (physicalInterfaceRootSupport_mem n Θ₁ Θ₂ root p₀).mp hp₀
    rcases b with ⟨c, i⟩
    have hrootBond : (c, i) ∈ interfaceCellBonds n root.1.1 := hb
    have hcv : c + v - v = c := by
      dsimp [v]
      ext <;> simp [Prod.add_def] <;> ring
    have hbandBond : (c + v, i) ∈ interfaceCellBonds n I.1.1 := by
      apply (hbondMem (c + v) i).2
      rw [hcv]
      exact hrootBond
    have hbandFin : (c + v, i) ∈ oneSheetInterfaceSupport n Θ₁ Θ₂ N I := by
      change (c + v, i) ∈
        (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ N I.1.1 I.1.2).toFinset
      exact (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ N I.1.1 I.1.2).mem_toFinset.mpr
        (by simpa [interfaceCellBonds, TiltedIsing.unitVec] using hbandBond)
    have hFmem : matchingCylinderPlaquetteMk P (c + v, i) ∈ F.support := by
      rw [hF]
      exact Finset.mem_image.mpr ⟨(c + v, i), hbandFin, rfl⟩
    have hmap : (physicalMatchingPlaquetteEquiv M hM).toEmbedding
        (physicalQuotientVerticalShift n Θ₁ Θ₂ k (QuotientAddGroup.mk c, i)) =
          matchingCylinderPlaquetteMk P (c + v, i) := by
      change physicalMatchingPlaquetteEquiv M hM
          (QuotientAddGroup.mk (c + v), i) = (QuotientAddGroup.mk (c + v), i)
      rw [physicalMatchingPlaquetteEquiv_mk]
    have htransport : (physicalMatchingPlaquetteEquiv M hM).toEmbedding p =
        matchingCylinderPlaquetteMk P (c + v, i) := by
      rw [← hpShift]
      exact hmap
    rw [← hqp, htransport]
    exact hFmem
  · intro hq
    change q ∈ F.support at hq
    rw [hF] at hq
    rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
    rcases b with ⟨c, i⟩
    have hbond := (TiltedIsing.isingEnergy_bonds_finite n Θ₁ Θ₂ N I.1.1 I.1.2).mem_toFinset.mp hb
    have hbandBond : (c, i) ∈ interfaceCellBonds n I.1.1 := by
      simpa [interfaceCellBonds, TiltedIsing.unitVec] using hbond
    have hrootBond : (c - v, i) ∈ interfaceCellBonds n root.1.1 :=
      (hbondMem c i).mp hbandBond
    have hrootMem := (physicalInterfaceRootSupport_mem n Θ₁ Θ₂ root
      (QuotientAddGroup.mk (c - v), i)).2 ⟨(c - v, i), hrootBond, rfl⟩
    have hshiftMem : physicalQuotientVerticalShift n Θ₁ Θ₂ k
        (QuotientAddGroup.mk (c - v), i) ∈
          physicalQuotientShiftedSupport n Θ₁ Θ₂ k
            (physicalInterfaceRootSupport n Θ₁ Θ₂ root) := by
      exact Finset.mem_image.mpr ⟨(QuotientAddGroup.mk (c - v), i), hrootMem, rfl⟩
    have hmap : (physicalMatchingPlaquetteEquiv M hM).toEmbedding
        (physicalQuotientVerticalShift n Θ₁ Θ₂ k (QuotientAddGroup.mk (c - v), i)) =
          matchingCylinderPlaquetteMk P (c, i) := by
      change physicalMatchingPlaquetteEquiv M hM
          (QuotientAddGroup.mk (c - v + (0, 0, k)), i) =
        (QuotientAddGroup.mk c, i)
      rw [physicalMatchingPlaquetteEquiv_mk]
      have hc : c - v + (0, 0, k) = c := by
        dsimp [v]
        ext <;> simp [Prod.add_def] <;> abel
      rw [hc]
    exact Finset.mem_map.mpr ⟨
      physicalQuotientVerticalShift n Θ₁ Θ₂ k (QuotientAddGroup.mk (c - v), i),
      hshiftMem, hmap⟩

theorem physicalInterfaceRootSupport_nonempty
    (n Θ₁ Θ₂ : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (physicalInterfaceRootSupport n Θ₁ Θ₂ I).Nonempty := by
  obtain ⟨N, hcfg, _⟩ := I.1.2
  obtain ⟨d, hd, hd'⟩ := exists_vertical_crossing n Θ₁ Θ₂ N I.1.1 hcfg
  have hdis : I.1.1 d ≠ I.1.1 (d + TiltedIsing.unitVec 2) := by
    rw [hd, hd']
    decide
  obtain ⟨b, hb, _⟩ := mem_interfaceBoundaryHeights n Θ₁ Θ₂ N I.1.1 hcfg
    (d, 2) hdis
  refine ⟨(QuotientAddGroup.mk b.1, b.2), ?_⟩
  apply (physicalInterfaceRootSupport_mem n Θ₁ Θ₂ I _).2
  exact ⟨b, hb, rfl⟩

/-- Each disagreement plaquette lies within one local tilted-height increment of the
upper and lower fit constraints at the two extreme translates. The occupied endpoint of a
disagreement bond gives the top estimate; its vacant endpoint gives the bottom estimate. -/
theorem physicalInterfaceRootSupport_endpoint_bounds
    (n Θ₁ Θ₂ : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (N : ℕ) (lo hi : ℤ)
    (hlo : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N lo)
    (hhi : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N hi) :
    ∀ p ∈ physicalInterfaceRootSupport n Θ₁ Θ₂ I,
      physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + hi ≤
          (N : ℝ) + (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∧
        -(N : ℝ) - (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ≤
          physicalQuotientTiltedHeight n Θ₁ Θ₂ p.1 + lo := by
  intro p hp
  obtain ⟨b, hb, rfl⟩ := (physicalInterfaceRootSupport_mem n Θ₁ Θ₂ I p).mp hp
  rcases b with ⟨c, i⟩
  have hdis : I.1.1 c ≠ I.1.1 (c + TiltedIsing.unitVec i) := hb.2.2.2.2
  have hstep := physicalTiltedHeight_unit_increment_bounds n Θ₁ Θ₂ c i
  cases hbase : I.1.1 c with
  | true =>
    have hnext : I.1.1 (c + TiltedIsing.unitVec i) = false := by
      cases h : I.1.1 (c + TiltedIsing.unitVec i) <;> simp_all
    have htop := hhi.1 c hbase
    have hbottom := hlo.2 (c + TiltedIsing.unitVec i) hnext
    have hquot := physicalQuotientTiltedHeight_mk n Θ₁ Θ₂ c
    rw [hquot]
    constructor
    · linarith [htop]
    ·
      have hinc := hstep.2
      linarith [hbottom, hinc]
  | false =>
    have hnext : I.1.1 (c + TiltedIsing.unitVec i) = true := by
      cases h : I.1.1 (c + TiltedIsing.unitVec i) <;> simp_all
    have hbottom := hlo.2 c hbase
    have htop := hhi.1 (c + TiltedIsing.unitVec i) hnext
    have hquot := physicalQuotientTiltedHeight_mk n Θ₁ Θ₂ c
    rw [hquot]
    constructor
    ·
      have hinc := hstep.1
      linarith [htop, hinc]
    · linarith [hbottom]

/-- **Statement — quotient clearance for a vertical translate**
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Verbatim Lean statement:

```lean
theorem physicalInterfaceRoot_shift_quotientDistance
    (n Θ₁ Θ₂ : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (N : ℕ) (lo hi k : ℤ)
    (hlo : lo ≤ k) (hhi : k ≤ hi)
    (hfitLo : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N lo)
    (hfitHi : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N hi) :
    (min (k - lo) (hi - k) : ℝ) ≤
      (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
        (physicalQuotientInterfaceBoundaryDistance n Θ₁ Θ₂
          (physicalQuotientShiftedSupport n Θ₁ Θ₂ k
            (physicalInterfaceRootSupport n Θ₁ Θ₂ I))
          (physicalQuotientSlabBoundary n Θ₁ Θ₂ N) : ℝ) +
        (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
```

`I` is the rooted bubble-free interface; `lo` and `hi` are the extreme fitting
shifts; `hfitLo` and `hfitHi` state that both endpoint shifts fit the band; the conclusion bounds
the quotient distance of the translated physical disagreement surface from the slab boundary. -/
theorem physicalInterfaceRoot_shift_quotientDistance
    (n Θ₁ Θ₂ : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (N : ℕ) (lo hi k : ℤ)
    (hlo : lo ≤ k) (hhi : k ≤ hi)
    (hfitLo : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N lo)
    (hfitHi : InterfaceFitsBand n Θ₁ Θ₂ I.1.1 N hi) :
    (min (k - lo) (hi - k) : ℝ) ≤
      (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
        (physicalQuotientInterfaceBoundaryDistance n Θ₁ Θ₂
          (physicalQuotientShiftedSupport n Θ₁ Θ₂ k
            (physicalInterfaceRootSupport n Θ₁ Θ₂ I))
          (physicalQuotientSlabBoundary n Θ₁ Θ₂ N) : ℝ) +
        (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) := by
  let K : ℝ := 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)
  have hBounds := physicalInterfaceRootSupport_endpoint_bounds n Θ₁ Θ₂ I N lo hi
    hfitLo hfitHi
  have hK : K = 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := rfl
  have hDist := physicalInterface_shift_quotientDistance n Θ₁ Θ₂ N
    (physicalInterfaceRootSupport n Θ₁ Θ₂ I) lo hi k hlo hhi
    (physicalInterfaceRootSupport_nonempty n Θ₁ Θ₂ I) K hK
    (fun p hp => (hBounds p hp).1) (fun p hp => (hBounds p hp).2)
  simpa [K] using hDist

/-- Quotient clearance for the actual common-carrier support and matching-cylinder slab
boundary. This is the geometric input used to sum the contour tail over allowed translates
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem physicalMatchingRoot_shift_boundaryDistance
    {n Θ₁ Θ₂ : ℕ+} (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (N : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ N) (root : PhysicalInterfaceRoot n Θ₁ Θ₂)
    (k lo hi : ℤ)
    (hspin : I.1.1 = interfaceVerticalTranslate root.1.1 k)
    (hlo : lo ≤ k) (hhi : k ≤ hi)
    (hfitLo : InterfaceFitsBand n Θ₁ Θ₂ root.1.1 N lo)
    (hfitHi : InterfaceFitsBand n Θ₁ Θ₂ root.1.1 N hi) :
    (min (k - lo) (hi - k) : ℝ) ≤
      (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
        (matchingSectorInterfaceBoundaryDistance
          (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).support
          (matchingSectorUrsellTupleBoundary M N) : ℝ) +
        (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) := by
  classical
  let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM
  let A := F.support
  let B := matchingSectorUrsellTupleBoundary M N
  let S := physicalQuotientShiftedSupport n Θ₁ Θ₂ k
    (physicalInterfaceRootSupport n Θ₁ Θ₂ root)
  let C := physicalQuotientSlabBoundary n Θ₁ Θ₂ N
  let e := physicalMatchingPlaquetteEquiv M hM
  have hSupport : S.map e.toEmbedding = A :=
    physicalMatchingFiniteInterface_support_eq_shiftedRoot M hM N I root k hspin
  have hRnonempty :
      {r : ℕ | ∃ p ∈ A, ∃ q ∈ B,
        matchingSectorDistanceWithin p.1 q.1 r}.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := physicalInterfaceRootSupport_nonempty n Θ₁ Θ₂ root
    obtain ⟨q₀, hq₀⟩ := physicalQuotientSlabBoundary_nonempty n Θ₁ Θ₂ N
    let p := e (physicalQuotientVerticalShift n Θ₁ Θ₂ k p₀)
    let q := e q₀
    have hp : p ∈ A := by
      rw [← hSupport]
      exact Finset.mem_map.mpr ⟨physicalQuotientVerticalShift n Θ₁ Θ₂ k p₀,
        Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩, rfl⟩
    let q₀original := q₀
    rcases hq₀ with ⟨c, hqclass, hslab⟩
    rcases q₀ with ⟨qbase, j⟩
    have hqclass' : qbase = QuotientAddGroup.mk c := hqclass
    have hq : q ∈ B := by
      change ∃ c', q.1 = QuotientAddGroup.mk c' ∧
        (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c' ∨
          TiltedIsing.InTopSlab n Θ₁ Θ₂ N c')
      refine ⟨c, ?_, hslab⟩
      change physicalMatchingCubeEquiv M hM qbase = QuotientAddGroup.mk c
      rw [hqclass']
      simp
    obtain ⟨r, hr⟩ := physicalQuotientDistance_exists n Θ₁ Θ₂
      (physicalQuotientVerticalShift n Θ₁ Θ₂ k p₀).1 q₀original.1
    refine ⟨r, p, hp, q, hq, ?_⟩
    exact (physicalMatchingDistanceWithin_iff M hM
      (physicalQuotientVerticalShift n Θ₁ Θ₂ k p₀).1 q₀original.1 r).2 hr
  let d := matchingSectorInterfaceBoundaryDistance A B
  have hAttain : d ∈
      {r : ℕ | ∃ p ∈ A, ∃ q ∈ B,
        matchingSectorDistanceWithin p.1 q.1 r} := by
    simpa [d, matchingSectorInterfaceBoundaryDistance, A, B] using
      (Nat.sInf_mem hRnonempty)
  rcases hAttain with ⟨p, hp, q, hq, hdist⟩
  have hpMap : p ∈ S.map e.toEmbedding := by
    rw [hSupport]
    exact hp
  rcases Finset.mem_map.mp hpMap with ⟨p₀, hp₀, hpEq⟩
  rcases Finset.mem_image.mp hp₀ with ⟨pRoot, hpRoot, hpShift⟩
  let qOriginal := q
  rcases q with ⟨qbase, j⟩
  change ∃ c, qbase = QuotientAddGroup.mk c ∧
    (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c ∨
      TiltedIsing.InTopSlab n Θ₁ Θ₂ N c) at hq
  rcases hq with ⟨c, hqclass, hslab⟩
  let q₀ : PhysicalQuotientPlaquette n Θ₁ Θ₂ := (QuotientAddGroup.mk c, j)
  have hqPhys : q₀ ∈ C := ⟨c, rfl, hslab⟩
  have hqMap : e q₀ = (qbase, j) := by
    change (QuotientAddGroup.mk c, j) = (qbase, j)
    exact Prod.ext hqclass.symm rfl
  have hdistMap : matchingSectorDistanceWithin
      (physicalMatchingCubeEquiv M hM p₀.1)
      (physicalMatchingCubeEquiv M hM q₀.1) d := by
    have hpbase : p.1 = physicalMatchingCubeEquiv M hM p₀.1 :=
      (congrArg Prod.fst hpEq).symm
    have hqbase' : qOriginal.1 = physicalMatchingCubeEquiv M hM q₀.1 :=
      (congrArg Prod.fst hqMap).symm
    rw [← hpbase, ← hqbase']
    exact hdist
  have hdistPhys : matchingSectorDistanceWithin p₀.1 q₀.1 d :=
    (physicalMatchingDistanceWithin_iff M hM p₀.1 q₀.1 d).mp hdistMap
  have hPhysD : physicalQuotientInterfaceBoundaryDistance n Θ₁ Θ₂ S C ≤ d := by
    apply Nat.sInf_le
    exact ⟨p₀, hp₀, q₀, hqPhys, hdistPhys⟩
  have hclear := physicalInterfaceRoot_shift_quotientDistance n Θ₁ Θ₂ root N lo hi k
    hlo hhi hfitLo hfitHi
  have hDcast : (physicalQuotientInterfaceBoundaryDistance n Θ₁ Θ₂ S C : ℝ) ≤ d :=
    by exact_mod_cast hPhysD
  have hK : 0 ≤ (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) +
      ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) := by positivity
  change (min (k - lo) (hi - k) : ℝ) ≤
    (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) * d +
      (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
  exact le_trans hclear (by
    have hmul := mul_le_mul_of_nonneg_left hDcast hK
    linarith)

private def quotientPlaquetteTranslate {L : AddSubgroup Cube} (v : Cube)
    (p : MatchingCylinder.Plaquette L) : MatchingCylinder.Plaquette L :=
  (p.1 + QuotientAddGroup.mk v, p.2)

private theorem quotientPlaquetteTranslate_mk {L : AddSubgroup Cube}
    (v c : Cube) (i : Fin 3) :
    quotientPlaquetteTranslate (L := L) v
        ((QuotientAddGroup.mk c : MatchingCylinder.CubeClass L), i) =
      ((QuotientAddGroup.mk (c + v) : MatchingCylinder.CubeClass L), i) := by
  simp [quotientPlaquetteTranslate, ← QuotientAddGroup.mk_add]

private theorem project_translateBond {L : AddSubgroup Cube}
    (v : Cube) (b : Bond) :
    MatchingCylinder.project L (translateBond v b) =
      quotientPlaquetteTranslate v (MatchingCylinder.project L b) := by
  rcases b with ⟨c, i⟩
  rfl

private theorem isingPlaquetteAdj_translate (v : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond v b) (translateBond v b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  have hinj : Function.Injective (translateBond v) := by
    intro x y hxy
    rcases x with ⟨x, i⟩
    rcases y with ⟨y, j⟩
    change (x + v, i) = (y + v, j) at hxy
    have hbase := congrArg (fun z : Bond => z.1) hxy
    have hdir := congrArg (fun z : Bond => z.2) hxy
    exact Prod.ext (add_right_cancel hbase) hdir
  refine ⟨fun heq => hne (hinj heq), c + v, i, j, hij, ?_, ?_⟩
  · rcases hb with h | h | h | h <;> subst b <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]
  · rcases hb' with h | h | h | h <;> subst b' <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]

private theorem matchingCylinderAdjacent_translate
    {L : AddSubgroup Cube} (v : Cube)
    {p q : MatchingCylinder.Plaquette L} :
    MatchingCylinder.Adjacent L (quotientPlaquetteTranslate v p)
      (quotientPlaquetteTranslate v q) ↔
        MatchingCylinder.Adjacent L p q := by
  constructor
  · rintro ⟨b, b', hp, hq, hadj⟩
    refine ⟨translateBond (-v) b, translateBond (-v) b', ?_, ?_,
      isingPlaquetteAdj_translate (-v) hadj⟩
    · calc
        MatchingCylinder.project L (translateBond (-v) b) =
            quotientPlaquetteTranslate (-v) (MatchingCylinder.project L b) :=
              project_translateBond (-v) b
        _ = quotientPlaquetteTranslate (-v) (quotientPlaquetteTranslate v p) := by rw [hp]
        _ = p := by cases p with | mk x i => simp [quotientPlaquetteTranslate, add_assoc]
    · calc
        MatchingCylinder.project L (translateBond (-v) b') =
            quotientPlaquetteTranslate (-v) (MatchingCylinder.project L b') :=
              project_translateBond (-v) b'
        _ = quotientPlaquetteTranslate (-v) (quotientPlaquetteTranslate v q) := by rw [hq]
        _ = q := by cases q with | mk x i => simp [quotientPlaquetteTranslate, add_assoc]
  · rintro ⟨b, b', hp, hq, hadj⟩
    refine ⟨translateBond v b, translateBond v b', ?_, ?_,
      isingPlaquetteAdj_translate v hadj⟩
    · calc
        MatchingCylinder.project L (translateBond v b) =
            quotientPlaquetteTranslate v (MatchingCylinder.project L b) :=
              project_translateBond v b
        _ = quotientPlaquetteTranslate v p := by rw [hp]
    · calc
        MatchingCylinder.project L (translateBond v b') =
            quotientPlaquetteTranslate v (MatchingCylinder.project L b') :=
              project_translateBond v b'
        _ = quotientPlaquetteTranslate v q := by rw [hq]

private theorem contourSectorHeight_add
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (x y : MatchingCylinder.CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :
    contourSectorHeight n Θ₁ Θ₂ M (x + y) =
      contourSectorHeight n Θ₁ Θ₂ M x + contourSectorHeight n Θ₁ Θ₂ M y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_add]
  rw [contourSectorHeight_mk, contourSectorHeight_mk, contourSectorHeight_mk]
  simp [diagonalHeightFunction, Prod.add_def]
  ring

private theorem quotientPlaquetteTranslate_cancel {L : AddSubgroup Cube}
    (v : Cube) (p : MatchingCylinder.Plaquette L) :
    quotientPlaquetteTranslate v (quotientPlaquetteTranslate (-v) p) = p := by
  rcases p with ⟨x, i⟩
  simp [quotientPlaquetteTranslate, sub_eq_add_neg, add_assoc]

private theorem quotientPlaquetteTranslate_cancel_left {L : AddSubgroup Cube}
    (v : Cube) (p : MatchingCylinder.Plaquette L) :
    quotientPlaquetteTranslate (-v) (quotientPlaquetteTranslate v p) = p := by
  rcases p with ⟨x, i⟩
  simp [quotientPlaquetteTranslate, sub_eq_add_neg, add_assoc]

private theorem matchingCylinderGraphAdj_translate
    {L : AddSubgroup Cube} (v : Cube)
    {p q : MatchingCylinder.Plaquette L} :
    (MatchingCylinder.graph L).Adj (quotientPlaquetteTranslate v p)
        (quotientPlaquetteTranslate v q) ↔
      (MatchingCylinder.graph L).Adj p q := by
  simp only [MatchingCylinder.graph, SimpleGraph.fromRel_adj]
  have hinj : Function.Injective (quotientPlaquetteTranslate (L := L) v) := by
    intro x y hxy
    have h := congrArg (quotientPlaquetteTranslate (-v)) hxy
    simpa only [quotientPlaquetteTranslate_cancel_left] using h
  constructor
  · rintro ⟨hne, hrel | hrel⟩
    · refine ⟨fun heq => hne (congrArg (quotientPlaquetteTranslate (L := L) v) heq), Or.inl ?_⟩
      exact (matchingCylinderAdjacent_translate (L := L) v).mp hrel
    · refine ⟨fun heq => hne (congrArg (quotientPlaquetteTranslate (L := L) v) heq), Or.inr ?_⟩
      exact (matchingCylinderAdjacent_translate (L := L) v (p := q) (q := p)).mp hrel
  · rintro ⟨hne, hrel | hrel⟩
    · refine ⟨fun heq => hne (hinj heq), Or.inl ?_⟩
      exact (matchingCylinderAdjacent_translate (L := L) v).mpr hrel
    · refine ⟨fun heq => hne (hinj heq), Or.inr ?_⟩
      exact (matchingCylinderAdjacent_translate (L := L) v (p := q) (q := p)).mpr hrel

private theorem project_translateBond_inverse {L : AddSubgroup Cube}
    (v : Cube) (b : Bond) :
    quotientPlaquetteTranslate v
      (MatchingCylinder.project L (translateBond (-v) b)) =
        MatchingCylinder.project L b := by
  rw [project_translateBond]
  exact quotientPlaquetteTranslate_cancel v (MatchingCylinder.project L b)

private theorem project_translateBond_support_mem_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (S : Finset (MatchingCylinder.Plaquette
      (contourSectorLattice n Θ₁ Θ₂ M))) (b : Bond) :
    MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
        (translateBond (-v) b) ∈ S ↔
      MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) b ∈
        S.map (matchingSectorPlaquetteTranslation M v).toEmbedding := by
  constructor
  · intro hb
    apply Finset.mem_map.mpr
    refine ⟨MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
      (translateBond (-v) b), hb, ?_⟩
    change quotientPlaquetteTranslate v
      (MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
        (translateBond (-v) b)) = _
    exact project_translateBond_inverse v b
  · intro hb
    rcases Finset.mem_map.mp hb with ⟨p, hp, hpeq⟩
    have hpEq : p = MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
        (translateBond (-v) b) := by
      apply (matchingSectorPlaquetteTranslation M v).injective
      calc
        matchingSectorPlaquetteTranslation M v p =
            MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M) b := hpeq
        _ = matchingSectorPlaquetteTranslation M v
            (MatchingCylinder.project (contourSectorLattice n Θ₁ Θ₂ M)
              (translateBond (-v) b)) := by
                change MatchingCylinder.project _ b =
                  quotientPlaquetteTranslate v
                    (MatchingCylinder.project _ (translateBond (-v) b))
                exact (project_translateBond_inverse v b).symm
    simpa [hpEq] using hp

private noncomputable def matchingSectorContourTranslate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingSectorContour n Θ₁ Θ₂ M := by
  classical
  let L := contourSectorLattice n Θ₁ Θ₂ M
  let e := matchingSectorPlaquetteTranslation M v
  let S := γ.1.map e.toEmbedding
  refine ⟨S, ?_⟩
  have hnonempty : S.Nonempty := by
    obtain ⟨p, hp⟩ := γ.2.1
    exact ⟨e p, Finset.mem_map.mpr ⟨p, hp, rfl⟩⟩
  have hconnected : ((MatchingCylinder.graph L).induce (S : Set _)).Connected := by
    let eSub : {p // p ∈ γ.1} ≃ {p // p ∈ S} := {
      toFun := fun p => ⟨e p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩
      invFun := fun p => by
        refine ⟨e.symm p.1, ?_⟩
        rcases Finset.mem_map.mp p.2 with ⟨q, hq, hEq⟩
        have hq' : e.symm p.1 = q := by
          apply e.injective
          simpa using hEq.symm
        simpa [hq'] using hq
      left_inv := by intro p; apply Subtype.ext; simp
      right_inv := by
        intro p
        apply Subtype.ext
        exact e.apply_symm_apply p.1
    }
    let Giso : (MatchingCylinder.graph L).induce (γ.1 : Set _) ≃g
        (MatchingCylinder.graph L).induce (S : Set _) := {
      toEquiv := eSub
      map_rel_iff' := by
        intro p q
        change (MatchingCylinder.graph L).Adj (e p.1) (e q.1) ↔
          (MatchingCylinder.graph L).Adj p.1 q.1
        change (e p.1 ≠ e q.1 ∧
            (MatchingCylinder.Adjacent L (e p.1) (e q.1) ∨
              MatchingCylinder.Adjacent L (e q.1) (e p.1))) ↔
          (p.1 ≠ q.1 ∧
            (MatchingCylinder.Adjacent L p.1 q.1 ∨
              MatchingCylinder.Adjacent L q.1 p.1))
        constructor
        · rintro ⟨hne, hrel | hrel⟩
          · refine ⟨fun heq => hne (congrArg e heq), Or.inl ?_⟩
            exact (matchingCylinderAdjacent_translate (L := L) v
              (p := p.1) (q := q.1)).mp hrel
          · refine ⟨fun heq => hne (congrArg e heq), Or.inr ?_⟩
            exact (matchingCylinderAdjacent_translate (L := L) v
              (p := q.1) (q := p.1)).mp hrel
        · rintro ⟨hne, hrel | hrel⟩
          · refine ⟨fun heq => hne (e.injective heq), Or.inl ?_⟩
            exact (matchingCylinderAdjacent_translate (L := L) v
              (p := p.1) (q := q.1)).mpr hrel
          · refine ⟨fun heq => hne (e.injective heq), Or.inr ?_⟩
            exact (matchingCylinderAdjacent_translate (L := L) v
              (p := q.1) (q := p.1)).mpr hrel
    }
    exact Giso.connected_iff.mp (by simpa [L] using γ.2.2.1)
  have hfilling : ∃ τ, MatchingCylinder.IsZeroEndFilling
      (contourSectorHeight n Θ₁ Θ₂ M) S τ := by
    obtain ⟨H, hH⟩ := (MatchingCylinder.filling_spec γ).1
    let τ := fun x => MatchingCylinder.filling γ
      (x - QuotientAddGroup.mk v)
    refine ⟨τ, ?_⟩
    refine ⟨⟨H + |contourSectorHeight n Θ₁ Θ₂ M
      (QuotientAddGroup.mk v)|, ?_⟩, ?_⟩
    · intro x hx
      have hsum : contourSectorHeight n Θ₁ Θ₂ M
          (x - QuotientAddGroup.mk v) +
            contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk v) =
          contourSectorHeight n Θ₁ Θ₂ M x := by
        rw [← contourSectorHeight_add]
        simp
      have htriangle : |contourSectorHeight n Θ₁ Θ₂ M x| ≤
          |contourSectorHeight n Θ₁ Θ₂ M (x - QuotientAddGroup.mk v)| +
            |contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk v)| := by
        rw [← hsum]
        exact abs_add_le _ _
      have hlarge : H < |contourSectorHeight n Θ₁ Θ₂ M
          (x - QuotientAddGroup.mk v)| := by
        linarith
      exact hH (x - QuotientAddGroup.mk v) hlarge
    · intro b
      change τ (QuotientAddGroup.mk b.1) ≠
          τ (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2)) ↔
        MatchingCylinder.project L b ∈ S
      have hfirst : (QuotientAddGroup.mk b.1 : MatchingCylinder.CubeClass L) -
          (QuotientAddGroup.mk v : MatchingCylinder.CubeClass L) =
          (QuotientAddGroup.mk (b.1 - v) : MatchingCylinder.CubeClass L) := by
        exact (map_sub (QuotientAddGroup.mk' L) b.1 v).symm
      have hsecond : (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) :
          MatchingCylinder.CubeClass L) -
          (QuotientAddGroup.mk v : MatchingCylinder.CubeClass L) =
          (QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2) :
            MatchingCylinder.CubeClass L) := by
        calc
          (QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) :
              MatchingCylinder.CubeClass L) - QuotientAddGroup.mk v =
            QuotientAddGroup.mk ((b.1 + TiltedIsing.unitVec b.2) - v) :=
              (map_sub (QuotientAddGroup.mk' L) _ _).symm
          _ = QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2) := by
            congr 1
            ext <;> simp [Prod.add_def] <;> abel
      dsimp [τ]
      have hend : (QuotientAddGroup.mk b.1 : MatchingCylinder.CubeClass L) +
          QuotientAddGroup.mk (TiltedIsing.unitVec b.2) =
            QuotientAddGroup.mk (b.1 + TiltedIsing.unitVec b.2) := by simp
      rw [hend]
      rw [hfirst, hsecond]
      change MatchingCylinder.filling γ (QuotientAddGroup.mk (b.1 - v)) ≠
          MatchingCylinder.filling γ
            (QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2)) ↔ _
      have hOld := (MatchingCylinder.filling_spec γ).2 (translateBond (-v) b)
      have hOld' : MatchingCylinder.filling γ (QuotientAddGroup.mk (b.1 - v)) ≠
          MatchingCylinder.filling γ
            (QuotientAddGroup.mk (b.1 - v + TiltedIsing.unitVec b.2)) ↔
          MatchingCylinder.project L (translateBond (-v) b) ∈ γ.1 := by
        simpa [translateBond, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hOld
      rw [hOld']
      exact project_translateBond_support_mem_iff M v γ.1 b
  exact ⟨hnonempty, hconnected, hfilling⟩

private theorem matchingSectorContourTranslate_cancel
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingSectorContourTranslate M (-v)
      (matchingSectorContourTranslate M v γ) = γ := by
  apply Subtype.ext
  ext p
  simp [matchingSectorContourTranslate, Finset.mem_map,
    matchingSectorPlaquetteTranslation, quotientPlaquetteTranslate,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

private theorem matchingSectorContourTranslate_cancel_rev
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    matchingSectorContourTranslate M v
      (matchingSectorContourTranslate M (-v) γ) = γ := by
  apply Subtype.ext
  ext p
  simp [matchingSectorContourTranslate, Finset.mem_map,
    matchingSectorPlaquetteTranslation, quotientPlaquetteTranslate,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

private theorem matchingSectorContourTranslate_mass
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (γ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingCylinder.mass (matchingSectorContourTranslate M v γ) =
      MatchingCylinder.mass γ := by
  simp [MatchingCylinder.mass, matchingSectorContourTranslate]

private def matchingSectorUrsellTupleTranslate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    MatchingSectorUrsellTuple n Θ₁ Θ₂ M :=
  ⟨K.1, fun i => matchingSectorContourTranslate M v (K.2 i)⟩

private def matchingSectorUrsellTupleTranslateEquiv
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube) :
    MatchingSectorUrsellTuple n Θ₁ Θ₂ M ≃ MatchingSectorUrsellTuple n Θ₁ Θ₂ M where
  toFun := matchingSectorUrsellTupleTranslate M v
  invFun := matchingSectorUrsellTupleTranslate M (-v)
  left_inv K := by
    rcases K with ⟨k, xs⟩
    apply congrArg (fun ys : Fin (k + 1) → MatchingSectorContour n Θ₁ Θ₂ M =>
      (⟨k, ys⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M))
    funext i
    exact matchingSectorContourTranslate_cancel M v (xs i)
  right_inv K := by
    rcases K with ⟨k, xs⟩
    apply congrArg (fun ys : Fin (k + 1) → MatchingSectorContour n Θ₁ Θ₂ M =>
      (⟨k, ys⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M))
    funext i
    exact matchingSectorContourTranslate_cancel_rev M v (xs i)

private theorem matchingSectorContourIncompatible_translate_iff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (γ δ : MatchingSectorContour n Θ₁ Θ₂ M) :
    MatchingCylinder.Incompatible (matchingSectorContourTranslate M v γ)
        (matchingSectorContourTranslate M v δ) ↔
      MatchingCylinder.Incompatible γ δ := by
  change (∃ p ∈ (matchingSectorContourTranslate M v γ).1,
      ∃ q ∈ (matchingSectorContourTranslate M v δ).1,
        p = q ∨ (MatchingCylinder.graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj p q) ↔ _
  constructor
  · rintro ⟨p, hp, q, hq, hpq | hpq⟩
    · rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      exact ⟨p₀, hp₀, q₀, hq₀, Or.inl (by
        apply (matchingSectorPlaquetteTranslation M v).injective
        assumption)⟩
    · rcases Finset.mem_map.mp hp with ⟨p₀, hp₀, rfl⟩
      rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      exact ⟨p₀, hp₀, q₀, hq₀, Or.inr
        ((matchingCylinderGraphAdj_translate (L := contourSectorLattice n Θ₁ Θ₂ M) v).mp hpq)⟩
  · rintro ⟨p, hp, q, hq, hpq | hpq⟩
    · exact ⟨matchingSectorPlaquetteTranslation M v p,
        Finset.mem_map.mpr ⟨p, hp, rfl⟩,
        matchingSectorPlaquetteTranslation M v q,
        Finset.mem_map.mpr ⟨q, hq, rfl⟩,
        Or.inl (congrArg (matchingSectorPlaquetteTranslation M v) hpq)⟩
    · exact ⟨matchingSectorPlaquetteTranslation M v p,
        Finset.mem_map.mpr ⟨p, hp, rfl⟩,
        matchingSectorPlaquetteTranslation M v q,
        Finset.mem_map.mpr ⟨q, hq, rfl⟩,
        Or.inr ((matchingCylinderGraphAdj_translate
          (L := contourSectorLattice n Θ₁ Θ₂ M) v).mpr hpq)⟩

private theorem ursellCoefficient_congr_map {P Q : Type*} {k : ℕ}
    (relP : P → P → Prop) (relQ : Q → Q → Prop)
    (f : P → Q) (xs : Fin (k + 1) → P)
    (hrel : ∀ i j, relP (xs i) (xs j) ↔ relQ (f (xs i)) (f (xs j))) :
    ursellCoefficient relP xs = ursellCoefficient relQ (fun i => f (xs i)) := by
  classical
  unfold ursellCoefficient
  apply Finset.sum_congr rfl
  intro E hE
  congr 1
  unfold graphWeight
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  by_cases hij : i < j
  · simp only [dif_pos hij]
    by_cases hEij : (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ E
    · simp [hEij, hrel i j]
    · simp [hEij]
  · simp [hij]

private theorem matchingSectorUrsellTupleTerm_translate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (β : ℝ) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    matchingSectorUrsellTupleTerm β (matchingSectorUrsellTupleTranslate M v K) =
      matchingSectorUrsellTupleTerm β K := by
  classical
  let f := matchingSectorContourTranslate M v
  have hrel (i j : Fin (K.1 + 1)) :
      MatchingCylinder.Incompatible (K.2 i) (K.2 j) ↔
        MatchingCylinder.Incompatible (f (K.2 i)) (f (K.2 j)) := by
    exact (matchingSectorContourIncompatible_translate_iff M v (K.2 i) (K.2 j)).symm
  have hcoef : matchingSectorUrsellCoefficient
      (matchingSectorUrsellTupleTranslate M v K) = matchingSectorUrsellCoefficient K := by
    change ursellCoefficient MatchingCylinder.Incompatible
      (fun i => f (K.2 i)) = ursellCoefficient MatchingCylinder.Incompatible K.2
    exact (ursellCoefficient_congr_map MatchingCylinder.Incompatible
      MatchingCylinder.Incompatible f K.2 hrel).symm
  have hcoef' : matchingSectorUrsellCoefficient
      (⟨K.1, fun i => f (K.2 i)⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) =
        matchingSectorUrsellCoefficient K := by
    simpa only [matchingSectorUrsellTupleTranslate] using hcoef
  have hprod : (∏ i : Fin (K.1 + 1), MatchingCylinder.activity β (f (K.2 i))) =
      ∏ i : Fin (K.1 + 1), MatchingCylinder.activity β (K.2 i) := by
    apply Finset.prod_congr rfl
    intro i hi
    change Real.exp (-β * (mass (f (K.2 i)) : ℝ)) =
      MatchingCylinder.activity β (K.2 i)
    calc
      Real.exp (-β * (mass (f (K.2 i)) : ℝ)) =
          Real.exp (-β * (mass (K.2 i) : ℝ)) := by
            rw [matchingSectorContourTranslate_mass]
      _ = MatchingCylinder.activity β (K.2 i) := rfl
  simp only [matchingSectorUrsellTupleTerm, matchingSectorUrsellTupleTranslate]
  change ((matchingSectorUrsellCoefficient
      (⟨K.1, fun i => f (K.2 i)⟩ : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)).re *
      (∏ i : Fin (K.1 + 1), MatchingCylinder.activity β (f (K.2 i))) /
        (Nat.factorial (K.1 + 1) : ℝ)) = _
  rw [hcoef', hprod]

private theorem matchingSectorUrsellTupleSupport_translate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    matchingSectorUrsellTupleSupport (matchingSectorUrsellTupleTranslate M v K) =
      (matchingSectorUrsellTupleSupport K).map
        (matchingSectorPlaquetteTranslation M v).toEmbedding := by
  classical
  ext p
  simp [matchingSectorUrsellTupleSupport, matchingSectorUrsellTupleTranslate,
    matchingSectorContourTranslate, Finset.mem_biUnion, Finset.mem_map,
    Finset.mem_univ]
  constructor
  · rintro ⟨i, hi, hmem⟩
    exact ⟨i, hmem⟩
  · rintro ⟨i, hmem⟩
    exact ⟨i, Finset.mem_univ i, hmem⟩

private theorem matchingSectorUrsellTupleTouches_translate
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (v : Cube)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :
    matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleTranslate M v K)
        (matchingSectorPlaquetteTranslation M v p) =
      matchingSectorUrsellTupleTouches K p := by
  apply Bool.eq_iff_iff.mpr
  rw [matchingSectorUrsellTupleTouches_iff,
    matchingSectorUrsellTupleTouches_iff,
    matchingSectorUrsellTupleSupport_translate]
  constructor
  · rintro ⟨q, hq, hrel⟩
    rcases Finset.mem_map.mp hq with ⟨q₀, hq₀, hmap⟩
    rcases hrel with hEq | hadj
    · have hqeq : q₀ = p := (matchingSectorPlaquetteTranslation M v).injective
        (hmap.trans hEq)
      subst q₀
      exact ⟨p, hq₀, Or.inl rfl⟩
    · rw [← hmap] at hadj
      exact ⟨q₀, hq₀, Or.inr
        ((matchingCylinderGraphAdj_translate
          (L := contourSectorLattice n Θ₁ Θ₂ M) v).mp hadj)⟩
  · rintro ⟨q, hq, hrel⟩
    rcases hrel with hEq | hadj
    · subst q
      exact ⟨matchingSectorPlaquetteTranslation M v p,
        Finset.mem_map.mpr ⟨p, hq, rfl⟩, Or.inl rfl⟩
    · exact ⟨matchingSectorPlaquetteTranslation M v q,
        Finset.mem_map.mpr ⟨q, hq, rfl⟩, Or.inr
          ((matchingCylinderGraphAdj_translate
            (L := contourSectorLattice n Θ₁ Θ₂ M) v).mpr hadj)⟩

/-- The unrestricted rooted cluster potential is invariant under every cube translation, including
vertical shifts that are not periods of the quotient cylinder (the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]). -/
theorem matchingSectorUrsellPotential_translationCovariant
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (β : ℝ)
    [DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))]
    (S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) (v : Cube) :
    clusterPotential (matchingSectorUrsellTupleTerm β)
      matchingSectorUrsellTupleTouches
        (S.map (matchingSectorPlaquetteTranslation M v).toEmbedding) =
      clusterPotential (matchingSectorUrsellTupleTerm β)
        matchingSectorUrsellTupleTouches S := by
  exact clusterPotential_translationCovariant
    (term := matchingSectorUrsellTupleTerm β)
    (touches := matchingSectorUrsellTupleTouches) (S := S)
    (shiftCluster := matchingSectorUrsellTupleTranslateEquiv M v)
    (shiftSite := matchingSectorPlaquetteTranslation M v)
    (hTerm := matchingSectorUrsellTupleTerm_translate M β v)
    (hTouches := matchingSectorUrsellTupleTouches_translate M v)

/-- The exponential is 1-Lipschitz on the nonpositive half-line, as used in the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]. -/
theorem exp_lipschitzOn_nonpos :
    LipschitzOnWith 1 Real.exp (Set.Iic (0 : ℝ)) := by
  apply (convex_Iic (0 : ℝ)).lipschitzOnWith_of_nnnorm_deriv_le
  · intro x hx
    exact Real.differentiableAt_exp
  · intro x hx
    rw [Real.deriv_exp]
    have hreal : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr hx
    apply NNReal.coe_le_coe.mp
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hreal

/-- **Statement — rooted cutoff error algebra**
(the proof of Proposition 6.26 [`prop:ising-joint-cutoff`]).

Verbatim Lean statement:

```lean
theorem rootedCutoffWeight_error_of_summedLogTail
    {α : Type*} [DecidableEq α] (β E Uinf : ℝ) (A M : ℕ)
    (S : Finset α) (U : α → ℝ) (ε Ctail Ccount : ℝ)
    (hM : 0 < M) (hεone : ε ≤ 1) (hCtail : 0 ≤ Ctail)
    (hUinf : Uinf ≤ 0) (hU : ∀ k ∈ S, U k ≤ 0)
    (hcount : |(S.card : ℝ) - 2 * M| ≤ Ccount * (A + 1))
    (htail : ∑ k ∈ S, |U k - Uinf| ≤ Ctail * ε * A) :
    |Real.exp (-β * E) / (2 * M) * (∑ k ∈ S, Real.exp (U k)) -
        Real.exp (-β * E + Uinf)| ≤
      Real.exp (-β * E) * (Ctail + Ccount) * (A + 1) / (2 * M)
```

Source correspondence:
* `e^{-βE(I)}`: `Real.exp (-β * E)`.
* The finite translate sum divided by `2M`: `S`, `U`, and the first term in the conclusion.
* The infinite-height potential: `Uinf` and the second term in the conclusion.
* The translate-count estimate: `hcount`, with `A` the interface area.
* The sum of boundary tails: `htail`, obtained by combining the per-translate contour tail with
  the summable-distance estimate from `prop:ising-joint-cutoff#translate-error`.
* Nonpositive potentials and the large-`β` smallness: `hUinf`, `hU`, and `hεone`.

The node declaration still requires the geometric instantiation of `htail` for the physical
matching-cylinder distance; this lemma only performs the final algebraic comparison.
-/
theorem rootedCutoffWeight_error_of_summedLogTail
    {α : Type*} [DecidableEq α] (β E Uinf : ℝ) (A M : ℕ)
    (S : Finset α) (U : α → ℝ) (ε Ctail Ccount : ℝ)
    (hM : 0 < M) (hεone : ε ≤ 1) (hCtail : 0 ≤ Ctail)
    (hUinf : Uinf ≤ 0) (hU : ∀ k ∈ S, U k ≤ 0)
    (hcount : |(S.card : ℝ) - 2 * M| ≤ Ccount * (A + 1))
    (htail : ∑ k ∈ S, |U k - Uinf| ≤ Ctail * ε * A) :
    |Real.exp (-β * E) / (2 * M) * (∑ k ∈ S, Real.exp (U k)) -
        Real.exp (-β * E + Uinf)| ≤
      Real.exp (-β * E) * (Ctail + Ccount) * (A + 1) / (2 * M) := by
  have hMreal : 0 < (M : ℝ) := by exact_mod_cast hM
  have hden : 0 < 2 * (M : ℝ) := by positivity
  have hexpLip (k : α) (hk : k ∈ S) :
      |Real.exp (U k) - Real.exp Uinf| ≤ |U k - Uinf| := by
    have hkI : U k ∈ Set.Iic (0 : ℝ) := hU k hk
    have hinfI : Uinf ∈ Set.Iic (0 : ℝ) := hUinf
    have hdist := exp_lipschitzOn_nonpos.dist_le_mul (U k) hkI Uinf hinfI
    simpa [Real.dist_eq] using hdist
  have hexpSum :
      |(∑ k ∈ S, Real.exp (U k)) - (S.card : ℝ) * Real.exp Uinf| ≤
        Ctail * ε * A := by
    have hterm : ∀ k ∈ S,
        |Real.exp (U k) - Real.exp Uinf| ≤ |U k - Uinf| := fun k hk => hexpLip k hk
    calc
      |(∑ k ∈ S, Real.exp (U k)) - (S.card : ℝ) * Real.exp Uinf| =
          |∑ k ∈ S, (Real.exp (U k) - Real.exp Uinf)| := by
            simp [Finset.sum_sub_distrib]
      _ ≤ ∑ k ∈ S, |Real.exp (U k) - Real.exp Uinf| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ S, |U k - Uinf| := Finset.sum_le_sum fun k hk => hterm k hk
      _ ≤ Ctail * ε * A := htail
  have hExpLe : Real.exp Uinf ≤ 1 := Real.exp_le_one_iff.mpr hUinf
  have hA : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
  have hdiff :
      |(∑ k ∈ S, Real.exp (U k)) - (2 * (M : ℝ)) * Real.exp Uinf| ≤
        (Ctail * ε * (A : ℝ)) + Ccount * ((A : ℝ) + 1) := by
    calc
      |(∑ k ∈ S, Real.exp (U k)) - (2 * (M : ℝ)) * Real.exp Uinf| =
          |((∑ k ∈ S, Real.exp (U k)) - (S.card : ℝ) * Real.exp Uinf) +
            ((S.card : ℝ) - 2 * M) * Real.exp Uinf| := by
              congr 1
              push_cast
              ring
      _ ≤ |(∑ k ∈ S, Real.exp (U k)) - (S.card : ℝ) * Real.exp Uinf| +
          |((S.card : ℝ) - 2 * M) * Real.exp Uinf| := abs_add_le _ _
      _ ≤ Ctail * ε * A + Ccount * (A + 1) := by
        have hExpAbs : |Real.exp Uinf| ≤ 1 := by
          rw [abs_of_nonneg (Real.exp_nonneg _)]
          exact hExpLe
        exact add_le_add hexpSum (le_trans
          (calc
            |((S.card : ℝ) - 2 * M) * Real.exp Uinf| =
                |(S.card : ℝ) - 2 * M| * |Real.exp Uinf| := abs_mul _ _
            _ ≤ |(S.card : ℝ) - 2 * M| :=
                calc
                  |(S.card : ℝ) - 2 * M| * |Real.exp Uinf| ≤
                      |(S.card : ℝ) - 2 * M| * 1 :=
                    mul_le_mul_of_nonneg_left hExpAbs (abs_nonneg ((S.card : ℝ) - 2 * M))
                  _ = |(S.card : ℝ) - 2 * M| := by ring)
          hcount)
  have hfactor : 0 ≤ Real.exp (-β * E) := Real.exp_nonneg _
  have hcore :
      |Real.exp (-β * E) / (2 * M) * (∑ k ∈ S, Real.exp (U k)) -
        Real.exp (-β * E + Uinf)| =
        Real.exp (-β * E) / (2 * M) *
          |(∑ k ∈ S, Real.exp (U k)) - (2 * (M : ℝ)) * Real.exp Uinf| := by
    rw [Real.exp_add]
    have hdenNe : 2 * (M : ℝ) ≠ 0 := ne_of_gt hden
    rw [show Real.exp (-β * E) / (2 * M) * (∑ k ∈ S, Real.exp (U k)) -
        (Real.exp (-β * E) * Real.exp Uinf) =
        Real.exp (-β * E) / (2 * M) *
          ((∑ k ∈ S, Real.exp (U k)) - (2 * (M : ℝ)) * Real.exp Uinf) by
            field_simp [hdenNe]]
    rw [abs_mul, abs_of_nonneg (div_nonneg hfactor (by positivity))]
  rw [hcore]
  calc
    Real.exp (-β * E) / (2 * M) *
        |(∑ k ∈ S, Real.exp (U k)) - (2 * (M : ℝ)) * Real.exp Uinf|
      ≤ Real.exp (-β * E) / (2 * M) *
          (Ctail * ε * (A : ℝ) + Ccount * ((A : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hdiff (div_nonneg hfactor (by positivity))
    _ ≤ Real.exp (-β * E) / (2 * M) *
          ((Ctail + Ccount) * ((A : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hfactor (by positivity))
        calc
          Ctail * ε * (A : ℝ) + Ccount * ((A : ℝ) + 1)
              ≤ Ctail * (A : ℝ) + Ccount * ((A : ℝ) + 1) := by
                have hεA : ε * (A : ℝ) ≤ (A : ℝ) := by
                  simpa using (mul_le_mul_of_nonneg_right hεone hA)
                nlinarith [mul_le_mul_of_nonneg_left hεA hCtail]
          _ ≤ (Ctail + Ccount) * ((A : ℝ) + 1) := by
                have hAle : (A : ℝ) ≤ (A : ℝ) + 1 := by linarith
                nlinarith [mul_le_mul_of_nonneg_left hAle hCtail]
    _ = Real.exp (-β * E) * (Ctail + Ccount) * (A + 1) / (2 * M) := by
        push_cast
        ring

end TiltedIsing.Impl.Ising

end
