-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
import Mathlib.Tactic

/-!
# Finite torus density bubbles

This module formalizes the finite antiperiodic bubble and its zero-momentum quarter-turn
cancellation from the proof of Lemma 5.55 [`lem:reference-density-gaussian`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- Quarter-turn rotation of an antiperiodic lattice index. -/
def referenceDensityQuarterTurn (k : ℤ × ℤ) : ℤ × ℤ := (-k.2 - 1, k.1)

/-- Inverse quarter-turn on antiperiodic lattice indices. -/
def referenceDensityQuarterTurnInv (k : ℤ × ℤ) : ℤ × ℤ := (k.2, -k.1 - 1)

/-- The quarter-turn permutes the antiperiodic lattice. -/
def referenceDensityQuarterTurnEquiv : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := referenceDensityQuarterTurn
  invFun := referenceDensityQuarterTurnInv
  left_inv := by rintro ⟨m, n⟩; simp [referenceDensityQuarterTurn,
    referenceDensityQuarterTurnInv]
  right_inv := by rintro ⟨m, n⟩; simp [referenceDensityQuarterTurn,
    referenceDensityQuarterTurnInv]

/-- The adapted coordinates rotate by a right angle under `referenceDensityQuarterTurn`. -/
theorem referenceDensityModeCoordinate_quarterTurn (k : ℤ × ℤ) :
    referenceDensityModeCoordinate (referenceDensityQuarterTurn k) =
      (-(referenceDensityModeCoordinate k).2, (referenceDensityModeCoordinate k).1) := by
  ext <;> simp [referenceDensityQuarterTurn, referenceDensityModeCoordinate] <;> ring

/-- The inverse quarter-turn also preserves the radial cutoff. -/
theorem referenceDensityModeCoordinate_quarterTurnInv (k : ℤ × ℤ) :
    referenceDensityModeCoordinate (referenceDensityQuarterTurnInv k) =
      ((referenceDensityModeCoordinate k).2, -(referenceDensityModeCoordinate k).1) := by
  ext <;> simp [referenceDensityQuarterTurnInv, referenceDensityModeCoordinate] <;> ring

/-- The physical antiperiodic momentum undergoes the same quarter-turn as its shifted index. -/
theorem referenceDensityPhysicalModeMomentum_quarterTurn (L : ℝ) (k : ℤ × ℤ) :
    referenceDensityPhysicalModeMomentum L (referenceDensityQuarterTurn k) =
      (-(referenceDensityPhysicalModeMomentum L k).2,
        (referenceDensityPhysicalModeMomentum L k).1) := by
  unfold referenceDensityPhysicalModeMomentum
  rw [referenceDensityModeCoordinate_quarterTurn]
  ext <;> simp [Prod.smul_mk] <;> ring

/-- The physical momentum undergoes the inverse quarter-turn with the inverse index map. -/
theorem referenceDensityPhysicalModeMomentum_quarterTurnInv (L : ℝ) (k : ℤ × ℤ) :
    referenceDensityPhysicalModeMomentum L (referenceDensityQuarterTurnInv k) =
      ((referenceDensityPhysicalModeMomentum L k).2,
        -(referenceDensityPhysicalModeMomentum L k).1) := by
  unfold referenceDensityPhysicalModeMomentum
  rw [referenceDensityModeCoordinate_quarterTurnInv]
  ext <;> simp [Prod.smul_mk] <;> ring

private theorem referenceDensityQuarterTurn_norm (q : ℝ × ℝ) :
    momentumNorm (-q.2, q.1) = momentumNorm q := by
  unfold momentumNorm
  congr 1 <;> ring

private theorem referenceDensityQuarterTurnInv_norm (q : ℝ × ℝ) :
    momentumNorm (q.2, -q.1) = momentumNorm q := by
  unfold momentumNorm
  congr 1 <;> ring

/-- The UV cutoff is invariant under the antiperiodic quarter-turn. -/
theorem referenceDensityCutoffMultiplier_quarterTurn (L : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityCutoffMultiplier L N (referenceDensityQuarterTurn k) =
      referenceDensityCutoffMultiplier L N k := by
  unfold referenceDensityCutoffMultiplier
  apply honeycombShellCutoff_radial
  rw [referenceDensityPhysicalModeMomentum_quarterTurn]
  unfold momentumNorm
  congr 1 <;> simp [Prod.smul_mk] <;> ring

/-- The inverse UV quarter-turn also preserves the retained-mode carrier. -/
theorem referenceDensityCutoffMultiplier_quarterTurnInv (L : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityCutoffMultiplier L N (referenceDensityQuarterTurnInv k) =
      referenceDensityCutoffMultiplier L N k := by
  unfold referenceDensityCutoffMultiplier
  apply honeycombShellCutoff_radial
  rw [referenceDensityPhysicalModeMomentum_quarterTurnInv]
  unfold momentumNorm
  congr 1 <;> simp [Prod.smul_mk] <;> ring

/-- Quarter-turn equivalence of the finitely many retained antiperiodic modes. -/
noncomputable def referenceDensityRetainedQuarterTurn (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ReferenceDensityRetainedMode L hL N ≃ ReferenceDensityRetainedMode L hL N where
  toFun k := ⟨referenceDensityQuarterTurn k.1,
    by
      change referenceDensityCutoffMultiplier L N (referenceDensityQuarterTurn k.1) ≠ 0
      rw [referenceDensityCutoffMultiplier_quarterTurn L]
      exact k.2⟩
  invFun k := ⟨referenceDensityQuarterTurnInv k.1,
    by
      change referenceDensityCutoffMultiplier L N (referenceDensityQuarterTurnInv k.1) ≠ 0
      rw [referenceDensityCutoffMultiplier_quarterTurnInv L]
      exact k.2⟩
  left_inv := by
    intro k
    apply Subtype.ext
    simp [referenceDensityQuarterTurn, referenceDensityQuarterTurnInv]
  right_inv := by
    intro k
    apply Subtype.ext
    simp [referenceDensityQuarterTurn, referenceDensityQuarterTurnInv]

/-- The unshifted finite-cutoff propagator multiplier on the full antiperiodic lattice. -/
noncomputable def referenceDensityRawPropagatorMultiplier (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (k : ℤ × ℤ) : ℂ :=
  (referenceDensityCutoffMultiplier L N k : ℂ) /
    referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k)

/-- The finite-cutoff torus bubble at periodic momentum `p`, with the second propagator summed
over retained antiperiodic modes. -/
noncomputable def referenceDensityTorusBubble (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ *
    ∑ k : ReferenceDensityRetainedMode L hL N,
      referenceDensityRawPropagatorMultiplier L hL N ω (k.1 + p) *
        referenceDensityRawPropagatorMultiplier L hL N ω k.1

/-- The chiral dispersion gains the quarter-turn phase `±i`. -/
theorem referenceDensityDiracDispersion_quarterTurn (L : ℝ) (ω : Bool)
    (k : ℤ × ℤ) :
    referenceDensityDiracDispersion ω
        (referenceDensityTorusMomentum L (referenceDensityQuarterTurn k)) =
      (if ω then Complex.I else -Complex.I) *
        referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k) := by
  cases ω <;> apply Complex.ext <;>
    simp [referenceDensityDiracDispersion, referenceDensityTorusMomentum,
      referenceDensityPhysicalModeMomentum_quarterTurn] <;> ring

/-- Squaring the cutoff chiral propagator changes sign under quarter-turn rotation. -/
theorem referenceDensityRawPropagatorMultiplier_quarterTurn_sq (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityRawPropagatorMultiplier L hL N ω (referenceDensityQuarterTurn k) ^ 2 =
      -referenceDensityRawPropagatorMultiplier L hL N ω k ^ 2 := by
  have hcut := referenceDensityCutoffMultiplier_quarterTurn L N k
  have hdisp := referenceDensityDiracDispersion_quarterTurn L ω k
  have hne := referenceDensityDiracDispersion_ne_zero L hL ω k
  unfold referenceDensityRawPropagatorMultiplier
  rw [hcut, hdisp]
  cases ω <;> field_simp [hne] <;> simp [Complex.I_sq] <;> ring

/-- A single chiral propagator acquires the inverse quarter-turn phase. -/
theorem referenceDensityRawPropagatorMultiplier_quarterTurn (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    referenceDensityRawPropagatorMultiplier L hL N ω (referenceDensityQuarterTurn k) =
      -(if ω then Complex.I else -Complex.I) *
        referenceDensityRawPropagatorMultiplier L hL N ω k := by
  have hcut := referenceDensityCutoffMultiplier_quarterTurn L N k
  have hdisp := referenceDensityDiracDispersion_quarterTurn L ω k
  have hne := referenceDensityDiracDispersion_ne_zero L hL ω k
  have hphase : (if ω then Complex.I else -Complex.I) ^ 2 = -1 := by
    cases ω <;> simp [Complex.I_sq]
  have hphase0 : (if ω then Complex.I else -Complex.I) ≠ 0 := by
    cases ω <;> simp
  change (referenceDensityCutoffMultiplier L N (referenceDensityQuarterTurn k) : ℂ) /
      referenceDensityDiracDispersion ω
        (referenceDensityTorusMomentum L (referenceDensityQuarterTurn k)) =
    -(if ω then Complex.I else -Complex.I) *
      ((referenceDensityCutoffMultiplier L N k : ℂ) /
      referenceDensityDiracDispersion ω (referenceDensityTorusMomentum L k))
  rw [hcut, hdisp]
  field_simp [hne, hphase0]
  rw [hphase]
  ring

/-- The zero-momentum finite torus bubble vanishes by the antiperiodic quarter-turn symmetry.
This includes the contact prescription at finite ultraviolet cutoff. -/
theorem referenceDensityTorusBubble_zero (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) :
    referenceDensityTorusBubble L hL N ω (0, 0) = 0 := by
  unfold referenceDensityTorusBubble
  have hrot := Equiv.sum_comp (referenceDensityRetainedQuarterTurn L hL N)
    (fun k : ReferenceDensityRetainedMode L hL N =>
      referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2)
  have hsumrot :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityRawPropagatorMultiplier L hL N ω
          (referenceDensityQuarterTurn k.1) ^ 2) =
      ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2 := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          (fun j : ReferenceDensityRetainedMode L hL N =>
            referenceDensityRawPropagatorMultiplier L hL N ω j.1 ^ 2)
              (referenceDensityRetainedQuarterTurn L hL N k) := by
                apply Fintype.sum_congr
                intro k
                rfl
      _ = _ := hrot
  have hnegative :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2) =
      -(∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2) := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityRawPropagatorMultiplier L hL N ω
            (referenceDensityQuarterTurn k.1) ^ 2 := by
              exact hsumrot.symm
      _ = -(∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2) := by
              simp_rw [referenceDensityRawPropagatorMultiplier_quarterTurn_sq L hL N ω]
              simp
  have hzero : (∑ k : ReferenceDensityRetainedMode L hL N,
      referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2) = 0 := by
    have htwice := congrArg (fun z : ℂ => z +
      ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2) hnegative
    have h2 : (2 : ℂ) * (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2) = 0 := by
      linear_combination htwice
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hbubbleSum :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityRawPropagatorMultiplier L hL N ω (k.1 + (0, 0)) *
          referenceDensityRawPropagatorMultiplier L hL N ω k.1) = 0 := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityRawPropagatorMultiplier L hL N ω k.1 ^ 2 := by
            apply Fintype.sum_congr
            intro k
            have hp : k.1 + (0, 0) = k.1 := by
              ext <;> simp
            rw [hp, pow_two]
      _ = 0 := hzero
  simp [hbubbleSum]

/-! ### Zero-momentum finite torus bubble

```lean
theorem referenceDensityTorusBubble_zero (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) :
    referenceDensityTorusBubble L hL N ω (0, 0) = 0
```

- Torus size: `L > 0`.
- Finite UV cutoff: `N : ℕ`; the sum uses precisely the retained antiperiodic modes.
- Chirality: `ω : Bool` selects the adapted dispersion `D_ω`.
- Conclusion: the zero-momentum bubble is zero at each finite cutoff, by quarter-turn pairing.
- This is the `β_{ω,N}(0)=0` clause of the bubble bound; the uniform mixed-lower-cutoff bound and
  explicit nonzero-momentum limit are not included in this declaration.
 -/

end TiltedIsing.Impl.RG

