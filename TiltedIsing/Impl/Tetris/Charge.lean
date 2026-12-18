-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Basic
public import TiltedIsing.Frozen.Defs.ColumnHeight

/-!
# Fiber charge and Tetris sorting

This file formalizes the paper, Definition 2.1 [`def:tetris-charge`], using integer
coordinates `z` for the source's half-integer positions `k=z+1/2`. Thus the source's cut at zero
becomes `z<0` versus `0≤z`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A binary fiber has the prescribed ends if it is occupied sufficiently far left and vacant
sufficiently far right (Definition 2.1 [`def:tetris-charge`]). -/
def HasEnds (ω : ℤ → Bool) : Prop :=
  (∃ L : ℤ, ∀ z < L, ω z = true) ∧ (∃ R : ℤ, ∀ z ≥ R, ω z = false)

/-- The charge of a fiber, with the source's half-integer position `k` represented by the integer
lower-corner coordinate `z=k-1/2` (Definition 2.1 [`def:tetris-charge`]). -/
noncomputable def charge (ω : ℤ → Bool) : ℤ :=
  ({z : ℤ | 0 ≤ z ∧ ω z = true}.ncard : ℤ) -
    ({z : ℤ | z < 0 ∧ ω z = false}.ncard : ℤ)

/-- The decreasing graph fiber with the same charge (Definition 2.1 [`def:tetris-charge`]). -/
noncomputable def sorted (ω : ℤ → Bool) : ℤ → Bool := fun z => decide (z < charge ω)

/-- The `i`-th coordinate of a lower-corner cube, with `0,1,2` corresponding to `e₁,e₂,e₃`. -/
def cubeCoord (c : ℤ × ℤ × ℤ) (i : Fin 3) : ℤ :=
  match i with
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2

/-- Replace the `i`-th coordinate of a lower-corner cube. -/
def setCubeCoord (c : ℤ × ℤ × ℤ) (i : Fin 3) (z : ℤ) : ℤ × ℤ × ℤ :=
  match i with
  | 0 => (z, c.2.1, c.2.2)
  | 1 => (c.1, z, c.2.2)
  | 2 => (c.1, c.2.1, z)

/-- The binary sequence on the coordinate fiber through `c`, reindexed by the lower-corner
coordinate `z` (Definition 2.1 [`def:tetris-charge`]). -/
def fiber (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool) (c : ℤ × ℤ × ℤ) : ℤ → Bool :=
  fun z => σ (setCubeCoord c i z)

/-- Every fiber parallel to `eᵢ` has the ends required to define the source Tetris map. -/
def HasFiberEnds (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool) : Prop :=
  ∀ c : ℤ × ℤ × ℤ, HasEnds (fiber i σ c)

/-- Sort each coordinate fiber into its decreasing graph fiber (Definition 2.1 [`def:tetris-charge`]). Its source domain is configurations satisfying `HasFiberEnds`; the formula also gives
a total extension to all Boolean configurations. -/
noncomputable def tetris (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool) : ℤ × ℤ × ℤ → Bool :=
  fun c => sorted (fiber i σ c) (cubeCoord c i)

/-- A graph column of height `h` has charge `h` (Definition 2.1 [`def:tetris-charge`]). -/
theorem charge_graphColumn (h : ℤ) :
    charge (fun z : ℤ => decide (z < h)) = h := by
  classical
  by_cases hh : 0 ≤ h
  · have hplus : {z : ℤ | 0 ≤ z ∧ decide (z < h) = true} = Set.Ico 0 h := by
      ext z
      change (0 ≤ z ∧ decide (z < h) = true) ↔ 0 ≤ z ∧ z < h
      simp only [decide_eq_true_eq]
    have hminus : {z : ℤ | z < 0 ∧ decide (z < h) = false} = ∅ := by
      ext z
      change (z < 0 ∧ decide (z < h) = false) ↔ False
      constructor
      · rintro ⟨hz0, hfalse⟩
        have hnot : ¬ z < h := by simpa using hfalse
        exact hnot (lt_of_lt_of_le hz0 hh)
      · intro hfalse
        contradiction
    rw [charge, hplus, hminus]
    simp only [Set.ncard_empty, sub_zero, Set.ncard_Ico, Int.card_Ico]
    rw [Int.toNat_of_nonneg hh]
    omega
  · have hh' : h < 0 := by omega
    have hplus : {z : ℤ | 0 ≤ z ∧ decide (z < h) = true} = ∅ := by
      ext z
      change (0 ≤ z ∧ decide (z < h) = true) ↔ False
      constructor
      · rintro ⟨hz0, htrue⟩
        have hlt : z < h := of_decide_eq_true htrue
        omega
      · intro hfalse
        contradiction
    have hminus : {z : ℤ | z < 0 ∧ decide (z < h) = false} = Set.Ico h 0 := by
      ext z
      change (z < 0 ∧ decide (z < h) = false) ↔ h ≤ z ∧ z < 0
      constructor
      · rintro ⟨hz0, hfalse⟩
        have hnot : ¬ z < h := by simpa using hfalse
        exact ⟨le_of_not_gt hnot, hz0⟩
      · rintro ⟨hzh, hz0⟩
        exact ⟨hz0, by simp [not_lt.mpr hzh]⟩
    rw [charge, hplus, hminus]
    simp only [Set.ncard_empty, zero_sub, Set.ncard_Ico, Int.card_Ico]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -h)]
    omega

/-- The sorted fiber has the prescribed occupied and vacant tails. -/
theorem sorted_hasEnds (ω : ℤ → Bool) : HasEnds (sorted ω) := by
  refine ⟨⟨charge ω, ?_⟩, ⟨charge ω, ?_⟩⟩
  · intro z hz
    simp [sorted, hz]
  · intro z hz
    simp [sorted, not_lt.mpr hz]

/-- Sorting preserves fiber charge (Definition 2.1 [`def:tetris-charge`]). -/
theorem charge_sorted (ω : ℤ → Bool) (_hω : HasEnds ω) :
    charge (sorted ω) = charge ω := by
  change charge (fun z : ℤ => decide (z < charge ω)) = charge ω
  exact charge_graphColumn (charge ω)

/-- The charge of a vertical fiber is the frozen column magnetization; this is an unconditional
identity because both definitions use the same `Set.ncard` formula (Definition 2.1 [`def:tetris-charge`]). -/
theorem charge_column_eq_columnHeight (σ : ℤ × ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    charge (fiber 2 σ (x.1, x.2, 0)) = TiltedIsing.columnHeight σ x := by
  rfl

private theorem antitone_with_ends_is_graph (ω : ℤ → Bool) (hω : HasEnds ω)
    (hanti : Antitone ω) : ∃ h : ℤ, ω = fun z => decide (z < h) := by
  rcases hω with ⟨⟨L, hL⟩, ⟨R, hR⟩⟩
  have hnonempty : ∃ z : ℤ, ω z = false := ⟨R, hR R le_rfl⟩
  have hbounded : ∃ b : ℤ, ∀ z, ω z = false → b ≤ z := by
    refine ⟨L, fun z hz => ?_⟩
    by_contra hnot
    have hzlt : z < L := lt_of_not_ge hnot
    rw [hL z hzlt] at hz
    cases hz
  obtain ⟨h, hh, hleast⟩ := Int.exists_least_of_bdd hbounded hnonempty
  refine ⟨h, funext fun z => ?_⟩
  by_cases hzh : z < h
  · have hnfalse : ω z ≠ false := by
      intro hf
      exact (not_le_of_gt hzh) (hleast z hf)
    have : ω z = true := by
      cases hz : ω z <;> simp_all
    simp [this, hzh]
  · have hhz : h ≤ z := le_of_not_gt hzh
    have hv : ω z ≤ false := by simpa [hh] using hanti hhz
    have hzfalse : ω z = false := le_antisymm hv (by simp)
    simp [hzfalse, hzh]

/-- An antitone fiber with the prescribed ends is uniquely determined by its charge; in particular
the sorted fiber is the unique decreasing fiber with the original charge
(Definition 2.1 [`def:tetris-charge`]). -/
theorem sorted_unique (ω : ℤ → Bool) (_hω : HasEnds ω) :
    ∀ ν : ℤ → Bool, HasEnds ν → Antitone ν → charge ν = charge ω → ν = sorted ω := by
  intro ν hν hanti hcharge
  obtain ⟨h, rfl⟩ := antitone_with_ends_is_graph ν hν hanti
  have hval : h = charge ω := by
    calc
      h = charge (fun z : ℤ => decide (z < h)) := (charge_graphColumn h).symm
      _ = charge ω := hcharge
  funext z
  simp [sorted, hval]

/-- The Tetris map is fiberwise `sorted` on every fiber having the prescribed ends
(Definition 2.1 [`def:tetris-charge`]). -/
theorem tetris_fiber_sorted (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (_hσ : HasFiberEnds i σ) (c : ℤ × ℤ × ℤ) :
    fiber i (tetris i σ) c = sorted (fiber i σ c) := by
  fin_cases i
  · funext z
    have hf : fiber 0 σ (setCubeCoord c 0 z) = fiber 0 σ c := by
      funext w
      rfl
    change sorted (fiber 0 σ (setCubeCoord c 0 z)) z = sorted (fiber 0 σ c) z
    rw [hf]
  · funext z
    have hf : fiber 1 σ (setCubeCoord c 1 z) = fiber 1 σ c := by
      funext w
      rfl
    change sorted (fiber 1 σ (setCubeCoord c 1 z)) z = sorted (fiber 1 σ c) z
    rw [hf]
  · funext z
    have hf : fiber 2 σ (setCubeCoord c 2 z) = fiber 2 σ c := by
      funext w
      rfl
    change sorted (fiber 2 σ (setCubeCoord c 2 z)) z = sorted (fiber 2 σ c) z
    rw [hf]

/-- Pointwise Tetris sorting formula, in the integer reindexing of the source's
half-integer coordinates (eq. (2.1) [`eq:tetris-map`]). -/
theorem tetris_apply (i : Fin 3) (σ : ℤ × ℤ × ℤ → Bool)
    (_hσ : HasFiberEnds i σ) (c : ℤ × ℤ × ℤ) :
    tetris i σ c = decide (cubeCoord c i < charge (fiber i σ c)) := by
  simp [tetris, sorted]

end TiltedIsing.Impl.Tetris

end
