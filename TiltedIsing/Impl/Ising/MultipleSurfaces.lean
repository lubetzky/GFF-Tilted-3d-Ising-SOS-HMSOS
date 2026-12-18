-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ImageLaw

import Mathlib.Tactic

/-!
# Minimum area of an end-separating surface

This is the sorting step in the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`].  The end-separating
component is represented by its binary cochain configuration in a finite tilted cylinder; its
area is the frozen per-cell Ising energy.  This file proves the generic monotone area identity for
every finite cylinder cutoff before applying the energy-decreasing sorting maps.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

private theorem tetris_eq_self_of_antitone (i : Fin 3) (σ : Cube → Bool)
    (hends : HasFiberEnds i σ) (hmono : AntitoneIn i σ) : tetris i σ = σ := by
  funext c
  let ω := fiber i σ c
  have hw : HasEnds ω := hends c
  have hstep (z : ℤ) : stepCube (setCubeCoord c i z) i =
      setCubeCoord c i (z + 1) := by
    fin_cases i <;> rfl
  have hanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro z
    have h := hmono (setCubeCoord c i z)
    change σ (stepCube (setCubeCoord c i z) i) ≤ σ (setCubeCoord c i z) at h
    rw [hstep z] at h
    simpa [ω, fiber] using h)
  have hsorted := sorted_unique ω hw ω hw hanti rfl
  have hval := congrFun hsorted.symm (cubeCoord c i)
  have hc : setCubeCoord c i (cubeCoord c i) = c := by
    fin_cases i <;> rfl
  change sorted (fiber i σ c) (cubeCoord c i) = σ c
  simpa [ω, fiber, hc] using hval

private theorem columnHeight_shift₁ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (x y : ℤ) :
    TiltedIsing.columnHeight σ (x + (n : ℕ), y) =
      TiltedIsing.columnHeight σ (x, y) - (Θ₁ : ℕ) := by
  let h₀ := TiltedIsing.columnHeight σ (x, y)
  let h₁ := TiltedIsing.columnHeight σ (x + (n : ℕ), y)
  have hcut (z : ℤ) : z - (Θ₁ : ℕ) < h₁ ↔ z < h₀ := by
    have hp := (hσ.1 (x, y, z)).1
    have hb : decide (z - (Θ₁ : ℕ) < h₁) = decide (z < h₀) := by
      calc
        decide (z - (Θ₁ : ℕ) < h₁) = σ (x + (n : ℕ), y, z - (Θ₁ : ℕ)) :=
          (hgraph (x + (n : ℕ), y) (z - (Θ₁ : ℕ))).symm
        _ = σ (x, y, z) := hp
        _ = decide (z < h₀) := hgraph (x, y) z
    constructor
    · intro hz
      have htrue : decide (z - (Θ₁ : ℕ) < h₁) = true := decide_eq_true hz
      rw [hb] at htrue
      exact of_decide_eq_true htrue
    · intro hz
      have htrue : decide (z < h₀) = true := decide_eq_true hz
      rw [← hb] at htrue
      exact of_decide_eq_true htrue
  have hleft : h₁ + (Θ₁ : ℕ) ≤ h₀ := by
    have hnot : ¬ h₀ - (Θ₁ : ℕ) < h₁ := by
      intro hh
      have h := (hcut h₀).mp hh
      omega
    omega
  have hright : h₀ ≤ h₁ + (Θ₁ : ℕ) := by
    have h := (hcut (h₀ - 1)).mpr (by omega)
    omega
  change h₁ = h₀ - (Θ₁ : ℕ)
  omega

private theorem columnHeight_shift₂ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (x y : ℤ) :
    TiltedIsing.columnHeight σ (x, y + (n : ℕ)) =
      TiltedIsing.columnHeight σ (x, y) - (Θ₂ : ℕ) := by
  let h₀ := TiltedIsing.columnHeight σ (x, y)
  let h₁ := TiltedIsing.columnHeight σ (x, y + (n : ℕ))
  have hcut (z : ℤ) : z - (Θ₂ : ℕ) < h₁ ↔ z < h₀ := by
    have hp := (hσ.1 (x, y, z)).2
    have hb : decide (z - (Θ₂ : ℕ) < h₁) = decide (z < h₀) := by
      calc
        decide (z - (Θ₂ : ℕ) < h₁) = σ (x, y + (n : ℕ), z - (Θ₂ : ℕ)) :=
          (hgraph (x, y + (n : ℕ)) (z - (Θ₂ : ℕ))).symm
        _ = σ (x, y, z) := hp
        _ = decide (z < h₀) := hgraph (x, y) z
    constructor
    · intro hz
      have htrue : decide (z - (Θ₂ : ℕ) < h₁) = true := decide_eq_true hz
      rw [hb] at htrue
      exact of_decide_eq_true htrue
    · intro hz
      have htrue : decide (z < h₀) = true := decide_eq_true hz
      rw [← hb] at htrue
      exact of_decide_eq_true htrue
  have hleft : h₁ + (Θ₂ : ℕ) ≤ h₀ := by
    have hnot : ¬ h₀ - (Θ₂ : ℕ) < h₁ := by
      intro hh
      have h := (hcut h₀).mp hh
      omega
    omega
  have hright : h₀ ≤ h₁ + (Θ₂ : ℕ) := by
    have h := (hcut (h₀ - 1)).mpr (by omega)
    omega
  change h₁ = h₀ - (Θ₂ : ℕ)
  omega

private abbrev AreaCell (n : ℕ+) := Fin (n : ℕ) × Fin (n : ℕ)

private abbrev AreaBondIndex (n : ℕ+) := Fin 3 × AreaCell n

private def areaCube {n : ℕ+} (u : AreaCell n) (z : ℤ) : Cube :=
  (((u.1.val : ℕ) : ℤ), ((u.2.val : ℕ) : ℤ), z)

private def areaCellBondPositions (σ : Cube → Bool) (i : Fin 3)
    {n : ℕ+} (u : AreaCell n) : Set ℤ :=
  {z | σ (areaCube u z) ≠ σ (stepCube (areaCube u z) i)}

private def areaCellBonds (σ : Cube → Bool) (i : Fin 3)
    {n : ℕ+} (u : AreaCell n) : Set (Bond) :=
  (fun z => (areaCube u z, i)) '' areaCellBondPositions σ i u

private def areaBonds (n : ℕ+) (σ : Cube → Bool) : Set Bond :=
  {p | 0 ≤ p.1.1 ∧ p.1.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ p.1.2.1 ∧ p.1.2.1 < ((n : ℕ) : ℤ) ∧ p ∈ disagreementBonds σ}

private def areaBondsByIndex (σ : Cube → Bool) {n : ℕ+} (q : AreaBondIndex n) : Set Bond :=
  areaCellBonds σ q.1 q.2

private theorem stepCube_eq_add_unitVec (c : Cube) (i : Fin 3) :
    stepCube c i = c + TiltedIsing.unitVec i := by
  fin_cases i <;>
    simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def]

private theorem areaHeight_monoX (σ : Cube → Bool) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) (x y : ℤ) :
    TiltedIsing.columnHeight σ (x + 1, y) ≤ TiltedIsing.columnHeight σ (x, y) := by
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  apply charge_mono (fiber 2 σ (x + 1, y, 0)) (fiber 2 σ (x, y, 0))
  · exact hends (x + 1, y, 0)
  · exact hends (x, y, 0)
  · intro z
    have h := hmono (x, y, z)
    simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using h

private theorem areaHeight_monoY (σ : Cube → Bool) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) (x y : ℤ) :
    TiltedIsing.columnHeight σ (x, y + 1) ≤ TiltedIsing.columnHeight σ (x, y) := by
  rw [← charge_column_eq_columnHeight, ← charge_column_eq_columnHeight]
  apply charge_mono (fiber 2 σ (x, y + 1, 0)) (fiber 2 σ (x, y, 0))
  · exact hends (x, y + 1, 0)
  · exact hends (x, y, 0)
  · intro z
    have h := hmono (x, y, z)
    simpa [AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using h

private theorem areaCellBondPositions_zero (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) {n : ℕ+} (u : AreaCell n) :
    areaCellBondPositions σ 0 u =
      Set.Ico (TiltedIsing.columnHeight σ ((u.1 : ℕ) + 1, (u.2 : ℕ)))
        (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ))) := by
  let x : ℤ := (u.1.val : ℤ)
  let y : ℤ := (u.2.val : ℤ)
  let h₀ := TiltedIsing.columnHeight σ (x, y)
  let h₁ := TiltedIsing.columnHeight σ (x + 1, y)
  have hheight : h₁ ≤ h₀ := areaHeight_monoX σ hends hmono x y
  ext z
  simp only [areaCellBondPositions, Set.mem_setOf_eq, Set.mem_Ico,
    areaCube, stepCube, setCubeCoord, cubeCoord]
  change (σ (x, y, z) ≠ σ (x + 1, y, z)) ↔ h₁ ≤ z ∧ z < h₀
  rw [hgraph (x, y) z, hgraph (x + 1, y) z]
  by_cases hz₀ : z < h₀ <;> by_cases hz₁ : z < h₁ <;>
    simp [hz₀, hz₁] <;> omega

private theorem areaCellBondPositions_one (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) {n : ℕ+} (u : AreaCell n) :
    areaCellBondPositions σ 1 u =
      Set.Ico (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ) + 1))
        (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ))) := by
  let x : ℤ := (u.1.val : ℤ)
  let y : ℤ := (u.2.val : ℤ)
  let h₀ := TiltedIsing.columnHeight σ (x, y)
  let h₁ := TiltedIsing.columnHeight σ (x, y + 1)
  have hheight : h₁ ≤ h₀ := areaHeight_monoY σ hends hmono x y
  ext z
  simp only [areaCellBondPositions, Set.mem_setOf_eq, Set.mem_Ico,
    areaCube, stepCube, setCubeCoord, cubeCoord]
  change (σ (x, y, z) ≠ σ (x, y + 1, z)) ↔ h₁ ≤ z ∧ z < h₀
  rw [hgraph (x, y) z, hgraph (x, y + 1) z]
  by_cases hz₀ : z < h₀ <;> by_cases hz₁ : z < h₁ <;>
    simp [hz₀, hz₁] <;> omega

private theorem areaCellBondPositions_two (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) {n : ℕ+} (u : AreaCell n) :
    areaCellBondPositions σ 2 u =
      {TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ)) - 1} := by
  let x : ℤ := (u.1.val : ℤ)
  let y : ℤ := (u.2.val : ℤ)
  let h := TiltedIsing.columnHeight σ (x, y)
  ext z
  simp only [areaCellBondPositions, Set.mem_setOf_eq, Set.mem_singleton_iff,
    areaCube, stepCube, setCubeCoord, cubeCoord]
  change (σ (x, y, z) ≠ σ (x, y, z + 1)) ↔ z = h - 1
  rw [hgraph (x, y) z, hgraph (x, y) (z + 1)]
  by_cases hz : z < h <;> by_cases hz' : z + 1 < h <;> simp [hz, hz'] <;> omega

private theorem areaCellBonds_finite (σ : Cube → Bool) (hgraph : IsGraphConfiguration σ)
    (hends : HasFiberEnds 2 σ) (h0 : AntitoneIn 0 σ) (h1 : AntitoneIn 1 σ)
    {n : ℕ+} (i : Fin 3) (u : AreaCell n) : (areaCellBonds σ i u).Finite := by
  classical
  fin_cases i
  · have hpos := areaCellBondPositions_zero σ hgraph hends h0 u
    have hfin : (areaCellBondPositions σ 0 u).Finite := hpos ▸ Set.finite_Ico _ _
    simpa [areaCellBonds] using hfin.image (fun z => (areaCube u z, (0 : Fin 3)))
  · have hpos := areaCellBondPositions_one σ hgraph hends h1 u
    have hfin : (areaCellBondPositions σ 1 u).Finite := hpos ▸ Set.finite_Ico _ _
    simpa [areaCellBonds] using hfin.image (fun z => (areaCube u z, (1 : Fin 3)))
  · have hpos := areaCellBondPositions_two σ hgraph u
    have hfin : (areaCellBondPositions σ 2 u).Finite := hpos ▸ Set.finite_singleton _
    simpa [areaCellBonds] using hfin.image (fun z => (areaCube u z, (2 : Fin 3)))

private theorem areaBonds_eq_iUnion (n : ℕ+) (σ : Cube → Bool) :
    areaBonds n σ = ⋃ q : AreaBondIndex n, areaBondsByIndex σ q := by
  classical
  ext p
  constructor
  · intro hp
    rcases p with ⟨⟨x, y, z⟩, i⟩
    rcases hp with ⟨hx0, hxn, hy0, hyn, hp⟩
    let a : Fin (n : ℕ) := ⟨x.toNat, by
      have hn : (n : ℕ) ≠ 0 := Nat.ne_of_gt n.pos
      have := (Int.toNat_lt_of_ne_zero hn).2 hxn
      simpa using this⟩
    let b : Fin (n : ℕ) := ⟨y.toNat, by
      have hn : (n : ℕ) ≠ 0 := Nat.ne_of_gt n.pos
      have := (Int.toNat_lt_of_ne_zero hn).2 hyn
      simpa using this⟩
    have hxa : ((a.val : ℕ) : ℤ) = x := by
      simp [a, Int.toNat_of_nonneg hx0]
    have hyb : ((b.val : ℕ) : ℤ) = y := by
      simp [b, Int.toNat_of_nonneg hy0]
    let q : AreaBondIndex n := ⟨i, ⟨a, b⟩⟩
    refine Set.mem_iUnion.mpr ⟨q, ?_⟩
    rw [areaBondsByIndex, areaCellBonds]
    rw [Set.mem_image]
    refine ⟨z, ?_, ?_⟩
    · change σ (areaCube (a, b) z) ≠ σ (stepCube (areaCube (a, b) z) i)
      have hcoord : areaCube (a, b) z = (x, y, z) := by
        simp [areaCube, hxa, hyb]
      rw [hcoord, stepCube_eq_add_unitVec]
      exact hp
    · apply Prod.ext
      · apply Prod.ext <;> simp [q, areaCube, hxa, hyb]
      · rfl
  · intro hp
    rcases Set.mem_iUnion.mp hp with ⟨q, hp⟩
    rcases q with ⟨i, u⟩
    simp only [areaBondsByIndex, areaCellBonds, Set.mem_image] at hp
    rcases hp with ⟨z, hz, rfl⟩
    rcases u with ⟨a, b⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change 0 ≤ ((a.val : ℕ) : ℤ)
      positivity
    · change ((a.val : ℕ) : ℤ) < ((n : ℕ) : ℤ)
      exact_mod_cast a.isLt
    · change 0 ≤ ((b.val : ℕ) : ℤ)
      positivity
    · change ((b.val : ℕ) : ℤ) < ((n : ℕ) : ℤ)
      exact_mod_cast b.isLt
    · simpa [disagreementBonds, areaCellBondPositions, stepCube_eq_add_unitVec] using hz

private theorem areaBondsByIndex_pairwiseDisjoint (n : ℕ+) (σ : Cube → Bool) :
    Pairwise (Function.onFun Disjoint (areaBondsByIndex σ : AreaBondIndex n → Set Bond)) := by
  intro a b hab
  refine Set.disjoint_left.mpr ?_
  intro p hp hq
  rcases a with ⟨i, ⟨x, y⟩⟩
  rcases b with ⟨j, ⟨x', y'⟩⟩
  simp only [areaBondsByIndex, areaCellBonds, Set.mem_image] at hp hq
  rcases hp with ⟨z, hz, rfl⟩
  rcases hq with ⟨z', hz', heq⟩
  have hi : i = j := (congrArg Prod.snd heq).symm
  have hx : x = x' := by
    have h := congrArg (fun p : Bond => p.1.1) heq
    have hv : x'.val = x.val := by simpa [areaCube] using h
    exact Fin.ext hv.symm
  have hy : y = y' := by
    have h := congrArg (fun p : Bond => p.1.2.1) heq
    have hv : y'.val = y.val := by simpa [areaCube] using h
    exact Fin.ext hv.symm
  exact hab (Prod.ext hi (Prod.ext hx hy))

private theorem areaCellBonds_ncard_zero (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) {n : ℕ+} (u : AreaCell n) :
    (areaCellBonds σ 0 u).ncard =
      (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ)) -
        TiltedIsing.columnHeight σ ((u.1 : ℕ) + 1, (u.2 : ℕ))).toNat := by
  have hinj : Function.Injective (fun z : ℤ => (areaCube u z, (0 : Fin 3))) := by
    intro z z' h
    exact congrArg (fun p : Bond => p.1.2.2) h
  rw [areaCellBonds, Set.ncard_image_of_injective _ hinj,
    areaCellBondPositions_zero σ hgraph hends hmono u, Set.ncard_Ico, Int.card_Ico]

private theorem areaCellBonds_ncard_one (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) {n : ℕ+} (u : AreaCell n) :
    (areaCellBonds σ 1 u).ncard =
      (TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ)) -
        TiltedIsing.columnHeight σ ((u.1 : ℕ), (u.2 : ℕ) + 1)).toNat := by
  have hinj : Function.Injective (fun z : ℤ => (areaCube u z, (1 : Fin 3))) := by
    intro z z' h
    exact congrArg (fun p : Bond => p.1.2.2) h
  rw [areaCellBonds, Set.ncard_image_of_injective _ hinj,
    areaCellBondPositions_one σ hgraph hends hmono u, Set.ncard_Ico, Int.card_Ico]

private theorem areaCellBonds_ncard_two (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) {n : ℕ+} (u : AreaCell n) :
    (areaCellBonds σ 2 u).ncard = 1 := by
  have hinj : Function.Injective (fun z : ℤ => (areaCube u z, (2 : Fin 3))) := by
    intro z z' h
    exact congrArg (fun p : Bond => p.1.2.2) h
  rw [areaCellBonds, Set.ncard_image_of_injective _ hinj,
    areaCellBondPositions_two σ hgraph u]
  simp

private theorem areaBonds_ncard_eq_finsum (n : ℕ+) (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (h0 : AntitoneIn 0 σ) (h1 : AntitoneIn 1 σ) :
    (areaBonds n σ).ncard = ∑ᶠ q : AreaBondIndex n, (areaBondsByIndex σ q).ncard := by
  classical
  rw [areaBonds_eq_iUnion]
  change (⋃ q : AreaBondIndex n, areaCellBonds σ q.1 q.2).ncard =
    ∑ᶠ q : AreaBondIndex n, (areaCellBonds σ q.1 q.2).ncard
  exact Set.ncard_iUnion_of_finite
    (fun q => areaCellBonds_finite σ hgraph hends h0 h1 q.1 q.2)
    (areaBondsByIndex_pairwiseDisjoint n σ)

private theorem sum_range_adjacent_sub (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (f k - f (k + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      omega

private theorem areaHeight_sumX (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) (y : ℤ) :
    (∑ x ∈ Finset.range (n : ℕ),
      (TiltedIsing.columnHeight σ ((x : ℕ), y) -
        TiltedIsing.columnHeight σ ((x : ℕ) + 1, y)).toNat) = Θ₁ := by
  let H : ℕ → ℤ := fun x => TiltedIsing.columnHeight σ ((x : ℕ), y)
  have hstep (x : ℕ) : H (x + 1) ≤ H x := by
    dsimp [H]
    exact areaHeight_monoX σ hends hmono (x : ℤ) y
  have hperiod : H (n : ℕ) = H 0 - (Θ₁ : ℕ) := by
    dsimp [H]
    simpa using columnHeight_shift₁ n Θ₁ Θ₂ M σ hσ hgraph 0 y
  have hcast :
      (∑ x ∈ Finset.range (n : ℕ),
        ((H x - H (x + 1)).toNat : ℤ)) = (Θ₁ : ℤ) := by
    calc
      (∑ x ∈ Finset.range (n : ℕ),
          ((H x - H (x + 1)).toNat : ℤ)) =
        ∑ x ∈ Finset.range (n : ℕ), (H x - H (x + 1)) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact (Int.eq_natCast_toNat.mpr (sub_nonneg.mpr (hstep x))).symm
      _ = H 0 - H (n : ℕ) := sum_range_adjacent_sub H n
      _ = (Θ₁ : ℤ) := by rw [hperiod]; omega
  change (∑ x ∈ Finset.range (n : ℕ), (H x - H (x + 1)).toNat) = Θ₁
  exact_mod_cast hcast

private theorem areaHeight_sumY (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) (x : ℤ) :
    (∑ y ∈ Finset.range (n : ℕ),
      (TiltedIsing.columnHeight σ (x, (y : ℕ)) -
        TiltedIsing.columnHeight σ (x, (y : ℕ) + 1)).toNat) = Θ₂ := by
  let H : ℕ → ℤ := fun y => TiltedIsing.columnHeight σ (x, (y : ℕ))
  have hstep (y : ℕ) : H (y + 1) ≤ H y := by
    dsimp [H]
    exact areaHeight_monoY σ hends hmono x (y : ℤ)
  have hperiod : H (n : ℕ) = H 0 - (Θ₂ : ℕ) := by
    dsimp [H]
    simpa using columnHeight_shift₂ n Θ₁ Θ₂ M σ hσ hgraph x 0
  have hcast :
      (∑ y ∈ Finset.range (n : ℕ),
        ((H y - H (y + 1)).toNat : ℤ)) = (Θ₂ : ℤ) := by
    calc
      (∑ y ∈ Finset.range (n : ℕ),
          ((H y - H (y + 1)).toNat : ℤ)) =
        ∑ y ∈ Finset.range (n : ℕ), (H y - H (y + 1)) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact (Int.eq_natCast_toNat.mpr (sub_nonneg.mpr (hstep y))).symm
      _ = H 0 - H (n : ℕ) := sum_range_adjacent_sub H n
      _ = (Θ₂ : ℤ) := by rw [hperiod]; omega
  change (∑ y ∈ Finset.range (n : ℕ), (H y - H (y + 1)).toNat) = Θ₂
  exact_mod_cast hcast

private theorem areaHeight_sumXFin (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 0 σ) (y : ℤ) :
    (∑ x : Fin (n : ℕ),
      (TiltedIsing.columnHeight σ ((x.val : ℕ), y) -
        TiltedIsing.columnHeight σ ((x.val : ℕ) + 1, y)).toNat) = Θ₁ := by
  calc
    (∑ x : Fin (n : ℕ),
        (TiltedIsing.columnHeight σ ((x.val : ℕ), y) -
          TiltedIsing.columnHeight σ ((x.val : ℕ) + 1, y)).toNat) =
      ∑ x ∈ Finset.range (n : ℕ),
        (TiltedIsing.columnHeight σ ((x : ℕ), y) -
          TiltedIsing.columnHeight σ ((x : ℕ) + 1, y)).toNat := by
          exact Fin.sum_univ_eq_sum_range (fun x : ℕ =>
            (TiltedIsing.columnHeight σ ((x : ℕ), y) -
              TiltedIsing.columnHeight σ ((x : ℕ) + 1, y)).toNat) (n : ℕ)
    _ = Θ₁ := areaHeight_sumX n Θ₁ Θ₂ M σ hσ hgraph hends hmono y

private theorem areaHeight_sumYFin (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : AntitoneIn 1 σ) (x : ℤ) :
    (∑ y : Fin (n : ℕ),
      (TiltedIsing.columnHeight σ (x, (y.val : ℕ)) -
        TiltedIsing.columnHeight σ (x, (y.val : ℕ) + 1)).toNat) = Θ₂ := by
  calc
    (∑ y : Fin (n : ℕ),
        (TiltedIsing.columnHeight σ (x, (y.val : ℕ)) -
          TiltedIsing.columnHeight σ (x, (y.val : ℕ) + 1)).toNat) =
      ∑ y ∈ Finset.range (n : ℕ),
        (TiltedIsing.columnHeight σ (x, (y : ℕ)) -
          TiltedIsing.columnHeight σ (x, (y : ℕ) + 1)).toNat := by
          exact Fin.sum_univ_eq_sum_range (fun y : ℕ =>
            (TiltedIsing.columnHeight σ (x, (y : ℕ)) -
              TiltedIsing.columnHeight σ (x, (y : ℕ) + 1)).toNat) (n : ℕ)
    _ = Θ₂ := areaHeight_sumY n Θ₁ Θ₂ M σ hσ hgraph hends hmono x

private theorem areaBonds_ncard_eq_orientationSums (n : ℕ+) (σ : Cube → Bool)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (h0 : AntitoneIn 0 σ) (h1 : AntitoneIn 1 σ) :
    (areaBonds n σ).ncard =
      (∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard) +
      (∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard) +
      (∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard) := by
  classical
  rw [areaBonds_ncard_eq_finsum n σ hgraph hends h0 h1]
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  rw [Fin.sum_univ_three]
  rfl

private theorem areaBonds_ncard_eq_sectorArea (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (σ : Cube → Bool)
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hgraph : IsGraphConfiguration σ) (hends : HasFiberEnds 2 σ)
    (hmono : IsMonotoneSurface σ) :
    (areaBonds n σ).ncard = sectorArea n Θ₁ Θ₂ := by
  classical
  rcases hmono with ⟨h0, h1, h2⟩
  have hcounts := areaBonds_ncard_eq_orientationSums n σ hgraph hends h0 h1
  have hx :
      (∑ u : AreaCell n, (areaCellBonds σ 0 u).ncard) = (n : ℕ) * (Θ₁ : ℕ) := by
    simp_rw [areaCellBonds_ncard_zero σ hgraph hends h0]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      (∑ y : Fin (n : ℕ), ∑ x : Fin (n : ℕ),
          (TiltedIsing.columnHeight σ ((x.val : ℕ), (y.val : ℕ)) -
            TiltedIsing.columnHeight σ ((x.val : ℕ) + 1, (y.val : ℕ))).toNat) =
        ∑ y : Fin (n : ℕ), (Θ₁ : ℕ) := by
          apply Finset.sum_congr rfl
          intro y hy
          exact areaHeight_sumXFin n Θ₁ Θ₂ M σ hσ hgraph hends h0 (y.val : ℤ)
      _ = (n : ℕ) * (Θ₁ : ℕ) := by simp
  have hy :
      (∑ u : AreaCell n, (areaCellBonds σ 1 u).ncard) = (n : ℕ) * (Θ₂ : ℕ) := by
    simp_rw [areaCellBonds_ncard_one σ hgraph hends h1]
    rw [Fintype.sum_prod_type]
    calc
      (∑ x : Fin (n : ℕ), ∑ y : Fin (n : ℕ),
          (TiltedIsing.columnHeight σ ((x.val : ℕ), (y.val : ℕ)) -
            TiltedIsing.columnHeight σ ((x.val : ℕ), (y.val : ℕ) + 1)).toNat) =
        ∑ x : Fin (n : ℕ), (Θ₂ : ℕ) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact areaHeight_sumYFin n Θ₁ Θ₂ M σ hσ hgraph hends h1 (x.val : ℤ)
      _ = (n : ℕ) * (Θ₂ : ℕ) := by simp
  have hz :
      (∑ u : AreaCell n, (areaCellBonds σ 2 u).ncard) = (n : ℕ) ^ 2 := by
    simp [areaCellBonds_ncard_two σ hgraph, AreaCell, Fintype.sum_prod_type, pow_two]
  rw [hcounts, hx, hy, hz, sectorArea]
  ring

private theorem isingEnergy_eq_areaBonds (n : ℕ+) (σ : Cube → Bool) :
    TiltedIsing.isingEnergy n σ = (areaBonds n σ).ncard := by
  unfold TiltedIsing.isingEnergy areaBonds
  congr 1

/-- Every monotone surface in the fixed tilted sector has the same reference area
(Definition 2.3 [`def:image-law`]). The three bond orientations contribute respectively the
two prescribed slope totals and one vertical crossing per transverse cell. -/
theorem imageLaw_sectorArea (n Θ₁ Θ₂ : ℕ+)
    (σ : IsingTorusConfig n Θ₁ Θ₂)
    (hmono : IsMonotoneSurface σ.1) :
    TiltedIsing.isingEnergy n σ.1 = sectorArea n Θ₁ Θ₂ := by
  let M := ⌈Real.exp (((n : ℕ) : ℝ) ^ 2)⌉₊
  have hends := TiltedIsing.Impl.Tetris.hasFiberEnds_of_tiltedConfigs
    n Θ₁ Θ₂ M σ.1 σ.2
  have hgraph : IsGraphConfiguration σ.1 := by
    have hgraphT := tetris_vertical_graph σ.1 (hends 2)
    have hfix := tetris_eq_self_of_antitone 2 σ.1 (hends 2) hmono.2.2
    rw [hfix] at hgraphT
    exact hgraphT
  rw [isingEnergy_eq_areaBonds]
  exact areaBonds_ncard_eq_sectorArea n Θ₁ Θ₂ M σ.1 σ.2 hgraph (hends 2) hmono

/-- Every finite tilted-cylinder configuration separating the prescribed ends has area at least
the monotone reference area (the proof of Proposition 2.10 [`prop:ising-multiple-surfaces`]).  The cylinder cutoff `M` is
arbitrary.  For a selected component, the cochain certificate represents it by such a
configuration, and its per-cell area is the `isingEnergy` in this statement. -/
theorem isingMultipleSurfaces_minimumArea (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : {σ : Cube → Bool // σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M}) :
    IsMonotoneSurface
        (tetris 0 (tetris 1 (tetris 2 σ.1))) ∧
      TiltedIsing.isingEnergy n (tetris 0 (tetris 1 (tetris 2 σ.1))) =
        sectorArea n Θ₁ Θ₂ ∧
      sectorArea n Θ₁ Θ₂ ≤ TiltedIsing.isingEnergy n σ.1 := by
  let φ := tetris 0 (tetris 1 (tetris 2 σ.1))
  have hsorted := successive_images_periodic n Θ₁ Θ₂ M σ.1 σ.2
  rcases hsorted with
    ⟨_, _, hφmem, _, _, hmono, hE2, hE1, hE0⟩
  have hφ : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    simpa [φ] using hφmem.1
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M φ hφ
  have hgraph : IsGraphConfiguration φ := by
    have hgraphT := tetris_vertical_graph φ (hends 2)
    have hfix := tetris_eq_self_of_antitone 2 φ (hends 2) hmono.2.2
    rw [hfix] at hgraphT
    exact hgraphT
  have hareaBonds := areaBonds_ncard_eq_sectorArea n Θ₁ Θ₂ M φ hφ hgraph
    (hends 2) hmono
  have harea : TiltedIsing.isingEnergy n φ = sectorArea n Θ₁ Θ₂ := by
    rw [isingEnergy_eq_areaBonds]
    exact hareaBonds
  have henergy : TiltedIsing.isingEnergy n φ ≤ TiltedIsing.isingEnergy n σ.1 :=
    le_trans hE0 (le_trans hE1 hE2)
  exact ⟨hmono, by simpa [φ] using harea,
    by rw [← harea]; exact henergy⟩

end TiltedIsing.Impl.Ising

end
