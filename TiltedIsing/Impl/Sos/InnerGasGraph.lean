-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.HistoryFiber

import TiltedIsing.Impl.Models.Basic
import TiltedIsing.Impl.Tetris.PhaseTreeNodes
import TiltedIsing.Impl.Tetris.QuotientInjectivity

/-!
# The inner SOS fiber consists of SOS graphs

This is the graph-identification step in the proof of Lemma 3.15 [`lem:sos-inner-gas`].  The candidate fiber is taken in the
finite tilted carrier used by the Tetris implementation.
-/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris

private theorem starAdj_vertical_sub (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z - 1) := by
  have hne : (x, y, z) ≠ (x, y, z - 1) := by
    intro h
    have hz : z = z - 1 := by simpa using congrArg (fun c : Cube => c.2.2) h
    omega
  refine ⟨hne, ?_⟩
  change (x - x) ^ 2 + (y - y) ^ 2 + (z - (z - 1)) ^ 2 ≤ 2
  have hz : z - (z - 1) = 1 := by omega
  rw [hz]
  norm_num

private theorem starAdj_vertical_add (x y z : ℤ) :
    TiltedIsing.StarAdj (x, y, z) (x, y, z + 1) := by
  have hne : (x, y, z) ≠ (x, y, z + 1) := by
    intro h
    have hz : z = z + 1 := by simpa using congrArg (fun c : Cube => c.2.2) h
    omega
  refine ⟨hne, ?_⟩
  change (x - x) ^ 2 + (y - y) ^ 2 + (z - (z + 1)) ^ 2 ≤ 2
  have hz : z - (z + 1) = -1 := by omega
  rw [hz]
  norm_num

private theorem occupiedPath_down (σ : Cube → Bool)
    (hmono : AntitoneIn 2 σ) (x y : ℤ) {z₀ z₁ : ℤ}
    (hle : z₀ ≤ z₁) (hstart : σ (x, y, z₁) = true) :
    OccupiedPath σ (x, y, z₁) (x, y, z₀) ∧ σ (x, y, z₀) = true := by
  exact Int.leInductionDown (m := z₁)
    (motive := fun z _ =>
      OccupiedPath σ (x, y, z₁) (x, y, z) ∧ σ (x, y, z) = true)
    ⟨Relation.ReflTransGen.refl, hstart⟩
    (fun z _ ih => by
      have hstep : stepCube (x, y, z - 1) 2 = (x, y, z) := by
        simp [stepCube, setCubeCoord, cubeCoord]
      have hmono' : σ (x, y, z) ≤ σ (x, y, z - 1) := by
        have hh := hmono (x, y, z - 1)
        change σ (stepCube (x, y, z - 1) 2) ≤ σ (x, y, z - 1) at hh
        rw [hstep] at hh
        exact hh
      have hprev : σ (x, y, z - 1) = true := by
        by_cases h : σ (x, y, z - 1) = true
        · exact h
        · have hf : σ (x, y, z - 1) = false := Bool.eq_false_of_not_eq_true h
          have hbad : (true : Bool) ≤ false := by
            simpa [ih.2, hf] using hmono'
          exact False.elim
            ((not_le_of_gt (show (false : Bool) < true by decide)) hbad)
      refine ⟨ih.1.tail ⟨ih.2, hprev, starAdj_vertical_sub x y z⟩, hprev⟩)
    z₀ hle

private theorem vacantPath_up (σ : Cube → Bool)
    (hmono : AntitoneIn 2 σ) (x y : ℤ) {z₀ z₁ : ℤ}
    (hle : z₀ ≤ z₁) (hstart : σ (x, y, z₀) = false) :
    VacantPath σ (x, y, z₀) (x, y, z₁) ∧ σ (x, y, z₁) = false := by
  exact Int.leInduction (m := z₀)
    (motive := fun z _ =>
      VacantPath σ (x, y, z₀) (x, y, z) ∧ σ (x, y, z) = false)
    ⟨Relation.ReflTransGen.refl, hstart⟩
    (fun z _ ih => by
      have hstep : stepCube (x, y, z) 2 = (x, y, z + 1) := by
        simp [stepCube, setCubeCoord, cubeCoord]
      have hmono' : σ (x, y, z + 1) ≤ σ (x, y, z) := by
        have hh := hmono (x, y, z)
        change σ (stepCube (x, y, z) 2) ≤ σ (x, y, z) at hh
        rw [hstep] at hh
        exact hh
      have hnext : σ (x, y, z + 1) = false := by
        by_cases h : σ (x, y, z + 1) = false
        · exact h
        · have ht : σ (x, y, z + 1) = true := Bool.eq_true_of_not_eq_false h
          have hbad : (true : Bool) ≤ false := by
            simpa [ht, ih.2] using hmono'
          exact False.elim
            ((not_le_of_gt (show (false : Bool) < true by decide)) hbad)
      refine ⟨ih.1.tail ⟨ih.2, hnext, starAdj_vertical_add x y z⟩, hnext⟩)
    z₁ hle

private theorem graph_planeNoBubble (σ : Cube → Bool)
    (hends : HasFiberEnds 2 σ) (hmono : AntitoneIn 2 σ) : PlaneNoBubble σ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simpa [HasVerticalEnds, column] using hends (x.1, x.2, 0)
  · intro c hc
    let x : Square := (c.1, c.2.1)
    have hcol : HasEnds (column σ x) := by
      simpa [x, column] using hends (c.1, c.2.1, 0)
    rcases hcol with ⟨⟨L, hL⟩, _⟩
    have hL' : ∀ z < L, σ (c.1, c.2.1, z) = true := by
      simpa [column, fiber, setCubeCoord, cubeCoord] using hL
    let d : Cube := (c.1, c.2.1, min c.2.2 (L - 1))
    have hdl : d.2.2 ≤ c.2.2 := by
      exact min_le_left _ _
    have hdt : d.2.2 < L := by
      change min c.2.2 (L - 1) < L
      exact (min_le_right _ _).trans_lt (by omega)
    have hp := occupiedPath_down σ hmono c.1 c.2.1 hdl hc
    refine ⟨d, hp.1, ?_⟩
    refine ⟨x, L, rfl, rfl, hdt, ?_⟩
    exact hL'
  · intro c hc
    let x : Square := (c.1, c.2.1)
    have hcol : HasEnds (column σ x) := by
      simpa [x, column] using hends (c.1, c.2.1, 0)
    rcases hcol with ⟨_, ⟨R, hR⟩⟩
    have hR' : ∀ z ≥ R, σ (c.1, c.2.1, z) = false := by
      simpa [column, fiber, setCubeCoord, cubeCoord] using hR
    let d : Cube := (c.1, c.2.1, max c.2.2 R)
    have hdu : c.2.2 ≤ d.2.2 := by
      exact le_max_left _ _
    have hdt : R ≤ d.2.2 := by
      exact le_max_right _ _
    have hp := vacantPath_up σ hmono c.1 c.2.1 hdu hc
    refine ⟨d, hp.1, ?_⟩
    refine ⟨x, R, rfl, rfl, hdt, ?_⟩
    exact hR'

/-- A member of the inner inverse fiber has the source binary-column description: its
`x₂` columns have the reference charges and sorted image, it is monotone in `x₃`, and
the tilted period in `x₂` induces the corresponding offset in `x₃`.  The vertical ends
then make it an SOS graph (the proof of Lemma 3.15 [`lem:sos-inner-gas`]). -/
theorem sosInnerGasFiber_column_graph
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M)
    (_hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    (∀ c, fiber 1 H.1 c = sorted (fiber 1 S.1.1 c)) ∧
    (∀ c, charge (fiber 1 S.1.1 c) = charge (fiber 1 H.1 c)) ∧
    AntitoneIn 2 S.1.1 ∧
    (∀ x y z : ℤ,
      S.1.1 (x, y, z + ((Θ₂ : ℕ) : ℤ)) =
        S.1.1 (x, y + ((n : ℕ) : ℤ), z)) ∧
    HasFiberEnds 2 S.1.1 ∧
    IsGraphConfiguration S.1.1 := by
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M S.1.1 S.1.2.1
  have hverticalEnds : HasFiberEnds 2 S.1.1 := hends 2
  have hmono : AntitoneIn 2 S.1.1 := S.1.2.2
  have hgraph : IsGraphConfiguration S.1.1 := by
    intro x z
    let ω := fiber 2 S.1.1 (x.1, x.2, 0)
    have hω : HasEnds ω := hverticalEnds (x.1, x.2, 0)
    have hωanti : Antitone ω := antitone_int_of_succ_le (f := ω) (by
      intro k
      have hk := hmono (x.1, x.2, k)
      simpa [ω, AntitoneIn, stepCube, setCubeCoord, cubeCoord, fiber] using hk)
    have hsorted := sorted_unique ω hω ω hω hωanti rfl
    have hcol : charge ω = TiltedIsing.columnHeight S.1.1 x := by
      simpa [ω] using charge_column_eq_columnHeight S.1.1 x
    have hv := congrFun hsorted z
    simpa [ω, fiber, setCubeCoord, sorted, hcol] using hv
  have himage : tetris 1 S.1.1 = H.1 := S.2
  have hsorted (c : Cube) :
      fiber 1 H.1 c = sorted (fiber 1 S.1.1 c) := by
    calc
      fiber 1 H.1 c = fiber 1 (tetris 1 S.1.1) c := by rw [himage]
      _ = sorted (fiber 1 S.1.1 c) := tetris_fiber_sorted 1 S.1.1 (hends 1) c
  have hchargeEq (c : Cube) :
      charge (fiber 1 S.1.1 c) = charge (fiber 1 H.1 c) := by
    calc
      charge (fiber 1 S.1.1 c) = charge (sorted (fiber 1 S.1.1 c)) :=
        (charge_sorted (fiber 1 S.1.1 c) (hends 1 c)).symm
      _ = charge (fiber 1 H.1 c) := congrArg charge (hsorted c).symm
  have hperiodData := S.1.2.1
  change (∀ c : Cube,
      S.1.1 (c.1 + ((n : ℕ) : ℤ), c.2.1,
        c.2.2 - ((Θ₁ : ℕ) : ℤ)) = S.1.1 c ∧
      S.1.1 (c.1, c.2.1 + ((n : ℕ) : ℤ),
        c.2.2 - ((Θ₂ : ℕ) : ℤ)) = S.1.1 c) ∧ _ ∧ _ at hperiodData
  have hp : ∀ c : Cube,
      S.1.1 (c.1, c.2.1 + ((n : ℕ) : ℤ),
        c.2.2 - ((Θ₂ : ℕ) : ℤ)) = S.1.1 c := by
    intro c
    exact (hperiodData.1 c).2
  refine ⟨?_, ?_, hmono, ?_, hverticalEnds, hgraph⟩
  · intro c
    exact hsorted c
  · intro c
    exact hchargeEq c
  · intro x y z
    simpa using (hp (x, y, z + ((Θ₂ : ℕ) : ℤ))).symm

/-- The SOS graph in the inner fiber is admissible in the sorting direction
(the proof of Lemma 3.15 [`lem:sos-inner-gas`]). Its graph monotonicity gives vertical paths to
the prescribed spin tails; these no-bubble clauses give full
edge-connected one-step admissibility. -/
theorem sosInnerGasFiber_sorting_admissible
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M)
    (_hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    AdmissibleOneStep S.1.1 := by
  rcases sosInnerGasFiber_column_graph n Θ₁ Θ₂ M φ H _hH S with
    ⟨_, _, hmono, _, hends, _⟩
  have hnb : PlaneNoBubble S.1.1 := graph_planeNoBubble S.1.1 hends hmono
  exact (admissibleOneStep_iff_planeNoBubble S.1.1).2
    ⟨hnb, quotientPlaneNoBubble_surfaceConnected S.1.1 hnb⟩

end TiltedIsing.Impl.Sos

end

/-!
## `lem:sos-inner-gas#fiber-as-sos-graph`

The node declaration is

```lean
theorem sosInnerGasFiber_column_graph
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M)
    (_hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    (∀ c, fiber 1 H.1 c = sorted (fiber 1 S.1.1 c)) ∧
    (∀ c, charge (fiber 1 S.1.1 c) = charge (fiber 1 H.1 c)) ∧
    AntitoneIn 2 S.1.1 ∧
    (∀ x y z : ℤ,
      S.1.1 (x, y, z + ((Θ₂ : ℕ) : ℤ)) =
        S.1.1 (x, y + ((n : ℕ) : ℤ), z)) ∧
    HasFiberEnds 2 S.1.1 ∧
    IsGraphConfiguration S.1.1
```

- `H` being HMSOS and `T₁ H = φ` are the binders `H` and `_hH`.
- “For every such H” and the periodic setup are the binders `n Θ₁ Θ₂ M H`; `Θ₂ > 0` follows from `Θ₂ : ℕ+`.
- The inverse fiber condition `T₂ S = H` is the subtype condition in `S : SosInnerFiber ... H`.
- The binary `x₂` columns and their charges are represented by `fiber 1`, the first and second conjuncts.
- The periodic offsets are the fourth conjunct, exactly the shift identity from `tiltedConfigs`.
- Monotonicity in `x₃` is `AntitoneIn 2 S.1.1`.
- The vertical ends and SOS graph conclusion are the last two conjuncts.

Source: the proof of Lemma 3.15 [`lem:sos-inner-gas`]. -/

/-!
## `lem:sos-inner-gas#sorting-admissibility`

The node declaration is

```lean
theorem sosInnerGasFiber_sorting_admissible
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M)
    (_hH : tetris 0 H.1 = φ)
    (S : SosInnerFiber n Θ₁ Θ₂ M H) :
    AdmissibleOneStep S.1.1
```

- The source graph hypothesis is represented by `H : HmsosTorusSurface ...` and `_hH : tetris 0 H.1 = φ`.
- “At each fixed `x₁`” is included by the universal coordinate clauses in `AdmissibleOneStep`.
- The fiber configuration and its tilted periodicity come from `S : SosInnerFiber ... H`, whose candidate lies in `tiltedConfigs`; positive `Θ₂` follows from `Θ₂ : ℕ+`.
- The two spin-tail path clauses are the middle conjuncts of `AdmissibleOneStep`.
- The sorting ends and edge-connected disagreement surface are its first and final conjuncts.

Source: the proof of Lemma 3.15 [`lem:sos-inner-gas`]. -/
