-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
import TiltedIsing.Impl.RG.PropFermionInput
import TiltedIsing.Impl.RG.TorusFatTransformationLocality
import Mathlib.Tactic

/-! # Winding support on bounded-shape honeycomb tori -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A pattern is noncontractible when a lift of a closed support walk
has distinct endpoints. The walk is taken in the induced triangle support,
so it retains the incidence directions even on a short torus with
parallel incidences (Definition 4.3 [`def:rg-admissible`]). -/
def rgTorusPatternNoncontractible {T : RGTorusShape} (P : RGTorusPattern T) : Prop :=
  let proj := quotientHex (rgPeriodLattice T.basis)
  let G := honeycomb.induce {v | proj v ∈ rgTorusPatternSupport P}
  ∃ (u v : {v // proj v ∈ rgTorusPatternSupport P}),
    u ≠ v ∧ proj u = proj v ∧ G.Reachable u v

private theorem coordinateSeparation_adj {u v : HexVertex} (h : honeycomb.Adj u v) :
    coordinateLength (realHex (u.1 - v.1)) ≤ 1 := by
  have forward {x y : HexVertex} (hxy : honeycombForward x y) :
      coordinateLength (realHex (y.1 - x.1)) ≤ 1 := by
    obtain ⟨_, _, i, hi⟩ := hxy
    rw [hi]
    have he : honeycombNeighborCoord x.1 i - x.1 = honeycombOffset i := by
      fin_cases i <;> ext <;> simp [honeycombNeighborCoord, honeycombOffset]
    rw [he]
    fin_cases i <;> norm_num [honeycombOffset, coordinateLength, realHex]
  rcases h with h | h
  · simpa only [coordinateLength, realHex, Prod.fst_sub, Prod.snd_sub, Int.cast_sub,
      abs_sub_comm (v.1.1 : ℝ) (u.1.1 : ℝ), abs_sub_comm (v.1.2 : ℝ) (u.1.2 : ℝ)]
      using forward h
  · exact forward h

private theorem coordinateSeparation_walk (S : Set HexVertex) {u v : S}
    (p : (honeycomb.induce S).Walk u v) :
    coordinateLength (realHex (u.val.1 - v.val.1)) ≤ (p.length : ℝ) := by
  induction p with
  | nil => simp [coordinateLength, realHex]
  | @cons u w v h p ih =>
    have hstep := coordinateSeparation_adj (show honeycomb.Adj u.val w.val from h)
    have htriangle : coordinateLength (realHex (u.val.1 - v.val.1)) ≤
        coordinateLength (realHex (u.val.1 - w.val.1)) +
          coordinateLength (realHex (w.val.1 - v.val.1)) := by
      simp only [coordinateLength, realHex, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
      have h₁ := abs_sub_le (u.val.1.1 : ℝ) (w.val.1.1 : ℝ) (v.val.1.1 : ℝ)
      have h₂ := abs_sub_le (u.val.1.2 : ℝ) (w.val.1.2 : ℝ) (v.val.1.2 : ℝ)
      linarith
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem shortest_projected_loop_length {V W : Type*} [Fintype W]
    (G : SimpleGraph V) (f : V → W)
    (h : ∃ u v, u ≠ v ∧ f u = f v ∧ G.Reachable u v) :
    ∃ (u v : V) (p : G.Walk u v), u ≠ v ∧ f u = f v ∧ p.length ≤ Fintype.card W := by
  classical
  let winding (k : ℕ) := ∃ (u v : V) (p : G.Walk u v),
    u ≠ v ∧ f u = f v ∧ p.length = k
  have hex : ∃ k, winding k := by
    obtain ⟨u, v, hne, heq, ⟨p⟩⟩ := h
    exact ⟨p.length, u, v, p, hne, heq, rfl⟩
  obtain ⟨u, v, p, hne, heq, hlen⟩ := Nat.find_spec hex
  have hmin (a b : V) (q : G.Walk a b) (hne' : a ≠ b) (heq' : f a = f b) :
      p.length ≤ q.length :=
    hlen.trans_le (Nat.find_min' hex ⟨a, b, q, hne', heq', rfl⟩)
  let proj (i : Fin p.length) := f (p.getVert i.val)
  have hlt (i j : Fin p.length) (hij : i.val < j.val) : proj i ≠ proj j := by
    intro hf
    by_cases huv : p.getVert i.val = p.getVert j.val
    · let q := (p.take i.val).append ((p.drop j.val).copy huv.symm rfl)
      have hq := hmin u v q hne heq
      simp [q] at hq
      omega
    · have hq := hmin _ _ ((p.drop i.val).take (j.val - i.val)) (by
        rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hij.le]
        exact huv) (by
        rw [SimpleGraph.Walk.drop_getVert, Nat.add_sub_of_le hij.le]
        exact hf)
      simp at hq
      omega
  have hinj : Function.Injective proj := by
    intro i j hproj
    apply Fin.ext
    exact le_antisymm (le_of_not_gt fun h => hlt j i h hproj.symm)
      (le_of_not_gt fun h => hlt i j h hproj)
  exact ⟨u, v, p, hne, heq, by simpa using Fintype.card_le_of_injective proj hinj⟩

/-- On a torus of bounded shape a noncontractible pattern has at least
`scale/(6*C)` dimers. A shortest winding lift visits each projected
triangle at most once before closing, and a matching has two triangles
per dimer (Definition 4.3 [`def:rg-admissible`]). -/
theorem rgTorusPattern_systole {T : RGTorusShape} (C : ℝ) (hC : 0 < C)
    (hshape : rgTorusShapeNorm T ≤ C) (P : RGTorusPattern T)
    (hwrap : rgTorusPatternNoncontractible P) :
    (1 / (6 * C)) * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) := by
  classical
  let proj := quotientHex (rgPeriodLattice T.basis)
  let S := rgTorusPatternSupport P
  let G := honeycomb.induce {v | proj v ∈ S}
  let f (v : {v // proj v ∈ S}) : S := ⟨proj v, v.property⟩
  obtain ⟨u, v, p, hne, heq, hlen⟩ := shortest_projected_loop_length G f (by
    obtain ⟨u, v, hne, heq, hp⟩ := hwrap
    exact ⟨u, v, hne, Subtype.ext heq, hp⟩)
  obtain ⟨hmem, hcolor⟩ := (quotientHex_eq_iff _ u.val v.val).mp (congrArg Subtype.val heq)
  have hperiod : u.val.1 - v.val.1 ≠ 0 := by
    intro hz
    exact hne (Subtype.ext (Prod.ext (sub_eq_zero.mp hz) hcolor))
  have hsys := rgPeriodDistance_lower_of_shape T C hC hshape _ hmem hperiod
  have hlen' : (p.length : ℝ) ≤ 2 * (rgTorusPatternSize P : ℝ) := by
    have hn : p.length ≤ 2 * rgTorusPatternSize P := by
      simpa only [S, Fintype.card_coe, rgTorusPatternSupport_card] using hlen
    exact_mod_cast hn
  have hlength := coordinateSeparation_walk _ p
  have hdist := (periodDistance_comparison true (realHex (u.val.1 - v.val.1)) 0).2
  rw [sub_zero] at hdist
  rw [one_div, inv_mul_eq_div]
  linarith [show (T.scale : ℝ) / (3*C) = 2 * ((T.scale : ℝ) / (6*C)) by ring]

/-- The common coefficient lift and contractibility both hold below
`min cstar (1/(6*C)) * scale` (Definition 4.3 [`def:rg-admissible`]).
The two thresholds serve separately as the locality and systole bounds. -/
theorem rgTorusPattern_contractible_of_lt_commonThreshold
    {T : RGTorusShape} (C cstar : ℝ) (hC : 0 < C)
    (hshape : rgTorusShapeNorm T ≤ C) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) < min cstar (1/(6*C)) * (T.scale : ℝ)) :
    (rgTorusPatternSize P : ℝ) < cstar * (T.scale : ℝ) ∧
      ¬ rgTorusPatternNoncontractible P := by
  have hs : 0 ≤ (T.scale : ℝ) := by positivity
  exact ⟨hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hs), fun hwrap =>
    ((hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hs)).not_ge)
      (rgTorusPattern_systole C hC hshape P hwrap)⟩

/-! ## Statements

### `rgTorusPattern_systole`

```lean
theorem rgTorusPattern_systole {T : RGTorusShape} (C : ℝ) (hC : 0 < C)
    (hshape : rgTorusShapeNorm T ≤ C) (P : RGTorusPattern T)
    (hwrap : rgTorusPatternNoncontractible P) :
    (1 / (6 * C)) * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ)
```

- Definition 4.3 [`def:rg-admissible`] gives the shape bound `hshape`. The constant depends only on `C`.
- Definition 4.3 [`def:rg-admissible`] uses `hwrap` to distinguish the noncontractible supports. It counts the dimers in `P` at scale `T.scale`.

### `rgTorusPattern_contractible_of_lt_commonThreshold`

```lean
theorem rgTorusPattern_contractible_of_lt_commonThreshold
    {T : RGTorusShape} (C cstar : ℝ) (hC : 0 < C)
    (hshape : rgTorusShapeNorm T ≤ C) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) < min cstar (1/(6*C)) * (T.scale : ℝ)) :
    (rgTorusPatternSize P : ℝ) < cstar * (T.scale : ℝ) ∧
      ¬ rgTorusPatternNoncontractible P
```

- Definition 4.3 [`def:rg-admissible`] gives the coefficient threshold `cstar`.
- Definition 4.3 [`def:rg-admissible`] adds contractibility under the smaller threshold. The two conjuncts give the strict coefficient threshold and absence of winding, respectively.
-/

end TiltedIsing.Impl.RG
