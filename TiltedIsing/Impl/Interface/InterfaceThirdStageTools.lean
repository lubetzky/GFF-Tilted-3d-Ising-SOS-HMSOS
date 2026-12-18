-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWindowLocalization
public import TiltedIsing.Frozen.Defs.IsBubbleFree

/-! # Two tools for the third-stage localization of window histories

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (the first-exit path of a third-step changed cube) and the
separation of the translates of a bounded planar region under the diagonal period lattice (the
arithmetic of the identification on the lifted window, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).

* `interface_firstExit`: from a `*`-adjacent path of cubes of one sign from a changed cube `c` to a cube
  agreeing with the reference, extract the portion of the path through changed cubes together with
  the first exit cube (pure order-theoretic argument, no geometry).
* `diagonalPeriods_small`: a period of the diagonal lattice with both coordinates of size at most `K`
  is trivial when `2 K < n`.

PROVEN here: both.  They are ingredients of the third-stage statement `InterfaceThirdStageLocalized`,
which this module does not prove.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

theorem interface_firstExit_aux (I S : Cube → Bool) (s : Bool) (x c' : Cube)
    (hr : Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ I b = s) x c')
    (hx : I x ≠ S x) (hagree : I c' = S c') :
    ∃ y e, Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ I b = s ∧ I b ≠ S b) x y ∧
      I y ≠ S y ∧ TiltedIsing.StarAdj y e ∧ I e = s ∧ I e = S e := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hagree hx
  | head hab hbc ih =>
    rename_i a b
    by_cases hb : I b = S b
    · exact ⟨a, b, Relation.ReflTransGen.refl, hx, hab.1, hab.2, hb⟩
    · obtain ⟨y, e, hy, hyc, hye, hes, hed⟩ := ih hb
      exact ⟨y, e, Relation.ReflTransGen.head ⟨hab.1, hab.2, hb⟩ hy, hyc, hye, hes, hed⟩

/-- **First exit of a same-sign path** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). If a `*`-adjacent path of cubes on which `I`
takes the sign of `I c` leads from a changed cube `c` (`I c ≠ S c`) to a cube agreeing with `S`, then
there is a path inside the changed cubes of that sign from `c` to a changed cube `y`, and a `*`-neighbour
`e` of `y` of the same sign which agrees with `S`. -/
theorem interface_firstExit (I S : Cube → Bool) (c : Cube) (hc : I c ≠ S c)
    (hpath : ∃ c', Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ I b = I c) c c' ∧
      I c' = S c') :
    ∃ y e, Relation.ReflTransGen (fun a b => TiltedIsing.StarAdj a b ∧ I b = I c ∧ I b ≠ S b) c y ∧
      I y ≠ S y ∧ TiltedIsing.StarAdj y e ∧ I e = I c ∧ I e = S e := by
  obtain ⟨c', hr, hagree⟩ := hpath
  exact interface_firstExit_aux I S (I c) c c' hr hc hagree

/-- **Distinct translates of a bounded planar region are far apart.** A period of the diagonal lattice
with both coordinates bounded by `K` is zero as soon as `2 K < n`. -/
theorem diagonalPeriods_small (n Θ₁ Θ₂ : ℕ+) (K : ℤ) (hK : 2 * K < ((n : ℕ) : ℤ)) (p : HexCoord)
    (h1 : |(diagonalPeriods n Θ₁ Θ₂ p).1| ≤ K) (h2 : |(diagonalPeriods n Θ₁ Θ₂ p).2| ≤ K) :
    p = 0 := by
  rw [diagonalPeriods_apply] at h1 h2
  dsimp only at h1 h2
  obtain ⟨a, b⟩ := p
  dsimp only at h1 h2 ⊢
  have hn : (0 : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast n.pos
  have hΘ₁ : (0 : ℤ) < ((Θ₁ : ℕ) : ℤ) := by exact_mod_cast Θ₁.pos
  have hΘ₂ : (0 : ℤ) < ((Θ₂ : ℕ) : ℤ) := by exact_mod_cast Θ₂.pos
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) h1
  set N : ℤ := ((n : ℕ) : ℤ)
  set T₁ : ℤ := ((Θ₁ : ℕ) : ℤ)
  set T₂ : ℤ := ((Θ₂ : ℕ) : ℤ)
  have hdiff : |(a - b) * N| ≤ 2 * K := by
    have : (a - b) * N = (a * N + a * T₁ + b * T₂) - (b * N + a * T₁ + b * T₂) := by ring
    rw [this]
    calc _ ≤ |a * N + a * T₁ + b * T₂| + |b * N + a * T₁ + b * T₂| := abs_sub _ _
      _ ≤ K + K := add_le_add h1 h2
      _ = 2 * K := by ring
  have hab : a = b := by
    by_contra hne
    have h1' : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hne)
    have : N ≤ |(a - b) * N| := by
      rw [abs_mul, abs_of_pos hn]
      nlinarith
    omega
  subst hab
  have hX : |a * (N + T₁ + T₂)| ≤ K := by
    have : a * (N + T₁ + T₂) = a * N + a * T₁ + a * T₂ := by ring
    rw [this]; exact h1
  have ha : a = 0 := by
    by_contra hne
    have h1' : 1 ≤ |a| := Int.one_le_abs hne
    have : N + T₁ + T₂ ≤ |a * (N + T₁ + T₂)| := by
      rw [abs_mul, abs_of_pos (by omega : 0 < N + T₁ + T₂)]
      nlinarith
    omega
  rw [ha]
  rfl

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interface_firstExit`, `diagonalPeriods_small`

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (first exit of a same-sign path of a third-step changed cube; `IsBubbleFree` supplies the
path to the slab) and the planar embedding of a ball in the diagonal torus (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  Lean: pure
statements about `I S : Cube → Bool` and the lattice `diagonalPeriods`; no premise beyond the displayed ones.
-/
