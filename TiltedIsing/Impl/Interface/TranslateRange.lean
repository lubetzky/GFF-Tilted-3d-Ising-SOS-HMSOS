-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Models.Basic
public import TiltedIsing.Impl.PhaseTree.Finiteness
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# Tilted heights and finite connected ranges

The periodic height used in the proof of Proposition 6.19 [`prop:physical-interface-law`], is constant
under the physical periods. The lemmas below isolate its geometric range estimate.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

/-- The periodic tilted height of a cube centre (the proof of Proposition 6.19 [`prop:physical-interface-law`]).
The half-unit offsets agree with the frozen slab predicates. -/
noncomputable def interfaceTiltedHeight (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    (((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)

/-- The frozen lower cutoff expressed using the periodic height. -/
theorem inBottomSlab_iff_interfaceTiltedHeight (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (c : ℤ × ℤ × ℤ) :
    TiltedIsing.InBottomSlab n Θ₁ Θ₂ M c ↔
      interfaceTiltedHeight n Θ₁ Θ₂ c < -(M : ℝ) := by
  unfold TiltedIsing.InBottomSlab interfaceTiltedHeight
  constructor <;> intro h <;> linarith

/-- The frozen upper cutoff expressed using the periodic height. -/
theorem inTopSlab_iff_interfaceTiltedHeight (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (c : ℤ × ℤ × ℤ) :
    TiltedIsing.InTopSlab n Θ₁ Θ₂ M c ↔
      (M : ℝ) < interfaceTiltedHeight n Θ₁ Θ₂ c := by
  unfold TiltedIsing.InTopSlab interfaceTiltedHeight
  constructor <;> intro h <;> linarith

/-- Physical period translations preserve the tilted height. -/
theorem interfaceTiltedHeight_period (n Θ₁ Θ₂ : ℕ+) {c d : ℤ × ℤ × ℤ}
    (h : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ (d - c)) :
    interfaceTiltedHeight n Θ₁ Θ₂ d = interfaceTiltedHeight n Θ₁ Θ₂ c := by
  obtain ⟨a, b, hp⟩ := h
  have hx := congrArg (fun p : ℤ × ℤ × ℤ => p.1) hp
  have hy := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) hp
  have hz := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) hp
  simp only [Prod.fst_sub, Prod.snd_sub] at hx hy hz
  have hxR : (d.1 : ℝ) - c.1 = (a : ℝ) * (n : ℕ) := by exact_mod_cast hx
  have hyR : (d.2.1 : ℝ) - c.2.1 = (b : ℝ) * (n : ℕ) := by exact_mod_cast hy
  have hzR : (d.2.2 : ℝ) - c.2.2 =
      -((a : ℝ) * (Θ₁ : ℕ)) - (b : ℝ) * (Θ₂ : ℕ) := by exact_mod_cast hz
  unfold interfaceTiltedHeight
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  apply (mul_right_cancel₀ hn)
  field_simp
  nlinarith

/-- A walk with bounded height increments has bounded endpoint height difference. -/
theorem walk_height_range {V : Type*} (G : SimpleGraph V) (f : V → ℝ)
    (K : ℝ) (_hK : 0 ≤ K) (hstep : ∀ u v, G.Adj u v → |f u - f v| ≤ K)
    {u v : V} (p : G.Walk u v) : |f u - f v| ≤ K * p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
      calc
        |f u - f w| ≤ |f u - f v| + |f v - f w| := abs_sub_le _ _ _
        _ ≤ K + K * p.length := add_le_add (hstep u v huv) ih
        _ = K * (SimpleGraph.Walk.cons huv p).length := by simp; ring

/-- In a finite connected graph, a local height bound gives a range bound by vertex count.
This is the elementary plaquette-count argument in the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem connected_height_range {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hstep : ∀ u v, G.Adj u v → |f u - f v| ≤ K)
    {u v : V} (hconn : G.Reachable u v) :
    |f u - f v| ≤ K * (Fintype.card V : ℝ) := by
  obtain ⟨p, hp⟩ := hconn.exists_isPath
  exact (walk_height_range G f K hK hstep p).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hp.length_lt.le) hK)

/-- A finite set of height values bounds a chain even if the chain revisits vertices. -/
theorem finite_height_range_of_chain {B : Type*} (r : B → B → Prop)
    (f : B → ℝ) (S : Set ℝ) (hS : S.Finite) (K : ℝ) (hK : 0 ≤ K)
    (hstep : ∀ a b, r a b → f a ∈ S ∧ f b ∈ S ∧ |f a - f b| ≤ K)
    {a b : B} (ha : f a ∈ S) (hab : Relation.ReflTransGen r a b) :
    |f a - f b| ≤ K * (S.ncard : ℝ) := by
  classical
  let : Fintype S := hS.fintype
  let G : SimpleGraph S :=
    { Adj := fun x y => x ≠ y ∧ |(x : ℝ) - y| ≤ K
      symm := ⟨by intro x y h; exact ⟨h.1.symm, by simpa [abs_sub_comm] using h.2⟩⟩
      loopless := ⟨by intro x h; exact h.1 rfl⟩ }
  have hreach : ∃ hb : f b ∈ S, G.Reachable ⟨f a, ha⟩ ⟨f b, hb⟩ := by
    induction hab with
    | refl => exact ⟨ha, .rfl⟩
    | @tail b c hab hbc ih =>
        obtain ⟨hb, hp⟩ := ih
        have hc := (hstep b c hbc).2.1
        refine ⟨hc, hp.trans ?_⟩
        by_cases heq : (⟨f b, hb⟩ : S) = ⟨f c, hc⟩
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨heq, (hstep b c hbc).2.2⟩
  obtain ⟨hb, hp⟩ := hreach
  have h := connected_height_range G (fun x : S => (x : ℝ)) K hK
    (fun _ _ h => h.2) hp
  have hc : Fintype.card S = S.ncard := Set.fintypeCard_eq_ncard S
  rw [hc] at h
  exact h

/-- The increment of the tilted height along a coordinate bond. -/
theorem interfaceTiltedHeight_unit (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    interfaceTiltedHeight n Θ₁ Θ₂ (c + TiltedIsing.unitVec i) =
      interfaceTiltedHeight n Θ₁ Θ₂ c +
        ![((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ), 1] i := by
  fin_cases i <;> simp [interfaceTiltedHeight, TiltedIsing.unitVec] <;> ring

/-- The height increment of a plaquette adjacency is bounded uniformly on bounded slope
ranges (the proof of Proposition 6.19 [`prop:physical-interface-law`]). -/
theorem interfaceTiltedHeight_plaquetteAdj (n Θ₁ Θ₂ : ℕ+)
    {b b' : (ℤ × ℤ × ℤ) × Fin 3} (h : TiltedIsing.PlaquetteAdj b b') :
    |interfaceTiltedHeight n Θ₁ Θ₂ b.1 - interfaceTiltedHeight n Θ₁ Θ₂ b'.1| ≤
      1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := by
  obtain ⟨_, c, i, j, _, hb, hb'⟩ := h
  let K : ℝ := 1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)
  have hinc (k : Fin 3) :
      0 ≤ ![((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ), 1] k ∧
      ![((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ), 1] k ≤ K := by
    have h₁ : 0 ≤ ((Θ₁ : ℕ) : ℝ) / (n : ℕ) := by positivity
    have h₂ : 0 ≤ ((Θ₂ : ℕ) : ℝ) / (n : ℕ) := by positivity
    fin_cases k <;> norm_num only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> dsimp [K] <;> constructor <;> linarith
  have hbound (a : (ℤ × ℤ × ℤ) × Fin 3)
      (ha : a = (c, i) ∨ a = (c, j) ∨
        a = (c + TiltedIsing.unitVec j, i) ∨ a = (c + TiltedIsing.unitVec i, j)) :
      interfaceTiltedHeight n Θ₁ Θ₂ c ≤ interfaceTiltedHeight n Θ₁ Θ₂ a.1 ∧
        interfaceTiltedHeight n Θ₁ Θ₂ a.1 ≤ interfaceTiltedHeight n Θ₁ Θ₂ c + K := by
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, le_add_of_nonneg_right (by dsimp [K]; positivity)⟩
    · exact ⟨le_rfl, le_add_of_nonneg_right (by dsimp [K]; positivity)⟩
    · simp only [interfaceTiltedHeight_unit]
      exact ⟨le_add_of_nonneg_right (hinc j).1, add_le_add_right (hinc j).2 _⟩
    · simp only [interfaceTiltedHeight_unit]
      exact ⟨le_add_of_nonneg_right (hinc i).1, add_le_add_right (hinc i).2 _⟩
  have h₁ := hbound b hb
  have h₂ := hbound b' hb'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end TiltedIsing.Impl.Interface

end
