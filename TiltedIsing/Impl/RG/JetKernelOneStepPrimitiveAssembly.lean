-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import Mathlib.Tactic

/-! # The primitive norm record for concrete masked coefficients
 Only the individual input mass and the primitive
pairing's Gram and spatial row bounds enter this construction. The
weight gluing and exact history-row identity are proved internally.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Primitive norm data for actual masked carrier coefficients. The
area factors are exact: each input and the output carries `s⁻²` and
each selected line carries `s²`. `hinput` concerns a single original
input, never a contracted kernel or a positive complete spatial sum. -/
@[expose] noncomputable def jetKernelOneStepPrimitiveData
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (f e : Fin (r + 1) → ℕ) (mass : Fin (r + 1) → ℝ)
    (hlen : ∀ i, (a.words i).length = f i)
    (heven : ∀ i, Even (a.words i).length)
    (hret : n = ∑ i, e i)
    (hcap : ∀ i, Nat.card {j : Fin q ⊕ Fin q //
      Sum.elim a.blackVertex a.whiteVertex j = i} = f i - e i)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ s lam : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hgs : ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ lam / s ^ 2)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (pin : Fin n) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (hinputs : ∀ i, Summable (fun y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0} =>
      ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
        ‖jetKernelOneStepMaskedInput a mask K i
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖))
    (hinput : ∀ i, (∑' y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0},
      ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)) *
        ‖jetKernelOneStepMaskedInput a mask K i
          (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ (f i).factorial * mass i) :
    JetKernelOneStepNormData JetLeg (ℤ × ℤ) H f e mass lam where
  q := q
  n := n
  retained_degree := hret
  datum := a
  lengths := hlen
  even := heven
  capacity := hcap
  covariance := g
  left := A
  right := B
  gram := hg
  left_bound := hA
  right_bound := hB
  kernel := jetKernelOneStepMaskedInput a mask K
  translate i α x t := by
    rw [jetKernelOneStepMaskedInput_translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  weight := fun _ x => (s ^ 2)⁻¹ * jetPositionWeight κ s x
  weight_nonneg _ _ := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le
  pin := pin
  root := root
  pivot := pivot
  pin_eq := hpin
  childWeight := fun _ y => (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)
  childWeight_nonneg _ _ := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le
  input_summable := hinputs
  input_bound := hinput
  row := jetKernelOneStepParentRow a g κ s root pivot
  row_nonneg _ _ _ _ := mul_nonneg (sq_nonneg s) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  row_summable h y i :=
    (jetKernelOneStepParentRow_summable a g ht κ s _ hgs hgl root pivot h y i).1
  row_bound h y i := by
    apply (jetKernelOneStepParentRow_summable a g ht κ s _ hgs hgl root pivot h y i).2.trans_eq
    field_simp
  lineWeight h y x := jetKernelOneStepHistoryLineWeight a κ s h
    ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot).symm (y,x)).val
  weight_gluing := jetKernelOneStep_scaled_weight_gluing a κ s hκ hs root pivot
  row_identity h y x := by
    have hh := jetKernelOneStep_parent_rows_product a g ht κ s root pivot h y x
    dsimp only at hh ⊢
    convert hh using 1 <;> congr 1
    ext v
    simp

end TiltedIsing.Impl.RG
