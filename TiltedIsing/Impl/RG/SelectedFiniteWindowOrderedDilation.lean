-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSelectionDilation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowSelectionDilation
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs

/-! # The signed ordered finite-window coefficient in canonical spatial units -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

private abbrev Selection (r : ℕ) := {i // i ∈ referenceUV_bareSelections r 0 2}

private noncomputable def selectedWords (r : ℕ) (β : Fin 2 → Bool × Bool) :
    Finset (Selection r) :=
  Finset.univ.filter (fun i => referenceUV_bareRetainedWord Fin.elim0 i = β)

private theorem ordered_eq_sum (w : Window) (r : ℕ) (β : Fin 2 → Bool × Bool)
    (a : Slots 2 0) :
    ordered w r Fin.elim0 β a =
      ((r.factorial : ℂ)⁻¹) • ∑ i ∈ selectedWords r β, finiteWindow_orderedQuadraticSelection w r a i := by
  unfold ordered
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_div]
  rfl

private theorem topOrdered_eq_sum (T : ℝ) (hT : 0 < T)
    (v : ReferenceUVSquareTorus T → ℂ) (top : NativeUVC3TopDilation) (M r : ℕ)
    (β : Fin 2 → Bool × Bool) (a : Slots 2 0) :
    nativeUVC3TopOrderedCoefficient (r := r) T hT v top 0 M Fin.elim0 β a =
      ((r.factorial : ℂ)⁻¹) • ∑ i ∈ selectedWords r β, finiteWindow_topQuadraticSelection T hT v top M r a i := by
  unfold nativeUVC3TopOrderedCoefficient
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  rfl

private theorem map_weighted_sum {ι : Type*} (S : Finset ι) (X Y : ι → VM 2 0)
    (e : Pos 2 0 → Pos 2 0) (c : ℂ) (d : ℝ)
    (h : ∀ i ∈ S, (X i).map e = d • Y i) :
    (c • ∑ i ∈ S, X i).map e = d • c • ∑ i ∈ S, Y i := by
  rw [VectorMeasure.map_smul, vmap_sum]
  have hSum := Finset.sum_congr rfl h
  rw [hSum, ← Finset.smul_sum, smul_comm c d]

/-- The scale change of the actual ordered two-field, zero-source coefficient.
The explicit scalar keeps the Haar, potential, and signed covariance powers. -/
theorem finiteWindow_orderedQuadratic_map_smul (w : Window) (r : ℕ)
    (β : Fin 2 → Bool × Bool) (a : Slots 2 0)
    (k : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hT : 1 ≤ (packet7InitialRadius w.D / 2) * w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + k + 1)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius w.D / 2)
    (htop : ∀ n, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) n =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D / 2) * w.L) top M n) :
    let s := packet7InitialRadius w.D / 2
    let T := s * w.L
    let hs := Packet7R1.packet7InitialRadius_half_pos w.D
    let c : ℝ := -(s / (packet7C3Parameters w.D).sqrtDisc)
    let J := (s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r-1)
    (ordered w r Fin.elim0 β a).map (fun x => s • x) =
      (c ^ ((4*r-2)/2) * J) • nativeUVC3TopOrderedCoefficient (r := r) T
        (mul_pos hs w.pos) (nativeUVTorusPotential T s (mul_pos hs w.pos) hs)
        top 0 M Fin.elim0 β a := by
  intro s T hs c J
  let v := nativeUVTorusPotential T s (mul_pos hs w.pos) hs
  let d : ℝ := c ^ ((4*r-2)/2) * J
  have hrow (i : Selection r) :
      (finiteWindow_orderedQuadraticSelection w r a i).map (fun x => s • x) =
        d • finiteWindow_topQuadraticSelection T (mul_pos hs w.pos) v top M r a i :=
    finiteWindow_orderedQuadraticSelection_map_smul w r i a k top M hM hL hT hN hk htop
  rw [ordered_eq_sum, topOrdered_eq_sum]
  exact map_weighted_sum (selectedWords r β) (finiteWindow_orderedQuadraticSelection w r a)
    (finiteWindow_topQuadraticSelection T (mul_pos hs w.pos) v top M r a) (fun x => s • x)
    ((r.factorial : ℂ)⁻¹) d (fun i _ => hrow i)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
