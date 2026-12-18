-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLocalWords
public import TiltedIsing.Impl.RG.JetKernelLowFunctions
import Mathlib.Tactic

/-!
# Symbols of unpinned jet kernels

See §5.4.1 [`sec:infrared-scales`]. The symbol is
the pinned Fourier series of the full kernel, including all jet
multipliers. Evaluation on physical momenta is a restriction of this
function, rather than a pointwise projection in the recursion.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

noncomputable instance : Fintype JetMultiIndex := by
  let F : JetMultiIndex → (Fin 2 → Fin 3) := fun m i =>
    ⟨m.val i, by
      have h := Finset.single_le_sum (fun j _ => Nat.zero_le (m.val j))
        (Finset.mem_univ i)
      have hh := m.property
      omega⟩
  apply Fintype.ofInjective F
  intro a b h
  apply Subtype.ext
  funext i
  exact congrArg Fin.val (congrFun h i)

/-- Coordinates of a physical angular momentum. -/
@[expose] def jetMomentumCoordinate (q : ℝ × ℝ) (a : Fin 2) : ℝ :=
  if a = 0 then q.1 else q.2

/-- The actual signed derivative multiplier on a leg. -/
@[expose] noncomputable def jetLegMultiplier (α : Fin 4) (m : JetMultiIndex)
    (q : ℝ × ℝ) : ℂ :=
  ∏ a, (Complex.I * ((jetLabelSign α * jetMomentumCoordinate q a : ℝ) : ℂ)) ^ m.val a

/-- The undifferentiated leg has multiplier one. -/
@[simp] theorem jetLegMultiplier_zero (α : Fin 4) (q : ℝ × ℝ) :
    jetLegMultiplier α JetMultiIndex.zero q = 1 := by
  simp [jetLegMultiplier, JetMultiIndex.zero]

/-- A white jet carries the negative Fourier phase. -/
theorem jetLegMultiplier_white_unit (w : Fin 2) (a : Fin 2) (q : ℝ × ℝ) :
    jetLegMultiplier (jetWhiteLabel w) (JetMultiIndex.unit a) q =
      -Complex.I * (jetMomentumCoordinate q a : ℂ) := by
  fin_cases w <;> fin_cases a <;>
    simp [jetLegMultiplier, jetWhiteLabel, JetMultiIndex.unit, jetLabelSign,
      jetMomentumCoordinate]

/-- The derivative factor on the whole ordered occurrence word. -/
@[expose] noncomputable def jetWordMultiplier {n : ℕ}
    (α : Fin n → Fin 4) (m : Fin n → JetMultiIndex) (q : Fin n → ℝ × ℝ) : ℂ :=
  ∏ i, jetLegMultiplier (α i) (m i) (q i)

/-- The reduced Fourier symbol with every jet multiplier included. The
position fixed at zero is only the coordinate choice in the Fourier
series, not a change to the kernel representation. -/
@[expose] noncomputable def JetKernel.symbol {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (n : ℕ) (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) : ℂ :=
  ∑ m : Fin (n + 1) → JetMultiIndex,
    (∑' x : RGAnchoredPositionTuple n,
      K.value (n + 1) (fun i => (α i, m i)) x.val *
        Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
          momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ))) *
      jetWordMultiplier α m q

/-- Finite sums act on full kernels. -/
@[expose] noncomputable def JetKernel.finSum {I : Type*} [Fintype I]
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) : JetKernel p where
  value n a x := ∑ i, (K i).value n a x
  antisymmetric n a x π := by simp only [(K _).antisymmetric, Finset.mul_sum]
  support n a h x := by simp only [(K _).support n a h x, Finset.sum_const_zero]
  translate n a x z := by simp only [(K _).translate, Finset.sum_mul]

end TiltedIsing.Impl.RG
