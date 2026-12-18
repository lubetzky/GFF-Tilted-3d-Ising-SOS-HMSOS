-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelRelativeMass
public import TiltedIsing.Impl.RG.JetKernelMomentumRepresentative
public import TiltedIsing.Impl.RG.JetKernelSymbol
import Mathlib.Tactic

/-!
# Exterior signs and anchor independence on the conserving carrier

§5.4.1 [`sec:infrared-scales`]. The reciprocal total
momentum is used before re-anchoring the Fourier series. In particular,
Pauli cancellation holds at closed-carrier boundary momenta as well.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The signed quasi-particle momentum of an ordered word. -/
@[expose] noncomputable def jetQuasiMomentum {n : ℕ}
    (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ) : ℝ × ℝ :=
  ∑ i, jetLabelSign (α i) • q i

/-- The Fourier phase on a full position tuple, without fixing a leg. -/
@[expose] noncomputable def jetSymbolPhase {n : ℕ}
    (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
    momentumPairing (q i) (rgIntegerDisplacement (x i))) : ℂ))

/-- The full Fourier phase has its own total-momentum character. -/
theorem jetSymbolPhase_translate {n : ℕ} (α : Fin n → Fin 4)
    (q : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) (z : ℤ × ℤ) :
    jetSymbolPhase α q (fun i => x i + z) =
      jetSymbolPhase α q x * renormalizedLatticeCharacter (jetQuasiMomentum α q) z := by
  have hp (i : Fin n) :
      momentumPairing (q i) (rgIntegerDisplacement (x i + z)) =
        momentumPairing (q i) (rgIntegerDisplacement (x i)) +
          momentumPairing (q i) (rgIntegerDisplacement z) := by
    simp [momentumPairing, sourceMomentumDot, rgIntegerDisplacement, mul_add]
    ring
  have hq : sourceMomentumDot (jetQuasiMomentum α q) (rgIntegerDisplacement z) =
      ∑ i, jetLabelSign (α i) * momentumPairing (q i) (rgIntegerDisplacement z) := by
    simp [jetQuasiMomentum, sourceMomentumDot, momentumPairing,
      Prod.fst_sum, Prod.snd_sum, Finset.sum_mul, Finset.sum_add_distrib, mul_add,
      mul_assoc]
  simp only [jetSymbolPhase, hp, mul_add, Finset.sum_add_distrib,
    Complex.ofReal_add, mul_add, Complex.exp_add, renormalizedLatticeCharacter, hq]
  push_cast
  rfl

/-- A simultaneous occurrence permutation changes no Fourier phase. -/
theorem jetSymbolPhase_permute {n : ℕ} (α : Fin n → Fin 4)
    (q : Fin n → ℝ × ℝ) (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    jetSymbolPhase (α ∘ π) (q ∘ π) (x ∘ π) = jetSymbolPhase α q x := by
  unfold jetSymbolPhase
  congr 2
  exact Equiv.sum_comp π (fun i => (jetLabelSign (α i) *
    momentumPairing (q i) (rgIntegerDisplacement (x i)) : ℂ))

/-- On the conserving carrier the product of kernel and external
phase is translation invariant, even when neither factor is invariant. -/
theorem JetKernel.value_mul_phase_translate {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (a : Fin n → JetLeg)
    (q : Fin n → ℝ × ℝ)
    (hc : InfraredReciprocalMomentum
      (jetWordMomentum p a + jetQuasiMomentum (fun i => (a i).1) q))
    (x : Fin n → ℤ × ℤ) (z : ℤ × ℤ) :
    K.value n a (fun i => x i + z) *
        jetSymbolPhase (fun i => (a i).1) q (fun i => x i + z) =
      K.value n a x * jetSymbolPhase (fun i => (a i).1) q x := by
  rw [K.translate, jetSymbolPhase_translate]
  have hh := renormalizedLatticeCharacter_eq_one_of_reciprocal hc z
  rw [jetLatticeCharacter_momentum_add] at hh
  calc
    _ = (K.value n a x * jetSymbolPhase (fun i => (a i).1) q x) *
        (renormalizedLatticeCharacter (jetWordMomentum p a) z *
          renormalizedLatticeCharacter (jetQuasiMomentum (fun i => (a i).1) q) z) := by ring
    _ = _ := by rw [hh, mul_one]

/-- The quasi-particle total momentum ignores occurrence ordering. -/
theorem jetQuasiMomentum_permute {n : ℕ} (α : Fin n → Fin 4)
    (q : Fin n → ℝ × ℝ) (π : Equiv.Perm (Fin n)) :
    jetQuasiMomentum (α ∘ π) (q ∘ π) = jetQuasiMomentum α q :=
  Equiv.sum_comp π (fun i => jetLabelSign (α i) • q i)

/-- The symbol has the full exterior permutation sign on the reciprocal
carrier. Re-anchoring is an exact bijection of all relative positions. -/
theorem JetKernel.symbol_permute {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ)
    (hc : InfraredReciprocalMomentum
      (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α q))
    (π : Equiv.Perm (Fin (n + 1))) :
    K.symbol n (α ∘ π) (q ∘ π) = (Equiv.Perm.sign π : ℂ) * K.symbol n α q := by
  have hh (m : Fin (n + 1) → JetMultiIndex) (z : RGAnchoredPositionTuple n) :
      K.value (n + 1) (fun i => (α (π i), m (π i))) (jetRelativePermute π z).val *
        jetSymbolPhase (α ∘ π) (q ∘ π) (jetRelativePermute π z).val =
      (Equiv.Perm.sign π : ℂ) *
        (K.value (n + 1) (fun i => (α i, m i)) z.val * jetSymbolPhase α q z.val) := by
    have hcp : InfraredReciprocalMomentum
        (jetWordMomentum p (fun i => (α (π i), m (π i))) +
          jetQuasiMomentum (α ∘ π) (q ∘ π)) := by
      change InfraredReciprocalMomentum
        (jetWordMomentum p ((fun i => (α i, m i)) ∘ π) +
          jetQuasiMomentum (α ∘ π) (q ∘ π))
      rw [jetWordMomentum_comp, jetQuasiMomentum_permute]
      exact hc
    have ht := K.value_mul_phase_translate (n + 1)
      (fun i => (α (π i), m (π i))) (q ∘ π) hcp
        (jetRelativePermute π z).val (z.val (π 0))
    have hx : (fun i => (jetRelativePermute π z).val i + z.val (π 0)) = z.val ∘ π := by
      funext i
      simp [jetRelativePermute]
    rw [hx] at ht
    change K.value (n + 1) ((fun i => (α i, m i)) ∘ π) (z.val ∘ π) *
      jetSymbolPhase (α ∘ π) (q ∘ π) (z.val ∘ π) =
        K.value (n + 1) (fun i => (α (π i), m (π i))) (jetRelativePermute π z).val *
          jetSymbolPhase (α ∘ π) (q ∘ π) (jetRelativePermute π z).val at ht
    rw [K.antisymmetric, jetSymbolPhase_permute] at ht
    rw [← ht]
    ring
  have hm (m : Fin (n + 1) → JetMultiIndex) :
      jetWordMultiplier (α ∘ π) (m ∘ π) (q ∘ π) = jetWordMultiplier α m q :=
    Equiv.prod_comp π (fun i => jetLegMultiplier (α i) (m i) (q i))
  unfold JetKernel.symbol
  rw [← (jetOccurrencePermute (A := JetMultiIndex) π).sum_comp]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  change (∑' z : RGAnchoredPositionTuple n,
    K.value (n + 1) (fun i => (α (π i), m (π i))) z.val *
      jetSymbolPhase (α ∘ π) (q ∘ π) z.val) *
        jetWordMultiplier (α ∘ π) (m ∘ π) (q ∘ π) = _
  rw [hm]
  rw [← (jetRelativePermute π).tsum_eq]
  simp_rw [hh]
  rw [tsum_mul_left]
  change ((Equiv.Perm.sign π : ℂ) * (∑' z : RGAnchoredPositionTuple n,
    K.value (n + 1) (fun i => (α i, m i)) z.val * jetSymbolPhase α q z.val)) *
      jetWordMultiplier α m q = (Equiv.Perm.sign π : ℂ) *
        ((∑' z : RGAnchoredPositionTuple n,
          K.value (n + 1) (fun i => (α i, m i)) z.val * jetSymbolPhase α q z.val) *
            jetWordMultiplier α m q)
  ring

/-- Pauli cancellation for symbols, including coincident external
momenta at the boundary of the low carrier. -/
theorem JetKernel.symbol_eq_zero_of_repeated {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ)
    (hc : InfraredReciprocalMomentum
      (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α q))
    (i j : Fin (n + 1)) (hij : i ≠ j) (ha : α i = α j) (hq : q i = q j) :
    K.symbol n α q = 0 := by
  have hea : α ∘ Equiv.swap i j = α := funext (fun l => Equiv.apply_swap_eq_self ha l)
  have heq : q ∘ Equiv.swap i j = q := funext (fun l => Equiv.apply_swap_eq_self hq l)
  have hh := K.symbol_permute n α q hc (Equiv.swap i j)
  rw [hea, heq, Equiv.Perm.sign_swap hij] at hh
  norm_num at hh
  linear_combination (1 / 2 : ℂ) * hh

/-- Relative position tuples with an arbitrary occurrence fixed at zero. -/
abbrev JetAnchoredPositionTupleAt (n : ℕ) (i : Fin (n + 1)) :=
  {x : Fin (n + 1) → ℤ × ℤ // x i = 0}

/-- Changing the fixed occurrence is a bijection, with no summation
over an extra translation variable. -/
@[expose] def jetAnchorShiftEquiv (n : ℕ) (i : Fin (n + 1)) :
    RGAnchoredPositionTuple n ≃ JetAnchoredPositionTupleAt n i where
  toFun x := ⟨fun j => x.val j - x.val i, sub_self _⟩
  invFun x := ⟨fun j => x.val j - x.val 0, sub_self _⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    simp [x.property]
  right_inv x := by
    apply Subtype.ext
    funext j
    simp [x.property]

/-- The actual Fourier symbol with occurrence i fixed. Its occurrence
ordering and its derivative multipliers are unchanged. -/
@[expose] noncomputable def JetKernel.symbolAt {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (i : Fin (n + 1))
    (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ) : ℂ :=
  ∑ m : Fin (n + 1) → JetMultiIndex,
    (∑' z : JetAnchoredPositionTupleAt n i,
      K.value (n + 1) (fun j => (α j, m j)) z.val * jetSymbolPhase α q z.val) *
        jetWordMultiplier α m q

/-- The anchor-independence clause on the reciprocal carrier.
This compares the actual two relative-coordinate Fourier series,
including all derivative labels. -/
theorem JetKernel.symbolAt_eq_symbol {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (i : Fin (n + 1))
    (α : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (hc : InfraredReciprocalMomentum
      (jetWordMomentum p (fun j => (α j, JetMultiIndex.zero)) + jetQuasiMomentum α q)) :
    K.symbolAt n i α q = K.symbol n α q := by
  unfold symbolAt symbol
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  rw [← (jetAnchorShiftEquiv n i).tsum_eq]
  apply tsum_congr
  intro z
  have hh := K.value_mul_phase_translate (n + 1) (fun j => (α j, m j)) q hc
    z.val (-z.val i)
  change K.value (n + 1) (fun j => (α j, m j))
    (fun j => z.val j + -z.val i) *
      jetSymbolPhase α q (fun j => z.val j + -z.val i) =
        K.value (n + 1) (fun j => (α j, m j)) z.val * jetSymbolPhase α q z.val at hh
  simpa only [jetAnchorShiftEquiv, Equiv.coe_fn_mk, sub_eq_add_neg, jetSymbolPhase] using hh

end TiltedIsing.Impl.RG
