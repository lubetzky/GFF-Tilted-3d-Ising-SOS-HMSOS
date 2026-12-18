-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildCoefficient
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedReplicaMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchCoefficients
import Mathlib.Tactic

/-! # Joint absolute mass with the signed parent and sampled child points -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem sampledBranch_replica_mass {P : Type*} {I : Type} [Fintype I] [LinearOrder I]
    {m d L : ℕ} (black white : Fin m → I) (retained : Fin (d + 1) → I)
    (fast : Fin m → Fin m → Packet L) (slow : Fin (d + 1) → Packet L)
    (fastOffset : P → Fin m → Fin m → Position) (slowOffset : P → Fin (d + 1) → Position)
    (A : P → (I → Position) → ℂ) (B : P → ℝ) (hB : Summable B)
    (hA : ∀ p x, ‖A p x‖ ≤ B p) :
    let row (p : P) (x : I → Position) :=
      A p x * gaussianReplicaConnectedMoment black white (Matrix.of fun i k =>
        packetAt (fast i k) (fastOffset p i k + x (black i) - x (white k))) *
        ∏ i, packetAt (slow i) (slowOffset p i + x (retained i))
    Summable (fun v : P × (I → Position) => ‖row v.1 v.2‖) := by
  intro row
  let profiles (σ : Equiv.Perm (Fin m)) : Fin m ⊕ Fin (d + 1) → Packet L :=
    Sum.elim (fun i => fast (σ i) i) slow
  let K := ∑ σ : Equiv.Perm (Fin m), ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ *
    ∑' u : (Fin m ⊕ Fin (d + 1)) → Position, ∏ i, ‖packetAt (profiles σ i) (u i)‖
  have hrow (p : P) : Summable (fun x => ‖row p x‖) ∧
      (∑' x, ‖row p x‖) ≤ B p * K :=
    printedPreparedReplicaAnchor_mass_le (I := I) black white retained
      (fastOffset p) (slowOffset p) fast slow (A p) (B := B p) (hA p)
  apply (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
  exact ⟨fun p => (hrow p).1,
    (hB.mul_right K).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      (fun p => (hrow p).2)⟩

private theorem sampledBranch_childProduct_summable {r : ℕ} {P : Fin r → Type*}
    (C : ∀ i, P i → ℂ) (hC : ∀ i, Summable (fun p => ‖C i p‖)) :
    Summable (fun p : ∀ i, P i => ‖∏ i, C i (p i)‖) := by
  let G (i : Fin r) (v : P i) := (‖C i v‖ : ℂ)
  have hG (i : Fin r) : HasSum (G i) (↑(∑' v, ‖C i v‖) : ℂ) :=
    Complex.ofRealCLM.hasSum (hC i).hasSum
  have hS := (hasSum_ordered_product G _ hG).summable.norm
  refine hS.congr fun p => ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, G, abs_of_nonneg (norm_nonneg _), norm_prod]

/-- At a fixed arity, valence vector and choice of checkerboard
cosets, the original point choices, independent sampling sites, and
parent anchor translations are jointly absolutely summable.
The moment remains signed in the row. The connected matching
estimate bounds the anchor sum uniformly over sampled offsets. -/
theorem printedPreparedSampledBranch_replica_summable {r m d L : ℕ}
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (children : Fin r → Unit ⊕ ShellTree j)
    (n : Fin r → ℕ) (start : Fin r → Position) (α : ∀ i, Fin (n i + 1) → Fin 4)
    (black white : Fin m → Fin r) (retained : Fin (d + 1) → Fin r)
    (fast : Fin m → Fin m → Packet L) (slow : Fin (d + 1) → Packet L) :
    let P (i : Fin r) := PrintedPreparedChildSector a j s w z (children i) (n i) ×
      (Position × (Fin (n i) → Position))
    ∀ (fastOffset : (∀ i, P i) → Fin m → Fin m → Position)
      (slowOffset : (∀ i, P i) → Fin (d + 1) → Position)
      (phase : (∀ i, P i) → (Fin r → Position) → ℂ),
      (∀ p x, ‖phase p x‖ ≤ 1) →
      let f (p : ∀ i, P i) := ∏ i,
        printedPreparedChildCoefficientRow D a j s w z (children i) (n i) (start i) (α i) (p i)
      let row (p : ∀ i, P i) (x : Fin r → Position) :=
        (f p * phase p x) *
          gaussianReplicaConnectedMoment black white (Matrix.of fun i k =>
            packetAt (fast i k) (fastOffset p i k + x (black i) - x (white k))) *
          ∏ i, packetAt (slow i) (slowOffset p i + x (retained i))
      Summable (fun v : (∀ i, P i) × (Fin r → Position) => ‖row v.1 v.2‖) ∧
        (∑' p, ∑' x, row p x) = ∑' x, ∑' p, row p x := by
  intro P fastOffset slowOffset phase hphase f row
  let C (i : Fin r) (v : P i) :=
    printedPreparedChildCoefficientRow D a j s w z (children i) (n i) (start i) (α i) v
  have hC (i : Fin r) : Summable (fun v : P i => ‖C i v‖) :=
    (printedPreparedChildCoefficient_summable D a j s hZ hD w z
      (children i) (n i) (start i) (α i)).1
  have hf : Summable (fun p : ∀ i, P i => ‖f p‖) :=
    sampledBranch_childProduct_summable (P := P) C hC
  have hB (p : ∀ i, P i) (x : Fin r → Position) : ‖f p * phase p x‖ ≤ ‖f p‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hphase p x)
  have hs : Summable (fun v : (∀ i, P i) × (Fin r → Position) => ‖row v.1 v.2‖) :=
    sampledBranch_replica_mass (P := ∀ i, P i) (I := Fin r) black white retained
      fast slow fastOffset slowOffset (fun p x => f p * phase p x) (fun p => ‖f p‖) hf hB
  exact ⟨hs, (Summable.tsum_comm (f := row) hs.of_norm).symm⟩

end TiltedIsing.Impl.Reference.GMT17Printed
