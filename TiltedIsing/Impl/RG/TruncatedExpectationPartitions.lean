-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaPairVariables
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# The partition cancellation in the linked-cluster argument

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] uses the moment–cumulant relation to select connected
forests. Partitions are actual equivalence relations on the vertex set,
ordered by refinement. Möbius inversion on this finite lattice kills every
disconnected graph and keeps every connected graph with coefficient one.
-/

public section

open Classical MvPolynomial
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V R : Type*} [Fintype V] [CommRing R]

/-- The finite carrier of partitions of the vertex set, represented as
equivalence relations (source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
noncomputable instance wickPartitionFintype : Fintype (Setoid V) :=
  Fintype.ofInjective (fun P : Setoid V => {ij : V × V | P ij.1 ij.2}) (by
    intro P Q h
    apply Setoid.ext
    intro i j
    exact Set.ext_iff.mp h (i, j))

noncomputable instance wickPartitionLocallyFiniteOrder : LocallyFiniteOrder (Setoid V) :=
  Fintype.toLocallyFiniteOrder

/-- The moment–cumulant coefficient of a partition, expressed intrinsically
as the Möbius function of the partition lattice. -/
@[expose] noncomputable def wickPartitionCoefficient (P : Setoid V) : R :=
  IncidenceAlgebra.mu R P ⊤

/-- Summing cumulant coefficients over all partitions that do not separate
any connected component leaves precisely the connected-graph indicator. -/
theorem wickPartition_connected_selection (G : SimpleGraph V) :
    (∑ P : Setoid V, if G.reachableSetoid ≤ P then wickPartitionCoefficient P else 0) =
      if G.reachableSetoid = ⊤ then (1 : R) else 0 := by
  classical
  have h := IncidenceAlgebra.sum_Icc_mu_left (𝕜 := R) G.reachableSetoid ⊤
  rw [← h]
  rw [← Finset.sum_filter]
  apply Finset.sum_congr
  · ext P
    simp
  · intro P _
    rfl

variable [LinearOrder V]

/-- Turning off covariance variables between different blocks of a
partition. Within a block the original pair variable is preserved. -/
@[expose] noncomputable def wickPartitionMask (P : Setoid V) :
    MvPolynomial (ForestPair V) R →+* MvPolynomial (ForestPair V) R :=
  eval₂Hom C (fun e => if P e.1.1 e.1.2 then X e else 0)

@[simp] theorem wickPartitionMask_C (P : Setoid V) (c : R) :
    wickPartitionMask P (C c) = C c := by simp [wickPartitionMask]

@[simp] theorem wickPartitionMask_X (P : Setoid V) (e : ForestPair V) :
    wickPartitionMask P (X e : MvPolynomial (ForestPair V) R) =
      if P e.1.1 e.1.2 then X e else 0 := by simp [wickPartitionMask]

/-- The chain rule for replica-block masking. A derivative on a pair
separated by the partition vanishes identically. -/
theorem pderiv_wickPartitionMask (P : Setoid V) (e : ForestPair V)
    (p : MvPolynomial (ForestPair V) R) :
    pderiv e (wickPartitionMask P p) =
      if P e.1.1 e.1.2 then wickPartitionMask P (pderiv e p) else 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; split_ifs <;> simp
  | mul_X p f hp =>
    by_cases he : P e.1.1 e.1.2
    · by_cases hf : P f.1.1 f.1.2
      · by_cases hfe : f = e <;> simp [hp, he, hf, pderiv_X, Pi.single_apply, hfe]
      · have hfe : f ≠ e := by rintro rfl; exact hf he
        simp [hp, he, hf, pderiv_X_of_ne hfe]
    · by_cases hf : P f.1.1 f.1.2
      · have hfe : f ≠ e := by rintro rfl; exact he hf
        simp [hp, he, hf, pderiv_X_of_ne hfe]
      · simp [he, hf]

/-- Replica-partition projection of a moment polynomial. Identifying this
with the source cumulant also requires the even-complete-vertex factorization
of the Gaussian moments; that identification is not a definition here. -/
@[expose] noncomputable def wickConnectedPolynomial (p : MvPolynomial (ForestPair V) R) :
    MvPolynomial (ForestPair V) R :=
  ∑ P : Setoid V, C (wickPartitionCoefficient P) * wickPartitionMask P p

end TiltedIsing.Impl.RG
