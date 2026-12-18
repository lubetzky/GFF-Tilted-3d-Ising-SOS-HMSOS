-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityIncidenceBridge
import Mathlib.Tactic

/-! # Bulk limits of actual external Berezin coefficients

The kernel is an anchored sum of actual Gaussian
cumulant coordinates, with prescribed external positions. The box limits
are proved by absolute convergence of the derived connected Wick graphs.
-/

public section
open Classical Filter
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Actual anchored source positions. -/
@[expose] def DiracOccurrencePositions {V : Type*} (root : V) :=
  {x : V → ℤ × ℤ // x root = 0}

/-- The coefficient of an actual external monomial, before spatial
summation. The position indicator keeps the prescribed ordered external
occurrences, rather than summing them away. -/
@[expose] noncomputable def diracOccurrenceCoefficient
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V (q + q + t))
    (χ : Fin (q + q) → Fin 2) (g : Fin 2 → ℤ × ℤ → ℂ)
    (e : Fin t → GeneratorSpace d) (s : Finset (Fin (2 * d)))
    (u : Fin t → ℤ × ℤ) (x : DiracOccurrencePositions root) : ℂ :=
  (if ∀ i, x.val (a.owner (Fin.natAdd (q + q) i)) = u i then 1 else 0) *
    (monomialBasis d).coord s (gaussianCovarianceJointCumulant
      (diracOccurrenceLatticeCovariance a χ g x.val) (a.insertion (gaussianSourceVectors e)))

/-- Absolute convergence is proved for the actual coordinate of the
actual source cumulant, including its external-position constraint. -/
theorem diracOccurrenceCoefficient_summable_norm
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q d t : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V (q + q + t))
    (χ : Fin (q + q) → Fin 2) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (heven : ∀ i, Even (a.words i).length) (e : Fin t → GeneratorSpace d)
    (s : Finset (Fin (2 * d))) (u : Fin t → ℤ × ℤ) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖diracOccurrenceCoefficient root a χ g e s u x‖) := by
  apply (diracBerezinOccurrence_absolute_summability root a χ g hg heven e s).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro x
  unfold diracOccurrenceCoefficient
  split_ifs <;> simp

/-- Bulk coefficient built from the actual Berezin cumulant, not from
a separately specified graph amplitude. -/
@[expose] noncomputable def diracOccurrenceBulkCoefficient
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V (q + q + t))
    (χ : Fin (q + q) → Fin 2) (g : Fin 2 → ℤ × ℤ → ℂ)
    (e : Fin t → GeneratorSpace d) (s : Finset (Fin (2 * d))) (u : Fin t → ℤ × ℤ) : ℂ :=
  ∑' x : DiracOccurrencePositions root, diracOccurrenceCoefficient root a χ g e s u x

/-- The actual reflection-invariant finite-volume cutoff of the anchored
Berezin coefficient. -/
@[expose] noncomputable def diracOccurrenceBoxCutoff
    {V : Type*} [Fintype V] (root : V) (N : ℕ) (x : DiracOccurrencePositions root) : ℂ :=
  if ∀ v, (x.val v).1.natAbs ≤ N ∧ (x.val v).2.natAbs ≤ N then 1 else 0

/-- Removing the spatial box cutoff converges to the actual bulk Berezin
coefficient. All convergence hypotheses are discharged from connected
Wick selection and propagator summability. -/
theorem diracOccurrenceBulkCoefficient_box_limit
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q d t : ℕ}
    (root : V) (a : GaussianOccurrenceFamily V (q + q + t))
    (χ : Fin (q + q) → Fin 2) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (heven : ∀ i, Even (a.words i).length) (e : Fin t → GeneratorSpace d)
    (s : Finset (Fin (2 * d))) (u : Fin t → ℤ × ℤ) :
    Tendsto (fun N : ℕ => ∑' x : DiracOccurrencePositions root,
      diracOccurrenceBoxCutoff root N x * diracOccurrenceCoefficient root a χ g e s u x)
      atTop (nhds (diracOccurrenceBulkCoefficient root a χ g e s u)) := by
  apply tendsto_tsum_of_dominated_convergence
    (diracOccurrenceCoefficient_summable_norm root a χ g hg heven e s u)
  · intro x
    let B := ∑ v, ((x.val v).1.natAbs + (x.val v).2.natAbs)
    have he : ∀ᶠ N : ℕ in atTop, diracOccurrenceBoxCutoff root N x = 1 := by
      filter_upwards [eventually_ge_atTop B] with N hN
      apply if_pos
      intro v
      have hv := Finset.single_le_sum
        (f := fun v => (x.val v).1.natAbs + (x.val v).2.natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      change (x.val v).1.natAbs + (x.val v).2.natAbs ≤ B at hv
      omega
    apply Tendsto.congr' (f₁ := fun _ : ℕ => diracOccurrenceCoefficient root a χ g e s u x)
      (he.mono (fun N hN => by rw [hN, one_mul])) tendsto_const_nhds
  · apply Eventually.of_forall
    intro N x
    unfold diracOccurrenceBoxCutoff
    split_ifs <;> simp

/-- The actual source finite sum of linear shells discharges every
propagator summability requirement of the actual Berezin bulk limit. -/
theorem diracReferenceOccurrence_bulk_limit
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {q d t : ℕ}
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (root : V) (a : GaussianOccurrenceFamily V (q + q + t))
    (χ : Fin (q + q) → Fin 2) (heven : ∀ i, Even (a.words i).length)
    (e : Fin t → GeneratorSpace d) (s : Finset (Fin (2 * d))) (u : Fin t → ℤ × ℤ) :
    let g := diracReferencePropagator D J
    Summable (fun x : DiracOccurrencePositions root => ‖diracOccurrenceCoefficient root a χ g e s u x‖) ∧
    Tendsto (fun N : ℕ => ∑' x : DiracOccurrencePositions root,
      diracOccurrenceBoxCutoff root N x * diracOccurrenceCoefficient root a χ g e s u x)
      atTop (nhds (diracOccurrenceBulkCoefficient root a χ g e s u)) := by
  let g := diracReferencePropagator D J
  have hg := diracParity_finiteShell_absolute_summability D J
  exact ⟨diracOccurrenceCoefficient_summable_norm root a χ g hg heven e s u,
    diracOccurrenceBulkCoefficient_box_limit root a χ g hg heven e s u⟩

end TiltedIsing.Impl.RG
