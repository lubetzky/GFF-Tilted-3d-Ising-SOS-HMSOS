-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
public import TiltedIsing.Impl.RG.JetKernelLowEquivalence
public import TiltedIsing.Impl.RG.DiracParityWickGraphs
import TiltedIsing.Impl.RG.RenormalizedTreeExternalCost
import Mathlib.Tactic

/-!
# Signed Wick expansion and the full-form Fubini identity

A signed Wick permutation acts on complete
occurrences. In slicing a marked vertex the input factorial is restored
when its position and jet-label sums are recognized as a low form.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The selected output coefficient is the signed connected matching sum.
The occurrence sign and permutation signs come from the actual Berezin
cumulant, with the original ordered external wedge. -/
theorem jetKernelOneStep_cumulant_eq_wick_graph_sum
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C =
      a.wickSign * ∑ σ : Equiv.Perm (Fin q),
        if (diracWickContractionGraph a.blackVertex a.whiteVertex σ).reachableSetoid = ⊤ then
          gaussianMomentCoefficient C σ else 0 := by
  unfold renormalizedVertexCumulant
  rw [a.physical_cumulant id id (renormalizedExternalVectors n) C heven]
  rw [Matrix.submatrix_id_id, diracReplicaConnectedMoment_wick_graph_sum,
    renormalizedExternalVectors_monomial]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]
  all_goals rfl

/-- Fubini for the full input form of a slice, with a signed coefficient
depending on the outer variable. The summability assumption is joint in
both vertex positions and the full derivative-label word. The input
sum on the right is the factorial-normalized form. -/
theorem jetKernelOneStep_fullForm_slice_fubini
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {R : ℝ} (n : ℕ)
    {Z : Type*} (c : Z → ℂ) (φ : Z → JetLowFamily R (n + 2))
    (h : Summable (fun v : Z × ((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)) =>
      ‖c v.1 * (K.value (n + 2) v.2.1 v.2.2 *
        ∏ i, (φ v.1).jetValue i (v.2.1 i) (v.2.2 i))‖)) :
    (∑' v : Z × ((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)),
      c v.1 * (K.value (n + 2) v.2.1 v.2.2 *
        ∏ i, (φ v.1).jetValue i (v.2.1 i) (v.2.2 i))) =
      (Nat.factorial (n + 2) : ℂ) * ∑' z, c z * K.lowForm n (φ z) := by
  let F := fun (z : Z) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) =>
    c z * (K.value (n + 2) a x * ∏ i, (φ z).jetValue i (a i) (x i))
  have hh : Summable (fun v : Z × ((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)) =>
      F v.1 v.2.1 v.2.2) := h.of_norm
  change (∑' v : Z × ((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)),
    F v.1 v.2.1 v.2.2) = _
  rw [hh.tsum_prod, ← tsum_mul_left]
  apply tsum_congr
  intro z
  have hz : Summable (fun v : (Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ) =>
      F z v.1 v.2)  := by
    let e := fun v : (Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ) => (z, v)
    have he : Function.Injective e := fun _ _ h => congrArg Prod.snd h
    exact hh.comp_injective he
  rw [hz.tsum_prod, tsum_fintype]
  simp only [F, tsum_mul_left, ← Finset.mul_sum, JetKernel.lowForm]
  have hfac : (Nat.factorial (n + 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (n + 2))
  field_simp

/-- With summable low tests on the sliced input, equivalence of the input
representatives gives exact equality of the displayed signed Wick totals.
The two joint absolute summability conditions allow the same Fubini
interchange on both representatives. -/
theorem jetKernelOneStep_fullForm_slice_congr
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {R : ℝ} (n : ℕ)
    {Z : Type*} (c : Z → ℂ) (φ : Z → JetLowFamily R (n + 2))
    (hKL : K.LowEquivalent R L) (hφ : ∀ z, (φ z).SummableFirst)
    (hK : Summable (fun v : Z × ((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)) =>
      ‖c v.1 * (K.value (n + 2) v.2.1 v.2.2 *
        ∏ i, (φ v.1).jetValue i (v.2.1 i) (v.2.2 i))‖))
    (hL : Summable (fun v : Z × ((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)) =>
      ‖c v.1 * (L.value (n + 2) v.2.1 v.2.2 *
        ∏ i, (φ v.1).jetValue i (v.2.1 i) (v.2.2 i))‖)) :
    (∑' v : Z × ((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)),
      c v.1 * (K.value (n + 2) v.2.1 v.2.2 *
        ∏ i, (φ v.1).jetValue i (v.2.1 i) (v.2.2 i))) =
    (∑' v : Z × ((Fin (n + 2) → JetLeg) × (Fin (n + 2) → ℤ × ℤ)),
      c v.1 * (L.value (n + 2) v.2.1 v.2.2 *
        ∏ i, (φ v.1).jetValue i (v.2.1 i) (v.2.2 i))) := by
  rw [jetKernelOneStep_fullForm_slice_fubini K n c φ hK,
    jetKernelOneStep_fullForm_slice_fubini L n c φ hL]
  congr 1
  exact tsum_congr (fun z => congrArg (c z * ·) (hKL n (φ z) (hφ z)))

end TiltedIsing.Impl.RG
