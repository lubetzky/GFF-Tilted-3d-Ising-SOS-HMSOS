-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedWeights
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledQuadraticSingleton
import TiltedIsing.Impl.RG.FirstTreesActualChoices
import Mathlib.Tactic

/-! # Contraction and carry in the sampled singleton -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The retained coefficient of the singleton after summing only choices
that contract at least one field. The scalar is already excluded by the
signed retained row. -/
@[expose] noncomputable def witnessEndpointSampledSingletonContraction
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (i : FiniteVolumeBBFSiteWordIndex Γ n) : ℂ :=
  ∑ a : Σ u : Fin 1 → FiniteVolumeBBFSiteWordIndex Γ d,
      (j : Fin 1) → Finset (Fin ((u j).1.val + 2)),
    if a.2 0 = Finset.univ then 0 else
      (witnessEndpointSampledRetainedRow Γ C b w (n := n) c mark 0 t a).elim 0
        (fun (j, z) => if j = i then z else 0)

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Before any estimate of the singleton mass,
separate its signed full-retention choices from its signed nonempty
fast contractions. The equality uses the same torus chart, input,
twist and normalization on both summands. -/
theorem witnessEndpoint_sampledSingletonCoefficients_split
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (i : FiniteVolumeBBFSiteWordIndex Γ n) :
    witnessEndpointSampledRetainedCoefficients Γ C b w (r := 0) c mark t i =
      (∑ a : Σ u : Fin 1 → FiniteVolumeBBFSiteWordIndex Γ d,
          (j : Fin 1) → Finset (Fin ((u j).1.val + 2)),
        if a.2 0 = Finset.univ then
          (witnessEndpointSampledRetainedRow Γ C b w (n := n) c mark 0 t a).elim 0
            (fun (j, z) => if j = i then z else 0) else 0) +
      witnessEndpointSampledSingletonContraction Γ C b w c mark t i := by
  let Row := Σ u : Fin 1 → FiniteVolumeBBFSiteWordIndex Γ d,
    (j : Fin 1) → Finset (Fin ((u j).1.val + 2))
  let read (r : Fin 1) (a : Row) :=
    (witnessEndpointSampledRetainedRow Γ C b w (n := n) c mark r t a).elim 0
      (fun (j, z) => if j = i then z else 0)
  change ((1 : ℕ).factorial : ℂ)⁻¹ * (∑ r : Fin 1, ∑ a, read r a) =
    (∑ a : Row, if a.2 0 = Finset.univ then read 0 a else 0) +
      (∑ a : Row, if a.2 0 = Finset.univ then 0 else read 0 a)
  rw [Fin.sum_univ_one, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a.2 0 = Finset.univ <;> simp only [ha, ite_true, ite_false, add_zero, zero_add]

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The retained part of the singleton
contraction vanishes for an arbitrary marked coefficient supported in
degree two. The conclusion holds coefficientwise at every twist. -/
theorem witnessEndpoint_sampledSingletonContraction_eq_zero_of_quadratic
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (hdegree : ∀ u, mark u ≠ 0 → u.1.val + 2 = 2)
    (i : FiniteVolumeBBFSiteWordIndex Γ n) :
    witnessEndpointSampledSingletonContraction Γ C b w c mark t i = 0 := by
  unfold witnessEndpointSampledSingletonContraction
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : a.2 0 = Finset.univ
  · rw [ite_eq_left ha]
  rw [ite_eq_right ha]
  by_cases hm : mark (a.1 0) = 0
  · unfold witnessEndpointSampledRetainedRow
    dsimp only
    have hweight : (∏ j : Fin (0 + 1), if j = 0 then mark (a.1 j) else c (a.1 j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 0) (by rw [ite_eq_left rfl, hm])
    simp only [hweight, zero_mul]
    split
    · split
      · rfl
      · split
        · simp
        · rfl
    · rfl
  · rw [witnessEndpoint_sampledQuadraticSingleton_retained_eq_none Γ C b w c mark t a
      (hdegree _ hm) ha]
    rfl

end TiltedIsing.Impl.Transfer
