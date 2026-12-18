-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedWeights
import TiltedIsing.Impl.RG.FirstTreesActualChoices
import Mathlib.Tactic

/-! # Same-vertex contractions of the quadratic marked endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. At order zero in the ordinary interaction,
any nonempty fast contraction of a quadratic marked row contributes
zero to the retained coefficients. An unbalanced contraction drops
out of the cumulant, and a balanced one is extracted into the scalar.
This holds for the signed sampled row at every twist. -/
theorem witnessEndpoint_sampledQuadraticSingleton_retained_eq_none
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (a : Σ u : Fin 1 → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin 1) → Finset (Fin ((u i).1.val + 2)))
    (hdegree : (a.1 0).1.val + 2 = 2) (hfast : a.2 0 ≠ Finset.univ) :
    witnessEndpointSampledRetainedRow Γ C b w (n := n) c mark 0 t a = none := by
  let f (i : Fin 1) := (a.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let coord k := finiteVolumeBBFSiteWordCoordinates Γ _ (a.1 (slot.symm k).1).2 (slot.symm k).2
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let keep := (Finset.univ.sigma a.2).map slot.toEmbedding
  let role := firstTreeChoiceRole (black ∘ coord) keepᶜ
  have hkeep : firstTreeRoleCount role .external = keep.card := by
    rw [firstTreeRoleCount, Fintype.card_subtype]
    congr 1
    ext i
    by_cases hi : i ∈ keep <;> cases hc : black (coord i) <;>
      simp [role, firstTreeChoiceRole, hi, hc]
  have hcard : keep.card = (a.2 0).card := by
    dsimp only [keep]
    simp only [Finset.card_map, Finset.card_sigma, Fin.sum_univ_one]
  have hsmall : firstTreeRoleCount role .external < 2 := by
    have hlt : (a.2 0).card < (a.1 0).1.val + 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_lt_card (ssubset_of_subset_of_ne (Finset.subset_univ _) hfast)
    rw [hkeep, hcard]
    exact hlt.trans_eq hdegree
  have hEven (i : Fin 1) : Even (f i) := by
    rw [Fin.fin_one_eq_zero i]
    change Even ((a.1 0).1.val + 2)
    simp [hdegree]
  unfold witnessEndpointSampledRetainedRow
  dsimp only
  rw [dite_eq_left hEven]
  split
  · rfl
  · rename_i hnonzero
    split
    · rename_i hbal
      have hEvenExt := sampledRetainedExternal_even f role hbal hEven
      obtain ⟨r, hr⟩ := hEvenExt
      have hzero : firstTreeRoleCount role .external = 0 := by omega
      exact False.elim ((not_or.mp hnonzero).1 hzero)
    · rfl

end TiltedIsing.Impl.Transfer
