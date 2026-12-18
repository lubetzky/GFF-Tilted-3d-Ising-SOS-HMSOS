-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelUntrimmedSeries
import Mathlib.Tactic

/-! # One branching vertex with ordered child replacements -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Replace an initial segment of the ordered children of the parent. -/
@[expose] def preparedParentMixedChildren {n : ℕ} {X : Type*}
    (canonical printed : Fin n → X) (m : ℕ) : Fin n → X :=
  fun i => if i.val < m then printed i else canonical i

/-- Evaluate a single changed child at its original slot, with the
preceding replacements already made. -/
@[expose] def preparedParentMarkedChildren {n : ℕ} {X : Type*} [Sub X]
    (canonical printed : Fin n → X) (i : Fin n) : Fin n → X :=
  Function.update (preparedParentMixedChildren canonical printed i.val) i (printed i - canonical i)

private theorem preparedParent_mixedChildren_step {n : ℕ} {X : Type*}
    (canonical printed : Fin n → X) (i : Fin n) :
    Function.update (preparedParentMixedChildren canonical printed i.val) i (printed i) =
      preparedParentMixedChildren canonical printed (i.val + 1) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [preparedParentMixedChildren]
  · have h' : j.val < i.val + 1 ↔ j.val < i.val := by
      have hne : j.val ≠ i.val := fun e => h (Fin.ext e)
      omega
    simp [preparedParentMixedChildren, Function.update_of_ne h, h']

private theorem preparedParent_mixedChildren_telescope {n : ℕ} {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (L : MultilinearMap ℂ (fun _ : Fin n => X) Y)
    (canonical printed : Fin n → X) :
    L printed - L canonical = ∑ i, L (preparedParentMarkedChildren canonical printed i) := by
  classical
  let V := preparedParentMixedChildren canonical printed
  let R (i : ℕ) := L (V i)
  have h (i : Fin n) : L (preparedParentMarkedChildren canonical printed i) =
      R (i.val + 1) - R i.val := by
    unfold preparedParentMarkedChildren
    rw [L.map_update_sub, preparedParent_mixedChildren_step]
    have hi : canonical i = V i.val i := by simp [V, preparedParentMixedChildren]
    rw [hi, Function.update_eq_self]
  have h₀ : V 0 = canonical := by funext i; simp [V, preparedParentMixedChildren]
  have hn : V n = printed := by funext i; simp [V, preparedParentMixedChildren, i.isLt]
  calc
    _ = R n - R 0 := by rw [show R n = L printed from congrArg L hn,
      show R 0 = L canonical from congrArg L h₀]
    _ = ∑ i : Fin n, (R (i.val + 1) - R i.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => R (j + 1) - R j), Finset.sum_range_sub]
    _ = _ := Finset.sum_congr rfl fun i _ => (h i).symm

private theorem preparedParent_mixedBranch_hasSum_of_datumMass {n : ℕ} {D X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℂ X] [NormedSpace ℂ Y]
    [CompleteSpace Y] (F : D → MultilinearMap ℂ (fun _ : Fin n => X) Y)
    (T : (Fin n → X) → ℝ≥0∞) (hT : ∀ v, T v < ⊤)
    (hmass : ∀ v, (∑' d, ENNReal.ofReal ‖F d v‖) ≤ T v)
    (canonical printed : Fin n → X) :
    let H (u : D × Fin n) := F u.1 (preparedParentMarkedChildren canonical printed u.2)
    (∑' u, ENNReal.ofReal ‖H u‖) ≤ ∑ i, T (preparedParentMarkedChildren canonical printed i) ∧
      HasSum H ((∑' d, F d printed) - (∑' d, F d canonical)) := by
  intro H
  have habs : (∑' u, ENNReal.ofReal ‖H u‖) ≤
      ∑ i, T (preparedParentMarkedChildren canonical printed i) := by
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]
    exact Finset.sum_le_sum fun i _ => hmass (preparedParentMarkedChildren canonical printed i)
  have hfinite : (∑ i, T (preparedParentMarkedChildren canonical printed i)) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun i _ => hT (preparedParentMarkedChildren canonical printed i)
  have hsH : Summable H := by
    have hs := ENNReal.summable_toReal (habs.trans_lt hfinite).ne
    exact (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hs :
      Summable fun u => ‖H u‖).of_norm
  have hsend (v : Fin n → X) : Summable (fun d => F d v) := by
    have hs := ENNReal.summable_toReal ((hmass v).trans_lt (hT v)).ne
    exact (by simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hs :
      Summable fun d => ‖F d v‖).of_norm
  have hf (d : D) : HasSum (fun i => H (d, i)) (F d printed - F d canonical) := by
    have hsum : (∑ i, H (d, i)) = F d printed - F d canonical :=
      (preparedParent_mixedChildren_telescope (F d) canonical printed).symm
    exact hsum ▸ hasSum_fintype _
  have he := (hsH.hasSum.prod_fiberwise hf).unique ((hsend printed).hasSum.sub (hsend canonical).hasSum)
  exact ⟨habs, he ▸ hsH.hasSum⟩

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (hκ : 0 ≤ Q.κ) (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)

/-- At an actual normalized canonical branching vertex, the signed
differences of consecutive child replacements are absolutely summable
over the original color datums and the marked slot. The bound uses one
application of the same datum mass for each marked position. -/
theorem preparedParentMixedBranch_hasSum {r : ℕ} (hr : 1 ≤ r)
    (canonical printed : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :
    let F := S.vertexUntrimmedContinuous Q hκ ε ζ hε hζ hreserve hr
    let H (u : JetKernelOneStepColorDatum (r + 1) × Fin (r + 1)) :=
      F u.1 (preparedParentMarkedChildren canonical printed u.2)
    (∑' u, ENNReal.ofReal ‖H u‖) ≤
      ∑ i, ENNReal.ofReal (jetKernelDatumConstant r c₁ cΓ *
        ∏ t, ‖preparedParentMarkedChildren canonical printed i t‖) ∧
      HasSum H ((∑' d, F d printed) - (∑' d, F d canonical)) := by
  intro F H
  let T (v : Fin (r + 1) → JetKernelFiniteInputSpace p Q) :=
    ENNReal.ofReal (jetKernelDatumConstant r c₁ cΓ * ∏ i, ‖v i‖)
  exact preparedParent_mixedBranch_hasSum_of_datumMass
    (fun d => (F d).toMultilinearMap) T (fun _ => ENNReal.ofReal_lt_top)
    (S.vertexUntrimmedContinuous_sum_norm_le Q hκ ε ζ hε hζ hreserve hr) canonical printed

end TiltedIsing.Impl.RG.Packet3
