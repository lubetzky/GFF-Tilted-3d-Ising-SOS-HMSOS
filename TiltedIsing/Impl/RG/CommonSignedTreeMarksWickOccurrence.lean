-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineFibre

import Mathlib.Tactic

/-! # Isolation of one distinguished covariance occurrence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory Grassmann
open scoped BigOperators

/-- A selected line or ordered residual entry chooses its two original
occurrence slots. -/
@[expose] def wickMarkPair {q l : ℕ} (h : ContractionHistory q l) :
    WickPrimitiveMark l (q - l) → Fin q × Fin q
  | .inl i => (jetKernelOneStepHistoryBlackEmbedding h i, jetKernelOneStepHistoryWhiteEmbedding h i)
  | .inr (i, j) => (contractionResidualBlack h i, contractionResidualWhite h j)

/-- Distinct marks select different ordered slot pairs, including when
their physical coordinates or leg labels coincide. -/
theorem wickMarkPair_injective {q l : ℕ} (h : ContractionHistory q l) :
    Function.Injective (wickMarkPair h) := by
  have hn (i : Fin l) (j : Fin (q - l)) :
      jetKernelOneStepHistoryBlackEmbedding h i ≠ contractionResidualBlack h j :=
    fun eq => contractionResidualBlack_not_mem h j
      (eq ▸ List.get_mem _ (Fin.cast (contractionHistoryBlack_length h).symm i))
  intro u v huv
  rcases u with i | ⟨i, j⟩ <;> rcases v with k | ⟨k, m⟩
  · exact congrArg Sum.inl ((jetKernelOneStepHistoryBlackEmbedding h).injective (congrArg Prod.fst huv))
  · exact (hn i k (congrArg Prod.fst huv)).elim
  · exact (hn k i (congrArg Prod.fst huv).symm).elim
  · exact congrArg Sum.inr (Prod.ext
      ((contractionResidualBlack h).injective (congrArg Prod.fst huv))
      ((contractionResidualWhite h).injective (congrArg Prod.snd huv)))

/-- The integrand keeps the selected line or cofactor separate from
all other choices of a differentiated primitive. -/
@[expose] noncomputable def wickHistoryMarkIntegrand {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (t : h.1.val → ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) : ℂ :=
  wickPrimitiveMarkValue
    (fun i => C (jetKernelOneStepHistoryBlackEmbedding h.2.val i)
      (jetKernelOneStepHistoryWhiteEmbedding h.2.val i))
    (fun i => dC (jetKernelOneStepHistoryBlackEmbedding h.2.val i)
      (jetKernelOneStepHistoryWhiteEmbedding h.2.val i))
    (wickResidualMatrix h.1.val d.blackVertex d.whiteVertex C t h.2.val)
    (wickResidualMatrix h.1.val d.blackVertex d.whiteVertex dC t h.2.val) o

private theorem wickPrimitiveMarkValue_entry_congr {l k : ℕ}
    (g f f' : Fin l → ℂ) (C E E' : Matrix (Fin k) (Fin k) ℂ)
    (o : WickPrimitiveMark l k)
    (he : Sum.elim (fun i => f i = f' i) (fun ij => E ij.1 ij.2 = E' ij.1 ij.2) o) :
    wickPrimitiveMarkValue g f C E o = wickPrimitiveMarkValue g f' C E' o := by
  rcases o with i | ⟨i, j⟩
  · change f i = f' i at he
    simp only [wickPrimitiveMarkValue, he]
  · cases k with
    | zero => exact i.elim0
    | succ k =>
      change E i j = E' i j at he
      simp only [wickPrimitiveMarkValue, jetGramEntryMark, he]

private theorem wickPrimitiveMarkValue_zero_direction {l k : ℕ} (g : Fin l → ℂ)
    (C : Matrix (Fin k) (Fin k) ℂ) (o : WickPrimitiveMark l k) :
    wickPrimitiveMarkValue g (fun _ => 0) C (fun _ _ => 0) o = 0 := by
  rcases o with i | ⟨i, j⟩
  · simp [wickPrimitiveMarkValue]
  · cases k with
    | zero => exact i.elim0
    | succ k => simp [wickPrimitiveMarkValue, jetGramEntryMark]

private theorem wickHistoryMarkIntegrand_entry_congr {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C E E' : Matrix (Fin q) (Fin q) ℂ) (t : h.1.val → ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (he : E (wickMarkPair h.2.val o).1 (wickMarkPair h.2.val o).2 =
      E' (wickMarkPair h.2.val o).1 (wickMarkPair h.2.val o).2) :
    wickHistoryMarkIntegrand d h C E t o = wickHistoryMarkIntegrand d h C E' t o := by
  apply wickPrimitiveMarkValue_entry_congr
  rcases o with i | ⟨i, j⟩
  · exact he
  · simp only [Sum.elim_inr, wickResidualMatrix]
    exact congrArg (_ * ·) he

private theorem wickHistoryMarkIntegrand_zero_direction {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C : Matrix (Fin q) (Fin q) ℂ) (t : h.1.val → ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
    wickHistoryMarkIntegrand d h C (fun _ _ => 0) t o = 0 := by
  have hzero : wickResidualMatrix h.1.val d.blackVertex d.whiteVertex
      (fun _ _ => 0) t h.2.val = fun _ _ => 0 := by
    ext i j
    simp [wickResidualMatrix]
  unfold wickHistoryMarkIntegrand
  rw [hzero]
  exact wickPrimitiveMarkValue_zero_direction _ _ _

/-- Varying a single slot pair in the covariance gives the corresponding
line or cofactor integrand, with every interpolation factor intact. -/
theorem wickHistorySignedMarks_single_pair {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (t : h.1.val → ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      if (i, j) = wickMarkPair h.2.val o then dC i j else 0
    jetWickHistorySignedMarks h.1.val d.blackVertex d.whiteVertex C E t h.2.val =
      wickHistoryMarkIntegrand d h C dC t o := by
  intro E
  unfold jetWickHistorySignedMarks
  rw [← wickPrimitiveMarkValue_sum_eq_signedMarks]
  change (∑ u, wickHistoryMarkIntegrand d h C E t u) = _
  rw [Finset.sum_eq_single o]
  · apply wickHistoryMarkIntegrand_entry_congr
    have hp : ((wickMarkPair h.2.val o).1, (wickMarkPair h.2.val o).2) = wickMarkPair h.2.val o := rfl
    dsimp only [E]
    rw [ite_eq_left hp]
  · intro u _ hne
    have hp : ((wickMarkPair h.2.val u).1, (wickMarkPair h.2.val u).2) ≠ wickMarkPair h.2.val o :=
      fun he => hne (wickMarkPair_injective h.2.val he)
    refine (wickHistoryMarkIntegrand_entry_congr d h C E (fun _ _ => 0) t u ?_).trans
      (wickHistoryMarkIntegrand_zero_direction d h C t u)
    exact ite_eq_right hp
  · simp

/-- The signed coefficient for one occurrence retains the original Wick
and history signs and uses the same interpolation cube. -/
@[expose] noncomputable def wickHistoryMarkedOccurrence {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) : ℂ :=
  (d.wickSign * (contractionHistorySign h.2.val : ℂ)) *
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      wickHistoryMarkIntegrand d h C dC t o

/-- The finite variation of the signed channel at one slot pair is the
signed coefficient of the chosen occurrence. -/
theorem wickHistory_hasDerivAt_markedOccurrence {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      if (i, j) = wickMarkPair h.2.val o then dC i j else 0
    HasDerivAt (fun θ : ℝ => renormalizedVertexBBFChannel d (C + (θ : ℂ) • E)
      h.1.val h.2.val) (wickHistoryMarkedOccurrence d h C dC o) 0 := by
  intro E
  have hd := wickHistory_hasDerivAt_markedChannel d h C E
  have he : wickHistoryMarkedChannel d h C E = wickHistoryMarkedOccurrence d h C dC o := by
    unfold wickHistoryMarkedChannel wickHistoryMarkedOccurrence
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => wickHistorySignedMarks_single_pair d h C dC t o)
  exact he ▸ hd

end TiltedIsing.Impl.RG.Packet3
