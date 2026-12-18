-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialCoefficientData

/-! # Rooted counting on the full merged partial-matching carrier

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The carrier records each actual pattern once. Its chosen
constituent presentations only supply a reversible net-and-matching code.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Set
noncomputable section
open scoped Classical
local instance partialRootedVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Actual rooted partial patterns of size s with the source constituent
geometry. Presentations and references are existentially forgotten. -/
def partialMarkedUnionPatterns (n Θ₁ Θ₂ : ℕ+) (R δ κ d a : ℝ) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  {U : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) //
    U.card = s ∧ Nonempty (PartialMarkedUnionData n Θ₁ Θ₂ R δ κ d a U root)}

/-- Choose a reversible code for the actual output, not for its presentation. -/
def partialMarkedPatternCode {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (W : partialMarkedUnionPatterns n Θ₁ Θ₂ R δ κ d a s root) :
    PartialMarkedCombinedCodes N ⟨N.triangleOwner root,N.triangleOwner_mem root⟩
      (partialMarkedCellBudget l a s) (partialMarkedFineBudget l R δ d a s) (d+a*δ) (6*a*κ) s := by
  rcases W with ⟨U,hs,hp⟩
  subst s
  exact (Classical.choice hp).combinedCode N hl hsys hR hδ hδl hd hdl ha hκ

/-- The decoder forgets the chosen presentation and recovers the original
actual pattern exactly. -/
theorem partialMarkedPatternCode_decode {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (W : partialMarkedUnionPatterns n Θ₁ Θ₂ R δ κ d a s root) :
    partialMarkedCombinedDecode (partialMarkedPatternCode N hl hsys hR hδ hδl hd hdl ha hκ W) = W.val := by
  rcases W with ⟨U,hs,hp⟩
  subst s
  exact (Classical.choice hp).decode_combinedCode N hl hsys hR hδ hδl hd hdl ha hκ

/-- Different merged patterns have different codes, even when their
constituent lists, references and chosen presentations all differ. -/
theorem partialMarkedPatternCode_injective {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) :
    Function.Injective (partialMarkedPatternCode (s := s) (root := root) N hl hsys hR hδ hδl hd hdl ha hκ) := by
  intro W V he
  apply Subtype.ext
  have hh := congrArg partialMarkedCombinedDecode he
  rwa [partialMarkedPatternCode_decode,partialMarkedPatternCode_decode] at hh

/-- Counting through the actual finite code carrier. This is the full
matching and net entropy estimate before the floor budgets are simplified. -/
theorem partialMarkedUnionPatterns_count_of_budgets {n Θ₁ Θ₂ : ℕ+} {l R δ κ d a : ℝ}
    (s : ℕ) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 2 ≤ l)
    (hsys : l ≤ flatTorusSystole n Θ₁ Θ₂) (hR : 64*l ≤ R)
    (hδ : 0 ≤ δ) (hδl : δ*l^2 ≤ 1) (hd : 0 ≤ d) (hdl : d*l^2 ≤ 1)
    (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hκone : 6*a*κ ≤ 1) :
    Finite (partialMarkedUnionPatterns n Θ₁ Θ₂ R δ κ d a s root) ∧
    (Nat.card (partialMarkedUnionPatterns n Θ₁ Θ₂ R δ κ d a s root) : ℝ) ≤
      729 * Real.exp (21003948*(partialMarkedCellBudget l a s : ℝ) +
        128*(partialMarkedFineBudget l R δ d a s : ℝ) +
        72*sixUnionEntropy (6*a*κ)*s + 24*(s : ℝ)/flatTorusSystole n Θ₁ Θ₂ + 6*(d+a*δ)*s) := by
  have hlpos : 0 < l := by linarith
  let q : N.centers := ⟨N.triangleOwner root,N.triangleOwner_mem root⟩
  let M := partialMarkedCellBudget l a s
  let K := partialMarkedFineBudget l R δ d a s
  obtain ⟨hfin,hcount⟩ := partialMarkedCombinedCodes_count N hlpos q M K (d+a*δ) (6*a*κ) s
    (by positivity) hκone
  letI := hfin
  have hinj := partialMarkedPatternCode_injective (s := s) (root := root) N hl hsys hR hδ hδl hd hdl ha hκ
  refine ⟨Finite.of_injective _ hinj,?_⟩
  have hnat := Nat.card_le_card_of_injective _ hinj
  have hnatR : (Nat.card (partialMarkedUnionPatterns n Θ₁ Θ₂ R δ κ d a s root) : ℝ) ≤
      Nat.card (PartialMarkedCombinedCodes N q M K (d+a*δ) (6*a*κ) s) := by exact_mod_cast hnat
  have hs : (Nat.card (N.BudgetedTuples q M K) : ℝ) ≤
      Real.exp (21003948*(M : ℝ)+128*(K : ℝ)) := by
    have hn := Nat.card_le_card_of_injective _ (N.budgetedTupleCode_injective q M K)
    exact (Nat.cast_le.mpr hn).trans (N.animalSupportCodes_exp_bound hlpos q M K)
  calc
    _ ≤ (Nat.card (PartialMarkedCombinedCodes N q M K (d+a*δ) (6*a*κ) s) : ℝ) := hnatR
    _ ≤ Nat.card (N.BudgetedTuples q M K) * 729 *
        Real.exp (72*sixUnionEntropy (6*a*κ)*s + 24*(s : ℝ)/flatTorusSystole n Θ₁ Θ₂ + 6*(d+a*δ)*s) := hcount
    _ ≤ Real.exp (21003948*(M : ℝ)+128*(K : ℝ)) * 729 *
        Real.exp (72*sixUnionEntropy (6*a*κ)*s + 24*(s : ℝ)/flatTorusSystole n Θ₁ Θ₂ + 6*(d+a*δ)*s) := by gcongr
    _ = _ := by simp only [Real.exp_add]; ring

end
end TiltedIsing.Impl.RG

