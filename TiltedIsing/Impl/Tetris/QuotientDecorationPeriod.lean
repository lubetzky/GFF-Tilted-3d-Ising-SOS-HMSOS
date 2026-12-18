-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientCorrectCountAssembly
import Mathlib.Algebra.Order.Group.OrderIso

@[expose] public section

namespace TiltedIsing.Impl.Tetris

private theorem quotientCornerSquare_add (Q : FiniteTransverseQuotient)
    (v : Square) (p : Q.periods) (i : Fin 4) :
    cornerSquare (v + (p.1 : Square)) i = cornerSquare v i + (p.1 : Square) := by
  fin_cases i <;> simp [cornerSquare, Prod.ext_iff] <;> omega

private theorem quotientCornerEdge_add (Q : FiniteTransverseQuotient)
    (v : Square) (p : Q.periods) (i : Fin 4) :
    cornerEdge (v + (p.1 : Square)) i =
      ((cornerEdge v i).1 + (p.1 : Square), (cornerEdge v i).2 + (p.1 : Square)) := by
  fin_cases i <;> simp [cornerEdge, Prod.ext_iff] <;> omega

private theorem quotientConfig_dotLevels_period (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods) (x : Square) :
    dotLevels σ (x + (p.1 : Square)) =
      (fun z : ℤ => z + Q.heightOffset p) '' dotLevels σ x := by
  ext z
  constructor
  · intro hz
    refine ⟨z - Q.heightOffset p, ?_, ?_⟩
    · change column σ x (z - Q.heightOffset p) ≠
        column σ x (z - Q.heightOffset p + 1)
      have h0 := quotientConfig_column_period Q σ hσ p x (z - Q.heightOffset p)
      have h1 := quotientConfig_column_period Q σ hσ p x (z - Q.heightOffset p + 1)
      have hz0 : z - Q.heightOffset p + Q.heightOffset p = z := by omega
      have hz1 : z - Q.heightOffset p + 1 + Q.heightOffset p = z + 1 := by omega
      change column σ (x + (p.1 : Square)) z ≠
        column σ (x + (p.1 : Square)) (z + 1) at hz
      rw [hz0] at h0
      rw [hz1] at h1
      rw [h0, h1] at hz
      exact hz
    · change z - Q.heightOffset p + Q.heightOffset p = z
      omega
  · rintro ⟨w, hw, rfl⟩
    change column σ (x + (p.1 : Square)) (w + Q.heightOffset p) ≠
      column σ (x + (p.1 : Square)) (w + Q.heightOffset p + 1)
    have h0 := quotientConfig_column_period Q σ hσ p x w
    have h1 := quotientConfig_column_period Q σ hσ p x (w + 1)
    have hlevel : w + Q.heightOffset p + 1 = w + 1 + Q.heightOffset p := by omega
    rw [h0, hlevel, h1]
    simpa [dotLevels] using hw

/-- The four dot and arrow level sets at a corner translate by the common vertical offset of a
physical quotient period (Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDecoratedLetterLevels_period (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods)
    (v : Square) (a : DecoratedLetter) :
    decoratedLetterLevels σ (v + (p.1 : Square)) a =
      (fun z : ℤ => z + Q.heightOffset p) '' decoratedLetterLevels σ v a := by
  cases a with
  | dot i =>
      simpa [decoratedLetterLevels, decoratedCornerSquare,
        quotientCornerSquare_add] using
        quotientConfig_dotLevels_period Q σ hσ p (cornerSquare v i)
  | arrow i backward =>
      have hEdge := quotientCornerEdge_add Q v p i
      cases backward with
      | false =>
          simpa [decoratedLetterLevels, decoratedCornerEdge, hEdge] using
            quotientConfig_arrowLevels_period Q σ hσ p
              (cornerEdge v i).1 (cornerEdge v i).2
      | true =>
          simpa [decoratedLetterLevels, decoratedCornerEdge, hEdge] using
            quotientConfig_arrowLevels_period Q σ hσ p
              (cornerEdge v i).2 (cornerEdge v i).1

private theorem decoratedLetterRanks_mem_period (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (a : DecoratedLetter) (r : ℤ) :
    r ∈ decoratedLetterRanks σ hσ v a ↔
      ∃ z, z ∈ decoratedLetterLevels σ v a ∧ decoratedRank a z = r := by
  simp [decoratedLetterRanks, Finset.mem_image]

/-- A selected rank for each decorated letter is shifted by twice the period offset. -/
theorem quotientDecoratedLetterRanks_period (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ)
    (hpre : AdmissibleOneStep σ) (p : Q.periods) (v : Square) (a : DecoratedLetter) :
    decoratedLetterRanks σ hpre (v + (p.1 : Square)) a =
      (decoratedLetterRanks σ hpre v a).map
        (OrderIso.addRight (2 * Q.heightOffset p)).toEquiv.toEmbedding := by
  classical
  ext r
  constructor
  · intro hr
    rcases (decoratedLetterRanks_mem_period σ hpre (v + (p.1 : Square)) a r).mp hr with
      ⟨z, hz, hrank⟩
    have hlevels := quotientDecoratedLetterLevels_period Q σ hσ p v a
    rw [hlevels] at hz
    simp only [Set.mem_image] at hz
    rcases hz with ⟨w, hw, hzw⟩
    refine Finset.mem_map.mpr ⟨decoratedRank a w, ?_, ?_⟩
    · exact (decoratedLetterRanks_mem_period σ hpre v a _).mpr ⟨w, hw, rfl⟩
    · have hRank : decoratedRank a (w + Q.heightOffset p) =
          decoratedRank a w + 2 * Q.heightOffset p := by
        cases a <;> simp [decoratedRank] <;> ring
      rw [← hzw, hRank] at hrank
      simpa [OrderIso.addRight_apply] using hrank
  · intro hr
    rcases Finset.mem_map.mp hr with ⟨r', hr', heq⟩
    rcases (decoratedLetterRanks_mem_period σ hpre v a r').mp hr' with
      ⟨w, hw, hbaseRank⟩
    have hlevels : w + Q.heightOffset p ∈ decoratedLetterLevels σ
        (v + (p.1 : Square)) a := by
      rw [quotientDecoratedLetterLevels_period Q σ hσ p v a]
      exact Set.mem_image_of_mem _ hw
    refine (decoratedLetterRanks_mem_period σ hpre (v + (p.1 : Square)) a r).mpr
      ⟨w + Q.heightOffset p, hlevels, ?_⟩
    have hRank : decoratedRank a (w + Q.heightOffset p) =
        decoratedRank a w + 2 * Q.heightOffset p := by
      cases a <;> simp [decoratedRank] <;> ring
    calc
      decoratedRank a (w + Q.heightOffset p) =
          decoratedRank a w + 2 * Q.heightOffset p := hRank
      _ = r' + 2 * Q.heightOffset p := by rw [hbaseRank]
      _ = r := by simpa [OrderIso.addRight_apply] using heq

/-- The finite set of all ranks at a corner is translated by the rank offset. -/
theorem quotientDecoratedCornerRanks_period (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ)
    (hpre : AdmissibleOneStep σ) (p : Q.periods) (v : Square) :
    decoratedCornerRanks σ hpre (v + (p.1 : Square)) =
      (decoratedCornerRanks σ hpre v).map
        (OrderIso.addRight (2 * Q.heightOffset p)).toEquiv.toEmbedding := by
  classical
  ext r
  constructor
  · intro hr
    simp only [decoratedCornerRanks, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hr
    obtain ⟨a, ha⟩ := hr
    rw [quotientDecoratedLetterRanks_period Q σ hσ hpre p v a] at ha
    rcases Finset.mem_map.mp ha with ⟨r', hr', heq⟩
    have hold : r' ∈ decoratedCornerRanks σ hpre v := by
      simp only [decoratedCornerRanks, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨a, hr'⟩
    exact Finset.mem_map.mpr ⟨r', hold, heq⟩
  · intro hr
    rcases Finset.mem_map.mp hr with ⟨r', hr', heq⟩
    simp only [decoratedCornerRanks, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hr'
    obtain ⟨a, ha⟩ := hr'
    have hmap : (OrderIso.addRight (2 * Q.heightOffset p)).toEmbedding r' ∈
        decoratedLetterRanks σ hpre (v + (p.1 : Square)) a := by
      rw [quotientDecoratedLetterRanks_period Q σ hσ hpre p v a]
      exact Finset.mem_map.mpr ⟨r', ha, rfl⟩
    have hnew : (OrderIso.addRight (2 * Q.heightOffset p)).toEmbedding r' ∈
        decoratedCornerRanks σ hpre (v + (p.1 : Square)) := by
      simp only [decoratedCornerRanks, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      exact ⟨a, hmap⟩
    have heq' : r' + 2 * Q.heightOffset p = r := by
      simpa using heq
    rw [← heq']
    exact hnew

/-- The block at a translated face-center rank is the same finite set of letters. -/
theorem quotientDecoratedBlockAt_period (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ)
    (hpre : AdmissibleOneStep σ) (p : Q.periods) (v : Square) (r : ℤ) :
    decoratedBlockAt σ hpre (v + (p.1 : Square))
        (r + 2 * Q.heightOffset p) = decoratedBlockAt σ hpre v r := by
  classical
  ext a
  simp only [decoratedBlockAt, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hr
    rw [quotientDecoratedLetterRanks_period Q σ hσ hpre p v a] at hr
    rcases Finset.mem_map.mp hr with ⟨r', hr', heq⟩
    have hshift : r' = r := by
      have heq' : r' + 2 * Q.heightOffset p =
          r + 2 * Q.heightOffset p := by
        simpa [OrderIso.addRight_apply] using heq
      omega
    simpa [hshift] using hr'
  · intro hr
    rw [quotientDecoratedLetterRanks_period Q σ hσ hpre p v a]
    apply Finset.mem_map.mpr
    refine ⟨r, hr, ?_⟩
    rfl

/-- The weak order of letters at a corner is unchanged when both the corner and all face-centers
are shifted by a physical quotient period (Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientDecoratedCornerOrder_period (Q : FiniteTransverseQuotient)
    (σ : Cube → Bool) (hσ : IsQuotientPeriodicConfig Q σ)
    (hpre : AdmissibleOneStep σ) (p : Q.periods) (v : Square) :
    decoratedCornerOrder σ hpre (v + (p.1 : Square)) =
      decoratedCornerOrder σ hpre v := by
  classical
  let f : ℤ ↪ ℤ := (OrderIso.addRight (2 * Q.heightOffset p)).toEquiv.toEmbedding
  have hsort : List.map f ((decoratedCornerRanks σ hpre v).sort (· ≤ ·)) =
      ((decoratedCornerRanks σ hpre v).map f).sort (· ≤ ·) := by
    exact Finset.map_sort f (decoratedCornerRanks σ hpre v) (· ≤ ·) (· ≤ ·)
      (fun a _ b _ => by
      change a ≤ b ↔ a + 2 * Q.heightOffset p ≤ b + 2 * Q.heightOffset p
      omega)
  unfold decoratedCornerOrder
  rw [quotientDecoratedCornerRanks_period Q σ hσ hpre p v, ← hsort]
  simp only [List.map_map]
  congr 1
  funext r
  exact quotientDecoratedBlockAt_period Q σ hσ hpre p v r

end TiltedIsing.Impl.Tetris

end
