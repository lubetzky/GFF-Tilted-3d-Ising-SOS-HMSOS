-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Berezin
import Mathlib.Tactic

/-! # Finite Fubini for a split Berezin integral

The fast generator pairs are the first `m` black and white modes and the slow pairs are the
remaining `k` modes.  The partial integral is defined on the exterior monomial basis, with the
crossing sign required by the fully anticommuting convention.  The resulting Fubini identity
holds for every polynomial, including insertions coupling fast and slow generators
(the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann

@[expose] noncomputable def firstStepPairSplitReindex (m k : ℕ) :
    (Fin m ⊕ Fin k) ⊕ (Fin m ⊕ Fin k) ≃
      (Fin m ⊕ Fin m) ⊕ (Fin k ⊕ Fin k) where
  toFun x := by
    rcases x with x | x
    · rcases x with a | b
      · exact Sum.inl (Sum.inl a)
      · exact Sum.inr (Sum.inl b)
    · rcases x with a | b
      · exact Sum.inl (Sum.inr a)
      · exact Sum.inr (Sum.inr b)
  invFun x := by
    rcases x with x | x
    · rcases x with a | a
      · exact Sum.inl (Sum.inl a)
      · exact Sum.inr (Sum.inl a)
    · rcases x with b | b
      · exact Sum.inl (Sum.inr b)
      · exact Sum.inr (Sum.inr b)
  left_inv x := by
    rcases x with x | x <;> rcases x with a | b <;> rfl
  right_inv x := by
    rcases x with x | x <;> rcases x with a | b <;> rfl

/-- Reindex the black-then-white generator coordinates by color, placing the first `m`
black/white pairs in the fast block and the remaining `k` pairs in the slow block. -/
noncomputable def firstStepSplitGeneratorIndex (m k : ℕ) :
    Fin (2 * (m + k)) ≃ Fin (2 * m) ⊕ Fin (2 * k) := by
  let hdouble : Fin (2 * (m + k)) ≃ Fin ((m + k) + (m + k)) :=
    Equiv.cast (congrArg Fin (by omega : 2 * (m + k) = (m + k) + (m + k)))
  let colorSplit : Fin (m + k) ≃ Fin m ⊕ Fin k := finSumFinEquiv.symm
  let fastJoin : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    finSumFinEquiv.trans
      (Equiv.cast (congrArg Fin (by omega : m + m = 2 * m)))
  let slowJoin : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
    finSumFinEquiv.trans
      (Equiv.cast (congrArg Fin (by omega : k + k = 2 * k)))
  exact hdouble.trans <| finSumFinEquiv.symm.trans <|
    (Equiv.sumCongr colorSplit colorSplit).trans <|
      (firstStepPairSplitReindex m k).trans <|
        Equiv.sumCongr fastJoin slowJoin

/-- The original-coordinate embedding of the fast generator coordinates. -/
noncomputable def firstStepFastGeneratorEmbedding (m k : ℕ) :
    Fin (2 * m) ↪ Fin (2 * (m + k)) where
  toFun i := (firstStepSplitGeneratorIndex m k).symm (Sum.inl i)
  inj' i j h := by
    have hh := congrArg (firstStepSplitGeneratorIndex m k) h
    simpa using hh

/-- The original-coordinate embedding of the slow generator coordinates. -/
noncomputable def firstStepSlowGeneratorEmbedding (m k : ℕ) :
    Fin (2 * k) ↪ Fin (2 * (m + k)) where
  toFun i := (firstStepSplitGeneratorIndex m k).symm (Sum.inr i)
  inj' i j h := by
    have hh := congrArg (firstStepSplitGeneratorIndex m k) h
    simpa using hh

/-- All coordinates occupied by the fast generators. -/
noncomputable def firstStepFastGeneratorCoordinates (m k : ℕ) : Finset (Fin (2 * (m + k))) :=
  Finset.univ.map (firstStepFastGeneratorEmbedding m k)

/-- The slow-coordinate embedding applied to a slow monomial support. -/
noncomputable def firstStepSlowGeneratorCoordinates (m k : ℕ) (s : Finset (Fin (2 * k))) :
    Finset (Fin (2 * (m + k))) :=
  s.map (firstStepSlowGeneratorEmbedding m k)

theorem firstStepFastSlowCoordinates_union (m k : ℕ) :
    firstStepFastGeneratorCoordinates m k ∪
      firstStepSlowGeneratorCoordinates m k Finset.univ = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_union, Finset.mem_univ]
  constructor
  · intro _
    simp
  · intro _
    cases h : firstStepSplitGeneratorIndex m k i with
    | inl a =>
        left
        apply Finset.mem_map.mpr
        refine ⟨a, Finset.mem_univ _, ?_⟩
        change (firstStepSplitGeneratorIndex m k).symm (Sum.inl a) = i
        rw [← h]
        simp
    | inr b =>
        right
        apply Finset.mem_map.mpr
        refine ⟨b, Finset.mem_univ _, ?_⟩
        change (firstStepSplitGeneratorIndex m k).symm (Sum.inr b) = i
        rw [← h]
        simp

/-- The sign from moving selected slow black generators past the complete fast white block. -/
def firstStepBerezinCrossingSign (m k : ℕ) (s : Finset (Fin (2 * k))) : ℂ :=
  (-1 : ℂ) ^ (m * (s.filter fun i => i.val < k).card)

/-- Integrate the first `m` black-white pairs and retain the last `k` pairs.  On a basis
monomial this is zero unless every fast generator occurs; when it does, it removes the fast
top monomial and keeps the signed slow monomial. -/
noncomputable def firstStepFastBerezinPartial (m k : ℕ) :
    Algebra (m + k) →ₗ[ℂ] Algebra k :=
  (monomialBasis (m + k)).constr ℂ fun s =>
    ∑ t : Finset (Fin (2 * k)),
      (if s = firstStepFastGeneratorCoordinates m k ∪
          firstStepSlowGeneratorCoordinates m k t then
        (pairNormalization m * firstStepBerezinCrossingSign m k t) • monomialBasis k t
      else 0)

private theorem firstStepPairNormalization_add (m k : ℕ) :
    pairNormalization (m + k) =
      pairNormalization m * pairNormalization k * (-1 : ℂ) ^ (m * k) := by
  induction k with
  | zero => simp [pairNormalization]
  | succ k ih =>
      rw [show m + (k + 1) = (m + k) + 1 by omega,
        pairNormalization_succ, ih, pairNormalization_succ]
      simp only [Nat.mul_succ, pow_add]
      ring

/-- Finite Berezin Fubini for an arbitrary polynomial insertion.  The inner map is the actual
fast Berezin integral and the outer integral is the ordinary normalized slow Berezin integral;
all fast/slow couplings in `F` are retained. -/
theorem firstStepFastBerezin_fubini {m k : ℕ} (F : Algebra (m + k)) :
    berezin (m + k) F = berezin k (firstStepFastBerezinPartial m k F) := by
  classical
  have hmap : (berezin (m + k)) =
      (berezin k).comp (firstStepFastBerezinPartial m k) := by
    apply (monomialBasis (m + k)).ext
    intro s
    simp only [LinearMap.comp_apply]
    rw [firstStepFastBerezinPartial, Module.Basis.constr_basis]
    change berezin (m + k) (monomialBasis (m + k) s) = _
    simp only [berezin_monomial]
    rw [map_sum]
    have hterms :
        (∑ t : Finset (Fin (2 * k)),
          berezin k
            (if s = firstStepFastGeneratorCoordinates m k ∪
                firstStepSlowGeneratorCoordinates m k t then
              (pairNormalization m * firstStepBerezinCrossingSign m k t) •
                monomialBasis k t
            else 0)) =
          ∑ t : Finset (Fin (2 * k)),
            (if s = firstStepFastGeneratorCoordinates m k ∪
                firstStepSlowGeneratorCoordinates m k t then
              pairNormalization m * firstStepBerezinCrossingSign m k t *
                (if t = Finset.univ then pairNormalization k else 0)
            else 0) := by
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hc : s = firstStepFastGeneratorCoordinates m k ∪
          firstStepSlowGeneratorCoordinates m k t
      · simp [hc, berezin_monomial]
      · simp [hc]
    rw [hterms]
    have hfull := firstStepFastSlowCoordinates_union m k
    have hsign : firstStepBerezinCrossingSign m k Finset.univ =
        (-1 : ℂ) ^ (m * k) := by
      unfold firstStepBerezinCrossingSign
      have hfilt :
          (Finset.univ : Finset (Fin (2 * k))).filter (fun i => i.val < k) =
            Finset.univ.map (Fin.castLEEmb (by omega : k ≤ 2 * k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi
          refine ⟨⟨i.val, hi⟩, ?_⟩
          apply Fin.ext
          rfl
        · rintro ⟨j, hj⟩
          have hval := congrArg Fin.val hj
          rw [← hval]
          exact j.isLt
      rw [hfilt, Finset.card_map]
      simp
    have hsum :
        (∑ t : Finset (Fin (2 * k)),
          (if s = firstStepFastGeneratorCoordinates m k ∪
              firstStepSlowGeneratorCoordinates m k t then
            pairNormalization m * firstStepBerezinCrossingSign m k t *
              (if t = Finset.univ then pairNormalization k else 0)
          else 0)) =
          (if s = Finset.univ then pairNormalization (m + k) else 0) := by
      rw [Finset.sum_eq_single Finset.univ]
      · rw [hfull, hsign]
        rw [firstStepPairNormalization_add]
        by_cases hs : s = Finset.univ
        · simp [hs]
          ring
        · simp [hs]
      · intro t ht hne
        simp [hne]
      · simp
    rw [hsum]
  exact LinearMap.congr_fun hmap F

/-! ## Finite fast/slow Berezin Fubini

```lean
theorem firstStepFastBerezin_fubini {m k : ℕ} (F : Algebra (m + k)) :
    berezin (m + k) F = berezin k (firstStepFastBerezinPartial m k F)
```

- Fast and slow dimensions: `m` fast pairs and `k` slow pairs are the two quantified dimensions.
- Insertion: `F` is arbitrary on the complete joint exterior algebra, so it may couple either
  set of generators.
- Conclusion: the joint unnormalized Berezin integral equals integration over the fast block
  followed by the unnormalized slow Berezin integral, with the anticommuting crossing sign
  included in `firstStepFastBerezinPartial`.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
```
-/

end TiltedIsing.Impl.RG

end
