-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPureFree
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece

/-! # Exact separation of the ultraviolet derivative defect -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge

/-- At an edge in the source set the pure free part of the signed
connected derivative is exactly the singleton with that edge. Thus
subtracting that one term leaves precisely the tuples used in the
ordinary-input mass (the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingMarkedTorusSum_sub_singleton
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ) (rB rW : ℝ)
    (out : Fin (2*d) → HexVertex) (U : Finset (Fin (2*d)))
    (base : TorusFirstTreesInput T J → ℂ) (e : {f // f ∈ J}) :
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T J)
    let i₀ : I := ⟨0, fun _ => Sum.inr e⟩
    let term := torusFirstTreesMovingMarkedTorusTerm w y fast slow rB rW out U base e.val
    Summable term →
    (∑' i, term i) - term i₀ =
      ∑' i : I, if ∃ j P, i.2 j = Sum.inl P then term i else 0 := by
  intro I i₀ term hsum
  let single (i : I) := if i = i₀ then term i₀ else 0
  let ordinary (i : I) := if ∃ j P, i.2 j = Sum.inl P then term i else 0
  have heq (i : I) : term i = ordinary i + single i := by
    by_cases hi : ∃ j P, i.2 j = Sum.inl P
    · have hne : i ≠ i₀ := by
        intro h
        subst i
        obtain ⟨j, P, hp⟩ := hi
        change Sum.inr e = Sum.inl P at hp
        cases hp
      simp only [ordinary, if_pos hi, single, if_neg hne, add_zero]
    · simp only [ordinary, if_neg hi, zero_add]
      by_cases hz : i = i₀
      · simp [single, hz]
      rw [show single i = 0 by simp [single, hz]]
      obtain ⟨r, p⟩ := i
      cases r with
      | zero =>
        cases hp : p 0 with
        | inl P => exact (hi ⟨0, P, hp⟩).elim
        | inr f =>
          have hconst : p = fun _ => Sum.inr f := by
            funext j
            have hj : j = 0 := by
              apply Fin.ext
              have := j.isLt
              omega
            rw [hj]
            exact hp
          subst p
          have hne : e.val ≠ f.val := by
            intro he
            have : e = f := Subtype.ext he
            subst f
            exact hz rfl
          have hder := torusFirstTrees_movingSingletonFree_deriv w y fast slow rB rW
            (quotientHex (rgPeriodLattice T.basis) ∘ out) f base e.val U
          simp only [hne, if_false] at hder
          simp [term, torusFirstTreesMovingMarkedTorusTerm, hder]
      | succ r =>
        have hder := torusFirstTrees_movingPureFree_deriv_eq_zero w y fast slow rB rW
          (quotientHex (rgPeriodLattice T.basis) ∘ out) p base e.val U hi
        simp [term, torusFirstTreesMovingMarkedTorusTerm, hder]
  have hsingle : Summable single := summable_of_ne_finset_zero (s := {i₀}) fun i hi =>
    if_neg (fun h => hi (Finset.mem_singleton.mpr h))
  have hordinary : Summable ordinary := by
    have h := hsum.sub hsingle
    convert h using 1
    funext i
    rw [heq, add_sub_cancel_right]
  have hsing : (∑' i, single i) = term i₀ := by
    rw [tsum_eq_single i₀ (fun i hi => if_neg hi)]
    simp [single]
  have h : (∑' i, term i) = (∑' i, ordinary i) + (∑' i, single i) := by
    rw [← hordinary.tsum_add hsingle]
    exact tsum_congr heq
  change (∑' i, term i) - term i₀ = ∑' i, ordinary i
  rw [h, hsing, add_sub_cancel_right]

end TiltedIsing.Impl.RG
