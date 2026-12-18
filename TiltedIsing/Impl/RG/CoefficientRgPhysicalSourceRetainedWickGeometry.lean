-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedAxisGluing
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryRows
import Mathlib.Tactic

/-! # Sampling a retained leg of a marked Wick configuration -/

public section

namespace TiltedIsing.Impl.RG

/-- For a fixed actual Wick configuration, the retained cutoff difference
has an absolutely summable output position bounded by the union weight
of the same child sites. The anchor is the source site in the marked
child. The result uses the true retained slot and keeps the source
coordinate in the output norm (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMarkedChildSites_retainedDifference_sum (D : AdaptedInfraredCutoffData) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ (j : ℕ) {r q n : ℕ}
      (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
      (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
      (root : Fin (r + 1)) (source : ℤ × ℤ) (i : Fin n),
      a.owner (Fin.natAdd (q + q) i) = root →
      let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
      let s := infraredScale D.shell j
      let S := ⋃ v, sourceRGMarkedChildSites a z root source v
      let K (x : ℤ × ℤ) :=
        shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
      let F (x : ℤ × ℤ) :=
        jetPositionWeight κ s (Fin.cons source (Function.update y i x)) *
          ‖K (y i - x) - K (source - x)‖
      Summable F ∧ ∑' x, F x ≤
        Real.exp (κ * Real.sqrt (s * Metric.diam S)) *
          (C * (s * ‖rgIntegerDisplacement (y i - source)‖)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hcutoff⟩ := jetAdaptedExternalCutoff_retainedDifference_sum D
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro κ hκ hκle j r q n a z root source i hi y s S K F
  have hB : Bornology.IsBounded S := by
    apply ((Set.finite_range (fun l => rgIntegerDisplacement (z l).2)).union
      (Set.finite_singleton (rgIntegerDisplacement source))).isBounded.subset
    intro u hu
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hu
    rcases hl with ⟨v, _, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl (Set.mem_range_self v)
    · exact Or.inr rfl
  have hSource : rgIntegerDisplacement source ∈ S :=
    Set.mem_iUnion.mpr ⟨root, Or.inr ⟨rfl, rfl⟩⟩
  have hY (l : Fin n) : rgIntegerDisplacement (y l) ∈ S :=
    Set.mem_iUnion.mpr ⟨a.owner (Fin.natAdd (q + q) l), Or.inl ⟨_, rfl, rfl⟩⟩
  let d := y i - source
  have hd : source + d = y i := by dsimp only [d]; abel
  have hother (l : Fin (n + 1)) (_ : l ≠ i.succ) :
      rgIntegerDisplacement ((Fin.cons source y : Fin (n + 1) → ℤ × ℤ) l) ∈ S :=
    Fin.cases hSource hY l
  have hmark : rgIntegerDisplacement (source + d) ∈ S := by
    rw [hd]
    exact Set.mem_iUnion.mpr ⟨root, Or.inl ⟨Fin.natAdd (q + q) i, hi, rfl⟩⟩
  have h := hcutoff κ hκ hκle j (Fin.cons source y) i.succ source d S hB hSource hmark hother
  have he (x : ℤ × ℤ) :
      Function.update (Fin.cons source y : Fin (n + 1) → ℤ × ℤ) i.succ x =
        Fin.cons source (Function.update y i x : Fin n → ℤ × ℤ) := by
    funext l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [Function.update_of_ne ((Fin.succ_ne_zero i).symm)]
      rfl
    · by_cases hk : k = i
      · subst k
        rw [Function.update_self, Fin.cons_succ, Function.update_self]
      · rw [Function.update_of_ne (fun he => hk (Fin.succ_injective _ he)),
          Fin.cons_succ, Fin.cons_succ, Function.update_of_ne hk]
  dsimp only at h
  simpa only [hd, he, F, K, s, d] using h

/-- The first moment used by the retained sampling row is a function of
the marked relative configuration alone. The source and the marked
retained leg are in the same anchored child (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRetainedDisplacement_eq_markedChild
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (source : ℤ × ℤ) (i : Fin n)
    (hi : a.owner (Fin.natAdd (q + q) i) = root) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, x)).val
    (z (Fin.natAdd (q + q) i)).2 - source =
      (jetKernelOneStepRelativeOccurrence a pivot y (Fin.natAdd (q + q) i)).2 - source := by
  intro z
  have h := congrArg Prod.snd
    (jetKernelOneStepSpatialEquiv_symm_occurrence a root pivot y x (Fin.natAdd (q + q) i))
  have hsite : (z (Fin.natAdd (q + q) i)).2 =
      (jetKernelOneStepRelativeOccurrence a pivot y (Fin.natAdd (q + q) i)).2 := by
    simpa only [z, hi, x.property, add_zero] using h
  rw [hsite]

/-! ## Statement

The configuration consists of the original field occurrences and the actual
source site. The retained slot belongs to the marked child. The chart fixes
the constants before the shell index and every configuration. The bound sums
the sampled site in the source-anchored output weight, with the original child
union diameter and one scaled displacement. This estimates the retained
sampling row before summing signed Wick histories and ordinary endpoints.
-/

end TiltedIsing.Impl.RG
