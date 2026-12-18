-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickAbsolute
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalLocalReality
import TiltedIsing.Impl.RG.JetKernelOneStepMultiplierFactors
import Mathlib.Tactic

/-! # Reality of the signed Wick matching weights, the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]

A label exchange at fixed position leaves the matching graph and the
ordering signs unchanged. The signed complex weight is conjugated
when the vertices and covariance obey the same exchange.
-/

public section
open scoped ComplexConjugate BigOperators
open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Conjugating a fixed signed matching requires only the prescribed
conjugation of its covariance entries and of the input vertex values.
The criterion applies before carrying out any lattice sum. -/
theorem jetWickMatchingTerm_conj_of_labelExchange
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (e : L ≃ L) (σ : Equiv.Perm (Fin q)) (v : Fin (q + q + n) → L × X)
    (hg : ∀ l m : L × X, g (e l.1, l.2) (e m.1, m.2) = conj (g l m))
    (hK : ∀ i α x, K i (e ∘ α) x = conj (K i α x)) :
    jetWickMatchingTerm a g K σ (fun j => (e (v j).1, (v j).2)) =
      conj (jetWickMatchingTerm a g K σ v) := by
  unfold jetWickMatchingTerm jetKernelOneStepInputProduct
  split_ifs with hc
  · simp only [map_mul, map_prod, gaussianMomentCoefficient, map_intCast,
      jetKernelOneStepCovariance]
    simp only [← hg]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact hK i _ _
  · simp

/-- Reflection of a multiplier gives conjugation of all its shell jets. -/
theorem criticalShellMultiplierJets_conj
    (F : Fin 2 → (ℝ × ℝ) → ℂ)
    (hF : ∀ w q, F (criticalFermiExchange w) (-q) = conj (F w q))
    (w : Fin 2) (m m' : JetMultiIndex) (x : ℤ × ℤ) :
    let f := fun v => jetShellInverseDensity 1 (F v)
    jetShellMultiplierJets f m m' (criticalFermiExchange w) x =
      conj (jetShellMultiplierJets f m m' w x) := by
  intro f
  have hf (q : ℂ) : f (criticalFermiExchange w) (-q) = conj (f w q) := by
    simp only [f, jetShellInverseDensity, one_mul, Complex.neg_re, Complex.neg_im,
      map_mul, map_inv₀, Complex.conj_ofReal]
    exact congrArg (fun h : ℂ => (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) * h)
      (hF w (q.re, q.im))
  have hphase (q : ℂ) :
      jetShellPhase (jetBlackLabel (criticalFermiExchange w)) (-q) (jetShellSite x) =
        conj (jetShellPhase (jetBlackLabel w) q (jetShellSite x)) := by
    rw [jetShellPhase, jetShellPhase, ← Complex.exp_conj]
    fin_cases w <;>
      simp [jetBlackLabel, jetLabelSign, inner_neg_left] <;>
      congr 1 <;> ring
  unfold jetShellMultiplierJets
  rw [← integral_conj, ← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with q
  rw [hphase, map_mul, map_mul, hf, jetShell_black_white_derivativeFactor,
    jetShell_black_white_derivativeFactor]
  simp [infraredMomentumPower]

/-- Conjugation of the actual differentiated normalized covariance.
The two Fourier derivative factors transform with the same momentum
reflection as the undifferentiated line. -/
theorem criticalRunningShellJets_conj
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2)
    (Z c z : ℝ) (reference : Bool)
    (m m' : JetMultiIndex) (x : ℤ × ℤ) :
    let F := fun v => jetWickAdaptedRunningMultiplier D j v
      (fun u => 1 + (z : ℂ) * (adaptedInfraredCutoff D j u : ℂ)) Z c reference
    let f := fun v => jetShellInverseDensity 1 (F v)
    jetShellMultiplierJets f m m' (criticalFermiExchange w) x =
      conj (jetShellMultiplierJets f m m' w x) := by
  exact criticalShellMultiplierJets_conj _
    (fun v q => criticalRunningMultiplier_reflect D j v Z c z reference q) w m m' x

/-- The Berezin cumulant conjugates entrywise, including its common
exterior sign and the complete connected matching restriction. -/
theorem renormalizedVertexCumulant_conj
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a (fun i j => conj (C i j)) =
      conj (renormalizedVertexCumulant a C) := by
  have hs : conj a.wickSign = a.wickSign := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε]
    exact map_intCast _ _
  let B : Matrix (Fin q) (Fin q) ℂ := fun i j => conj (C i j)
  change renormalizedVertexCumulant a B = _
  rw [jetKernelOneStep_cumulant_eq_wick_graph_sum a heven B,
    jetKernelOneStep_cumulant_eq_wick_graph_sum a heven C, map_mul, map_sum, hs]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp [gaussianMomentCoefficient, map_prod, B]

/-- Conjugation descends through the lattice sum for an entire
selected contraction. The internal labels are reindexed
bijectively while every position stays fixed. -/
theorem jetKernelOneStepContraction_conj_of_labelExchange
    {L X : Type*} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (e : L ≃ L)
    (hg : ∀ l m : L × X, g (e l.1, l.2) (e m.1, m.2) = conj (g l m))
    (hK : ∀ i α x, K i (e ∘ α) x = conj (K i α x))
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a g K (e ∘ α) x =
      conj (jetKernelOneStepContraction a g K α x) := by
  let e' := Equiv.prodCongr e (Equiv.refl X)
  let E : (Fin (q + q) → L × X) ≃ (Fin (q + q) → L × X) :=
    Equiv.piCongrRight (fun _ => e')
  unfold jetKernelOneStepContraction
  rw [← E.tsum_eq, Complex.conj_tsum]
  apply tsum_congr
  intro y
  have hocc : jetKernelOneStepOccurrences (E y) (e ∘ α) x =
      fun i => e' (jetKernelOneStepOccurrences y α x i) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simp [jetKernelOneStepOccurrences, E]
    · intro i
      simp [jetKernelOneStepOccurrences, e']
  have hC : jetKernelOneStepCovariance g (E y) =
      fun i j => conj (jetKernelOneStepCovariance g y i j) := by
    funext i j
    exact hg _ _
  rw [hocc, hC, renormalizedVertexCumulant_conj a heven, map_mul]
  congr 1
  rw [jetKernelOneStepInputProduct, jetKernelOneStepInputProduct, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact hK i _ _

/-- The real factorials and exterior permutation signs commute with
conjugation of a selected contraction. -/
theorem jetKernelOneStepAlternatingContraction_conj_of_labelExchange
    {L X : Type*} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (e : L ≃ L)
    (hg : ∀ l m : L × X, g (e l.1, l.2) (e m.1, m.2) = conj (g l m))
    (hK : ∀ i α x, K i (e ∘ α) x = conj (K i α x))
    (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepAlternatingContraction a g K (e ∘ α) x =
      conj (jetKernelOneStepAlternatingContraction a g K α x) := by
  have hcon := jetKernelOneStepContraction_conj_of_labelExchange a heven g K e hg hK
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    jetKernelOneStepNormalizedContraction
  simp only [map_mul, map_inv₀, map_natCast, map_sum, map_intCast,
    jetKernelOneStepDatumNormalization, map_div₀, map_prod]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact congrArg (fun u => (Equiv.Perm.sign π : ℂ) *
    (((n.factorial : ℂ) / ∏ i, ((a.words i).length.factorial : ℂ)) * u))
    (hcon (α ∘ π) (x ∘ π))

end TiltedIsing.Impl.RG
