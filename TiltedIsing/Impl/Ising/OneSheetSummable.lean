-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterConvergence
import Mathlib

/-!
# Summability exports for the one-sheet cluster identities

The finite-cylinder estimates in the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`], use summability in
their proofs. This module exports that summability alongside the two corresponding statements.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.RGExternalDraft
open TiltedIsing.Impl.Tetris

private theorem oneSheet_contoursIncompatible_refl (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : contoursIncompatible γ γ := by
  rcases γ.2 with ⟨τ, hτ, hdis, ⟨b, hb⟩, hconn⟩
  refine ⟨b, hb, b, hb, Or.inl ?_⟩
  refine ⟨(0, 0, 0), ⟨0, 0, by simp⟩, ?_⟩
  rcases b with ⟨c, i⟩
  simp [translateBond]

private theorem oneSheet_plaquetteAdj_translate (v : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond v b) (translateBond v b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  have hinj : Function.Injective (translateBond v) := by
    intro x y hxy
    rcases x with ⟨x, i⟩
    rcases y with ⟨y, j⟩
    change (x + v, i) = (y + v, j) at hxy
    have hbase := congrArg (fun z : Bond => z.1) hxy
    have hdir := congrArg (fun z : Bond => z.2) hxy
    exact Prod.ext (add_right_cancel hbase) hdir
  refine ⟨fun heq => hne (hinj heq), c + v, i, j, hij, ?_, ?_⟩
  · rcases hb with h | h | h | h <;> subst b <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]
  · rcases hb' with h | h | h | h <;> subst b' <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]

private theorem oneSheet_plaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem oneSheet_sameCylinderPlaquette_symm {n Θ₁ Θ₂ : ℕ+} {b b' : Bond}
    (h : SameCylinderPlaquette n Θ₁ Θ₂ b b') :
    SameCylinderPlaquette n Θ₁ Θ₂ b' b := by
  rcases h with ⟨v, hv, heq⟩
  refine ⟨-v, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hv, ?_⟩
  rcases b' with ⟨c', i'⟩
  change b = (c' + v, i') at heq
  change (c', i') = (b.1 + -v, b.2)
  rw [heq]
  apply Prod.ext
  · simp [add_assoc]
  · rfl

private theorem oneSheet_cylinderPlaquetteAdj_symm {n Θ₁ Θ₂ : ℕ+} {b b' : Bond}
    (h : CylinderPlaquetteAdj n Θ₁ Θ₂ b b') :
    CylinderPlaquetteAdj n Θ₁ Θ₂ b' b := by
  rcases h with ⟨v, hv, hadj⟩
  refine ⟨-v, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hv, ?_⟩
  have htranslated := oneSheet_plaquetteAdj_translate (-v) hadj
  have hshift : translateBond (-v) (translateBond v b') = b' := by
    rcases b' with ⟨c', i'⟩
    apply Prod.ext
    · simp [translateBond, add_assoc]
    · rfl
  rw [hshift] at htranslated
  exact oneSheet_plaquetteAdj_symm htranslated

private theorem oneSheet_contoursIncompatible_symm (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    {γ δ : IsingContour n Θ₁ Θ₂ M} (h : contoursIncompatible γ δ) :
    contoursIncompatible δ γ := by
  rcases h with ⟨b, hb, b', hb', hrel⟩
  refine ⟨b', hb', b, hb, ?_⟩
  rcases hrel with hrel | hrel
  · exact Or.inl (oneSheet_sameCylinderPlaquette_symm hrel)
  · exact Or.inr (oneSheet_cylinderPlaquetteAdj_symm hrel)

private theorem oneSheet_contourArea_pos (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : 0 < contourArea n Θ₁ Θ₂ M γ := by
  rw [← contourPlaquetteSupport_card]
  exact Finset.card_pos.mpr (contourPlaquetteSupport_connected n Θ₁ Θ₂ M γ).1

private theorem oneSheet_clusterSummandAbs_nonneg {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop) (w : P → ℂ)
    (xs : Fin (k + 1) → P) :
    0 ≤ clusterSummandAbs incompatible w ⟨k, xs⟩ := by
  dsimp [clusterSummandAbs]
  positivity

private theorem oneSheet_clusterSummandAbs_eq_norm {P : Type*} [DecidableEq P]
    (incompatible : P → P → Prop) (w : P → ℂ)
    (p : Σ k : ℕ, Fin (k + 1) → P) :
    clusterSummandAbs incompatible w p = ‖clusterSummand incompatible w p‖ := by
  classical
  simp [clusterSummandAbs, clusterSummand, norm_mul, norm_prod, norm_inv,
    Real.norm_eq_abs]

/-- Weak-activity cluster summability on each finite cylinder, obtained by applying the frozen
rooted input to the source's weakened contour activity (§6.6.1 [`sec:ising-bubbles`]). -/
theorem isingWeakClusterSummandSummable (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ),
        Summable (clusterSummandAbs contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ M)) := by
  obtain ⟨β₀, hβ₀, hbudget⟩ := isingContour_KPCriterion
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ M
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  letI : Countable (IsingContour n Θ₁ Θ₂ M) := inferInstance
  have hKP : rootedKPCondition contoursIncompatible
      (isingPolymerWeightComplex β n Θ₁ Θ₂ M)
      (isingPolymerSize n Θ₁ Θ₂ M) := by
    change ∀ γ, (∑' δ, if contoursIncompatible δ γ then
      ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M δ‖ *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0) ≤ _
    intro γ
    rw [tsum_fintype]
    have hsum := hbudget β hβ n Θ₁ Θ₂ M γ
    have hEq : (∑ δ : IsingContour n Θ₁ Θ₂ M,
        if contoursIncompatible δ γ then
          ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M δ‖ *
            Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0) =
      ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
        |isingPolymerWeight β n Θ₁ Θ₂ M δ| *
          Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) := by
      calc
        _ = ∑ δ : IsingContour n Θ₁ Θ₂ M,
            if contoursIncompatible γ δ then
              ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M δ‖ *
                Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0 := by
              apply Finset.sum_congr rfl
              intro δ hδ
              by_cases h : contoursIncompatible γ δ
              · have hs := oneSheet_contoursIncompatible_symm n Θ₁ Θ₂ M h
                simp [h, hs]
              · have hs : ¬ contoursIncompatible δ γ := by
                  intro hs
                  exact h (oneSheet_contoursIncompatible_symm n Θ₁ Θ₂ M hs)
                simp [h, hs]
        _ = ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
            |isingPolymerWeight β n Θ₁ Θ₂ M δ| *
              Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) := by
              simp [incompatibleContours, isingPolymerWeightComplex,
                isingPolymerWeight, isingPolymerSize, Finset.sum_filter,
                Complex.norm_exp, Complex.ofReal_re,
                abs_of_nonneg (Real.exp_nonneg _)]
    rw [hEq]
    simpa [isingPolymerSize] using hsum
  have hsum : Summable (fun γ : IsingContour n Θ₁ Θ₂ M =>
      ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M γ‖ *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ M γ)) := by
    convert isingContour_weightedActivity_summable n Θ₁ Θ₂ M β using 1
    ext γ
    change ‖(Real.exp (-(3 * β / 4) *
        (contourArea n Θ₁ Θ₂ M γ : ℝ)) : ℂ)‖ *
        Real.exp (contourArea n Θ₁ Θ₂ M γ : ℝ) =
      |Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ M γ : ℝ))| *
        Real.exp (contourArea n Θ₁ Θ₂ M γ : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hapos : ∀ γ : IsingContour n Θ₁ Θ₂ M,
      0 < isingPolymerSize n Θ₁ Θ₂ M γ := by
    intro γ
    change 0 < (contourArea n Θ₁ Θ₂ M γ : ℝ)
    exact_mod_cast oneSheet_contourArea_pos n Θ₁ Θ₂ M γ
  have hsymm : ∀ γ γ' : IsingContour n Θ₁ Θ₂ M,
      contoursIncompatible γ γ' → contoursIncompatible γ' γ := by
    intro γ γ' h
    exact oneSheet_contoursIncompatible_symm n Θ₁ Θ₂ M h
  exact (hP (IsingContour n Θ₁ Θ₂ M) contoursIncompatible
    (isingPolymerWeightComplex β n Θ₁ Θ₂ M)
    (isingPolymerSize n Θ₁ Θ₂ M)
    (fun γ => oneSheet_contoursIncompatible_refl n Θ₁ Θ₂ M γ)
    hsymm hapos hsum hKP).1

/-- **Statement — `eq:ising-anchored-clusters` with exported summability**
(eq. (6.41) [`eq:ising-anchored-clusters`]).

Verbatim Lean statement:

```lean
theorem ising_anchored_clusters_summable (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
          (q : CylinderPlaquetteQuotient n Θ₁ Θ₂),
          Summable (isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ M q) ∧
          (∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
            isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ M q p) ≤
            C * Real.exp (-c * β)
```

* Frozen rooted cluster-expansion input: `hP`.
* Uniform constants and inverse-temperature threshold: `C`, `c`, and `β₀`.
* Large inverse temperature: `β₀ ≤ β`.
* Quotient cylinder and height: `n`, `Θ₁`, `Θ₂`, and `M`.
* Every anchor plaquette: `q`.
* Absolute summability of the anchored cluster weights: the first conjunct.
* Uniform reserved anchored-weight bound: the second conjunct. -/
theorem ising_anchored_clusters_summable (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
          (q : CylinderPlaquetteQuotient n Θ₁ Θ₂),
          Summable (isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ M q) ∧
          (∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
            isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ M q p) ≤
            C * Real.exp (-c * β) := by
  obtain ⟨C, c, βa, hC, hc, hβa, hbound⟩ := ising_anchored_clusters hP
  obtain ⟨βs, hβs, hsum⟩ := isingWeakClusterSummandSummable hP
  let β₀ := max βa βs
  refine ⟨C, c, β₀, hC, hc,
    lt_of_lt_of_le hβa (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ M q
  classical
  have hboundRaw := hbound β (le_trans (le_max_left _ _) hβ) n Θ₁ Θ₂ M q
  have hseq : (fun p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M =>
      if ∃ i, contourTouchesPlaquette M q (p.2 i) then
        clusterSummandAbs contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ M) p else 0) =
      isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ M q := by
    funext p
    rfl
  have hbound' : (∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
      isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ M q p) ≤
      C * Real.exp (-c * β) := hboundRaw
  have hglobal := hsum β (le_trans (le_max_right _ _) hβ) n Θ₁ Θ₂ M
  let f : (Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M) → ℝ :=
    fun p => clusterSummandAbs contoursIncompatible
      (isingPolymerWeightComplex β n Θ₁ Θ₂ M) p
  have hfiltered : Summable (fun p =>
      if ∃ i, contourTouchesPlaquette M q (p.2 i) then f p else 0) := by
    letI : DecidablePred (fun p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M =>
        ∃ i, contourTouchesPlaquette M q (p.2 i)) := Classical.decPred _
    apply hglobal.of_nonneg_of_le
    · intro p
      dsimp [f]
      split_ifs
      · exact oneSheet_clusterSummandAbs_nonneg contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ M) p.2
      · positivity
    · intro p
      by_cases hp : ∃ i, contourTouchesPlaquette M q (p.2 i)
      · simp [hp, f]
      · simp [hp, f]
        exact oneSheet_clusterSummandAbs_nonneg contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ M) p.2
  exact ⟨hseq ▸ hfiltered, hbound'⟩

/-- **Statement — `eq:ising-U-clusters` with exported summability**
(eq. (6.42) [`eq:ising-U-clusters`]).

Verbatim Lean statement:

```lean
theorem ising_U_clusters_summable (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M),
        Summable (isingBadInterfaceClusterSummand β n Θ₁ Θ₂ M I) ∧
        oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I =
          - (∑' p, isingBadInterfaceClusterSummand β n Θ₁ Θ₂ M I p).re
```

* Frozen rooted cluster-expansion input: `hP`.
* Large-β threshold: `β₀`, `β₀ > 0`, and `β₀ ≤ β`.
* Finite cylinder and interface: `n`, `Θ₁`, `Θ₂`, `M`, and `I`.
* Absolute convergence of interface-touching Ursell terms: the first conjunct.
* Normalized log-correction identity: the second conjunct. -/
theorem ising_U_clusters_summable (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M),
        Summable (isingBadInterfaceClusterSummand β n Θ₁ Θ₂ M I) ∧
        oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I =
          - (∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
            isingBadInterfaceClusterSummand β n Θ₁ Θ₂ M I p).re := by
  obtain ⟨βu, hβu, hu⟩ := ising_U_clusters hP
  obtain ⟨βc, hβc, hc⟩ := ising_cluster_convergence hP
  let β₀ := max βu βc
  refine ⟨β₀, lt_of_lt_of_le hβu (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ M I
  have hU := hu β (le_trans (le_max_left _ _) hβ) n Θ₁ Θ₂ M I
  have hconv := hc β (le_trans (le_max_right _ _) hβ) n Θ₁ Θ₂ M
  have hAbs := hconv.2.2.1
  have hBadSummable : Summable (isingBadInterfaceClusterSummand β n Θ₁ Θ₂ M I) := by
    apply Summable.of_norm
    apply hAbs.of_norm_bounded
    intro p
    by_cases hb : ∃ i, contourIncompatibleWithInterface
        (p.2 i) (disagreementBonds I.1.1)
    · simp [isingBadInterfaceClusterSummand, hb, oneSheet_clusterSummandAbs_eq_norm]
    · simp [isingBadInterfaceClusterSummand, hb]
      exact oneSheet_clusterSummandAbs_nonneg contoursIncompatible
        (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) p.2
  exact ⟨hBadSummable, hU⟩

end TiltedIsing.Impl.Ising

end
