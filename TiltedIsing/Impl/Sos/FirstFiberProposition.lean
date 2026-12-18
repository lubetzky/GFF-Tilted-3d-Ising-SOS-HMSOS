-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.FirstFiberPartition

@[expose] public section

open Filter
open Topology
open TiltedIsing.Impl.Tetris
open scoped Classical

namespace TiltedIsing.Impl.Sos

/-- The transverse quotient used for the source first-fiber proposition. -/
noncomputable def sosFirstFiberQuotient (n Θ₁ Θ₂ : ℕ+) : FiniteTransverseQuotient :=
  innerQuotientCarrier n Θ₁ Θ₂

/-- The reference height of the inner first-fiber quotient. -/
noncomputable def sosFirstFiberReferenceHeight (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    QuotientPeriodicHeight (sosFirstFiberQuotient n Θ₁ Θ₂) :=
  innerReferenceHeight n Θ₁ Θ₂ M H

/-- The untruncated SOS-to-HMSOS partition on the actual transverse-quotient fiber. The
`AntitoneIn 1` restriction is the source condition that the inverse surface is monotone in
`x₃` before the coordinate swap. -/
noncomputable def sosInnerQuotientPartitionFunction (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) : ℝ :=
  ∑' q : SosInnerQuotientFiber Q h, sosInnerQuotientWeight t Q h q

/-- Generic real-to-ENNReal summation conversion, kept separate from the quotient carrier so
Lean does not unfold the lattice definitions while applying Mathlib's conversion theorem. -/
theorem real_tsum_to_ennreal {α : Type*} (f : α → ℝ) (hs : Summable f)
    (hpos : ∀ a, 0 ≤ f a) :
    ENNReal.ofReal (∑' a, f a) = ∑' a, ENNReal.ofReal (f a) := by
  exact ENNReal.ofReal_tsum_of_nonneg hpos hs

/-- At a temperature where the weights are summable, the real quotient partition function
is the real representative of its nonnegative sum. -/
theorem sosInnerQuotientPartitionFunction_eq_ennreal (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (hsummable : Summable (sosInnerQuotientWeight t Q h)) :
    ENNReal.ofReal (sosInnerQuotientPartitionFunction t Q h) =
      ∑' q : SosInnerQuotientFiber Q h,
        ENNReal.ofReal (sosInnerQuotientWeight t Q h q) := by
  let f : SosInnerQuotientFiber Q h → ℝ := fun q => sosInnerQuotientWeight t Q h q
  have hconv : ENNReal.ofReal (∑' q, f q) = ∑' q, ENNReal.ofReal (f q) :=
    real_tsum_to_ennreal f hsummable (fun q => (quotientFiberBoltzmannWeight_pos t Q h q.1).le)
  simpa [sosInnerQuotientPartitionFunction, f] using hconv

/-- Imposing the SOS monotonicity predicate only restricts the actual quotient fiber sum. -/
theorem sosInnerQuotientPartitionENN_le_full (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) :
    (∑' q : SosInnerQuotientFiber Q h,
      ENNReal.ofReal (sosInnerQuotientWeight t Q h q)) ≤
    ∑' q : QuotientOneStepFiber Q h,
      ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h q) := by
  let S : Set (QuotientOneStepFiber Q h) := {q | AntitoneIn 1 q.1}
  let f : QuotientOneStepFiber Q h → ENNReal := fun q =>
    ENNReal.ofReal (quotientFiberBoltzmannWeight t Q h q)
  change (∑' q : S, f q.1) ≤ ∑' q, f q
  rw [tsum_subtype S f]
  apply ENNReal.tsum_le_tsum
  intro q
  by_cases hP : q ∈ S <;> simp [f, hP]

/-- The reference graph has zero quotient excess and hence unit Boltzmann weight. -/
theorem sosInnerReferenceQuotientWeight_eq_one (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (hmono : AntitoneIn 1 (sosSpin h.1)) :
    sosInnerQuotientWeight t Q h (sosInnerReferenceState Q h hmono) = 1 := by
  have hzero : quotientFiberExcess Q h
      (sosInnerReferenceState Q h hmono).1 = 0 := by
    simp [sosInnerReferenceState, quotientFiberExcess, quotientFiberDefectSupport,
      quotientGraphFiberState, quotientPreimageExcessOn, quotientEdgeTouchesSupport,
      PlaneDiffSupport]
  simp [sosInnerQuotientWeight, quotientFiberBoltzmannWeight, hzero]

/-- The quotient SOS fiber partition has its unit reference contribution. -/
theorem sosInnerQuotientPartitionENN_lower (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (hmono : AntitoneIn 1 (sosSpin h.1)) :
    1 ≤ ∑' q : SosInnerQuotientFiber Q h,
      ENNReal.ofReal (sosInnerQuotientWeight t Q h q) := by
  let q₀ := sosInnerReferenceState Q h hmono
  have hweight : ENNReal.ofReal (sosInnerQuotientWeight t Q h q₀) = 1 := by
    simp [q₀, sosInnerReferenceQuotientWeight_eq_one]
  let f : SosInnerQuotientFiber Q h → ENNReal := fun q =>
    ENNReal.ofReal (sosInnerQuotientWeight t Q h q)
  calc
    1 = f q₀ := by simpa [f] using hweight.symm
    _ ≤ ∑' q : SosInnerQuotientFiber Q h, f q := ENNReal.le_tsum q₀

/-- The actual quotient partition is nonnegative. -/
theorem sosInnerQuotientPartitionFunction_nonneg (t : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) :
    0 ≤ sosInnerQuotientPartitionFunction t Q h := by
  apply tsum_nonneg
  intro q
  exact Real.exp_nonneg _

/-- The full first-fiber proposition: source correct-count and activity estimates, the finite
reference-window gas bound, the quotient partition pressure, and the normalized quotient cutoff
limit ( supplies the common large-temperature range).

```lean
theorem sosFirstFiber_node:
 (∃ tA: ℝ, ∀ (n Θ₁ Θ₂ : ℕ+) (M: ℕ) (φ : Cube → Bool)
 (H: HmsosTorusSurface n Θ₁ Θ₂ M), tetris 0 H.1 = φ →
 ∀ (D: Finset (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂))), D.Nonempty →
 ((quotientSupportGraph (sosFirstFiberQuotient n Θ₁ Θ₂)).induce
 (D: Set (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂)))).Connected →
 (∀ E, 2 * D.card ≤ E →
 Nat.card (SosInnerDefectPreimagesAtExcess (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D E) ≤
 2 ^ (64 * E) * Nat.choose
 (2 * quotientReferenceArrowCount (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D + 16 * E) (16 * E)) ∧
 (∀ E, Odd E ∨ E < 2 * D.card →
 Nat.card (SosInnerDefectPreimagesAtExcess (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D E) = 0) ∧
 (∀ t, tA ≤ t →
 sosInnerDefectActivity t (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)
 (D: Set (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂))) ≤
 ENNReal.ofReal
 (2 * Real.exp (2 * Real.exp (-t / 64) *
 (quotientReferenceArrowCount (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D: ℝ) -
 t * (D.card: ℝ))))) ∧
 ∃ C t₀ : ℝ, 0 < C ∧
 ∀ (t: ℝ) (n Θ₁ Θ₂ : ℕ+) (M: ℕ) (φ : Cube → Bool)
 (H: HmsosTorusSurface n Θ₁ Θ₂ M), tetris 0 H.1 = φ → t₀ ≤ t →
 ((∀ W: Finset (QuotientReferencePlaquette (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)),
 sosInnerReferenceBudgetSum t (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) W ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.card: ℝ)))) ∧
 (1 ≤ sosInnerQuotientPartitionFunction t (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) ∧
 sosInnerQuotientPartitionFunction t (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) ≤
 Real.exp (C * Real.exp (-t / 64) * (TiltedIsing.isingEnergy n H.1 : ℝ)))) ∧
 Tendsto (fun J => sosInnerQuotientCutoffTV t (sosFirstFiberQuotient n Θ₁ Θ₂)
 (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)
 (innerReferenceGraph_antitone n Θ₁ Θ₂ M H) J) atTop (𝓝 0)
```
* The periodic HMSOS reference and `T₁ H = φ` are the first binders and equality premise;
 `Q` and `h` are its transverse quotient and reference height from `lem:sos-inner-gas`.
* The nonempty connected support and excess quantifiers are the hypotheses of
 `eq:correct-count`; its upper bound and odd/small zero cases are the two following clauses.
* `tA` is the absolute activity threshold of `eq:activity-bound`; the arrow count is on the
 direction-labelled quotient edge orbits, retaining the reference plaquette multiplicities.
* `C,t₀` are chosen outside all surface and window binders. The first `∀ W` clause includes the
 empty family and uses the finite quotient reference-plaquette carrier, with dots and arrow
 occurrences counted before diagonal projection.
* The next two inequalities are the source pressure display: `sosInnerQuotientPartitionFunction`
 is the unrestricted SOS-monotone periodic fiber sum, and `isingEnergy` is its period-cell area.
* The final clause is the normalized cutoff law on the same unrestricted quotient fiber; its
 large-temperature range is the proposition's standing `t ≥ t₀` and the uniform cutoff
 theorem.
-/
theorem sosFirstFiber_node :
    (∃ tA : ℝ, ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
      (H : HmsosTorusSurface n Θ₁ Θ₂ M), tetris 0 H.1 = φ →
      ∀ (D : Finset (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂))), D.Nonempty →
        ((quotientSupportGraph (sosFirstFiberQuotient n Θ₁ Θ₂)).induce
          (D : Set (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂)))).Connected →
        (∀ E, 2 * D.card ≤ E →
          Nat.card (SosInnerDefectPreimagesAtExcess (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D E) ≤
            2 ^ (64 * E) * Nat.choose
              (2 * quotientReferenceArrowCount (sosFirstFiberQuotient n Θ₁ Θ₂)
                (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D + 16 * E) (16 * E)) ∧
        (∀ E, Odd E ∨ E < 2 * D.card →
          Nat.card (SosInnerDefectPreimagesAtExcess (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D E) = 0) ∧
        (∀ t, tA ≤ t →
          sosInnerDefectActivity t (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)
            (D : Set (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂))) ≤
            ENNReal.ofReal
              (2 * Real.exp (2 * Real.exp (-t / 64) *
                (quotientReferenceArrowCount (sosFirstFiberQuotient n Θ₁ Θ₂)
                  (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D : ℝ) -
                t * (D.card : ℝ))))) ∧
    ∃ C t₀ : ℝ, 0 < C ∧
      ∀ (t : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
        (H : HmsosTorusSurface n Θ₁ Θ₂ M), tetris 0 H.1 = φ → t₀ ≤ t →
        ((∀ W : Finset (QuotientReferencePlaquette (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)),
          sosInnerReferenceBudgetSum t (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) W ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.card : ℝ)))) ∧
        (1 ≤ sosInnerQuotientPartitionFunction t (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) ∧
          sosInnerQuotientPartitionFunction t (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) ≤
            Real.exp (C * Real.exp (-t / 64) * (TiltedIsing.isingEnergy n H.1 : ℝ)))) ∧
        Tendsto (fun J => sosInnerQuotientCutoffTV t (sosFirstFiberQuotient n Θ₁ Θ₂)
          (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)
          (innerReferenceGraph_antitone n Θ₁ Θ₂ M H) J) atTop (𝓝 0) := by
  obtain ⟨tA, hactivity⟩ := sosInnerDefect_activity_bound_from_quotient
  have hcounts : ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (φ : Cube → Bool)
      (H : HmsosTorusSurface n Θ₁ Θ₂ M), tetris 0 H.1 = φ →
      ∀ (D : Finset (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂))), D.Nonempty →
        ((quotientSupportGraph (sosFirstFiberQuotient n Θ₁ Θ₂)).induce
          (D : Set (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂)))).Connected →
        (∀ E, 2 * D.card ≤ E →
          Nat.card (SosInnerDefectPreimagesAtExcess (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D E) ≤
            2 ^ (64 * E) * Nat.choose
              (2 * quotientReferenceArrowCount (sosFirstFiberQuotient n Θ₁ Θ₂)
                (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D + 16 * E) (16 * E)) ∧
        (∀ E, Odd E ∨ E < 2 * D.card →
          Nat.card (SosInnerDefectPreimagesAtExcess (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D E) = 0) ∧
        (∀ t, tA ≤ t →
          sosInnerDefectActivity t (sosFirstFiberQuotient n Θ₁ Θ₂)
            (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H)
            (D : Set (TransverseQuotientSites (sosFirstFiberQuotient n Θ₁ Θ₂))) ≤
            ENNReal.ofReal
              (2 * Real.exp (2 * Real.exp (-t / 64) *
                (quotientReferenceArrowCount (sosFirstFiberQuotient n Θ₁ Θ₂)
                  (sosFirstFiberReferenceHeight n Θ₁ Θ₂ M H) D : ℝ) -
                t * (D.card : ℝ)))) := by
    intro n Θ₁ Θ₂ M φ H hH
    let Q := innerQuotientCarrier n Θ₁ Θ₂
    let h := innerReferenceHeight n Θ₁ Θ₂ M H
    intro D hDne hDconn
    have hcount := sosInnerDefect_correctCount_full Q h D hDne hDconn
    refine ⟨hcount.1, hcount.2, ?_⟩
    intro t ht
    exact hactivity t Q h D ht
  obtain ⟨Cb, tb, hCb, hbudget⟩ := sosInnerReferenceBudget_positive
  obtain ⟨tp, Cp, hCp, hpressure⟩ := quotientFiberBoltzmannENNReal_le_exp_innerArea
  obtain ⟨tv, htv⟩ := sosInnerQuotient_truncation_tv_node
  obtain ⟨ts, hsummable⟩ := quotientFiberBoltzmannWeight_summable
  let C : ℝ := Cb + Cp
  let t₀ : ℝ := max tb (max tp (max tv ts))
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨⟨tA, hcounts⟩, C, t₀, hC, ?_⟩
  intro t n Θ₁ Θ₂ M φ H hH ht
  let Q := innerQuotientCarrier n Θ₁ Θ₂
  let h := innerReferenceHeight n Θ₁ Θ₂ M H
  let hmono := innerReferenceGraph_antitone n Θ₁ Θ₂ M H
  have htB : tb ≤ t := (le_max_left _ _).trans ht
  have htp₀ : max tp (max tv ts) ≤ t := (le_max_right _ _).trans ht
  have htP : tp ≤ t := (le_max_left _ _).trans htp₀
  have htv₀ : max tv ts ≤ t := (le_max_right _ _).trans htp₀
  have htTV : tv ≤ t := (le_max_left _ _).trans htv₀
  have htS : ts ≤ t := (le_max_right _ _).trans htv₀
  refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩
  · intro W
    have hW := hbudget t Q h W htB
    have hcoef : Cb ≤ C := by dsimp [C]; linarith
    have hfactor : 0 ≤ Real.exp (-t / 64) * (W.card : ℝ) := by positivity
    have harg : Cb * Real.exp (-t / 64) * (W.card : ℝ) ≤
        C * Real.exp (-t / 64) * (W.card : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hcoef hfactor]
    exact hW.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr harg))
  · have hZ := sosInnerQuotientPartitionENN_lower t Q h hmono
    have hsfull := hsummable t Q h htS
    have hsrestricted := sosInnerQuotientWeight_summable t Q h hsfull
    have hsum := sosInnerQuotientPartitionFunction_eq_ennreal t Q h hsrestricted
    have hZreal : ENNReal.ofReal 1 ≤
        ENNReal.ofReal (sosInnerQuotientPartitionFunction t Q h) := by
      simpa [hsum] using hZ
    have hZnonneg := sosInnerQuotientPartitionFunction_nonneg t Q h
    exact (ENNReal.ofReal_le_ofReal_iff hZnonneg).mp hZreal
  · have hfull := (sosInnerQuotientPartitionENN_le_full t Q h).trans
      (hpressure t Q h htP)
    have hcoef : Cp ≤ C := by dsimp [C]; linarith
    have hfactor : 0 ≤ Real.exp (-t / 64) *
        (sosInnerReferenceArea Q h : ℝ) := by positivity
    have harg : Cp * Real.exp (-t / 64) * (sosInnerReferenceArea Q h : ℝ) ≤
        C * Real.exp (-t / 64) * (sosInnerReferenceArea Q h : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_right hcoef hfactor]
    have hareaBound := hfull.trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr harg))
    rw [sosInnerReferenceArea_eq_isingEnergy n Θ₁ Θ₂ M H] at hareaBound
    have hsfull := hsummable t Q h htS
    have hsrestricted := sosInnerQuotientWeight_summable t Q h hsfull
    have hsum := sosInnerQuotientPartitionFunction_eq_ennreal t Q h hsrestricted
    have hZnonneg := sosInnerQuotientPartitionFunction_nonneg t Q h
    have hexpnonneg : 0 ≤ Real.exp (C * Real.exp (-t / 64) *
        (TiltedIsing.isingEnergy n H.1 : ℝ)) := Real.exp_nonneg _
    have hreal : ENNReal.ofReal (sosInnerQuotientPartitionFunction t Q h) ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
          (TiltedIsing.isingEnergy n H.1 : ℝ))) := by
      rw [hsum]
      exact hareaBound
    exact (ENNReal.ofReal_le_ofReal_iff hexpnonneg).mp hreal
  · exact (htv t Q h hmono htTV).2

end TiltedIsing.Impl.Sos

end
