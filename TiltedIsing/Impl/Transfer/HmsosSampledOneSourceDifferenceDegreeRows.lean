-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceQuotient
import Mathlib.Tactic

/-! # Exchange between canonical retained degrees and coefficient rows -/

public section

namespace TiltedIsing.Impl.RG

/-- Regard a nonnegative majorant on its retained degree as a function
of arbitrary complete coefficients, with all other degrees zero. -/
@[expose] noncomputable def hmsosSampledSourceRetainedRowMass
    {D : Type*} (degree : D → ℕ)
    (m : (d : D) → (Fin (degree d) → JetLeg) → (Fin (degree d) → ℤ × ℤ) → ℝ)
    (d : D) (i : HmsosSampledSourceCoefficient) : ℝ := by
  classical
  exact if h : i.1 = degree d then m d
    (cast (congrArg (fun n => Fin n → JetLeg) h) i.2.1)
    (cast (congrArg (fun n => Fin n → ℤ × ℤ) h) i.2.2) else 0

/-- A joint retained-sector bound gives absolute convergence at every
coefficient. Taking the weighted sum after the canonical-data sum
gives exactly the same total. Strict positivity of the coefficient
weight is used to recover each unweighted row (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceRetainedRowMass_summable_of_sectorMass
    {D : Type*} (degree : D → ℕ)
    (m : (d : D) → (Fin (degree d) → JetLeg) → (Fin (degree d) → ℤ × ℤ) → ℝ)
    (hm : ∀ d α x, 0 ≤ m d α x)
    (w : HmsosSampledSourceCoefficient → ℝ) (hw : ∀ i, 0 < w i) :
    let X (d : D) := (Fin (degree d) → JetLeg) × (Fin (degree d) → ℤ × ℤ)
    let f (z : Σ d, X d) := w ⟨degree z.1, z.2⟩ * m z.1 z.2.1 z.2.2
    let M := hmsosSampledSourceRetainedRowMass degree m
    Summable f →
    (∀ i, Summable (fun d => M d i)) ∧
      Summable (fun i => w i * ∑' d, M d i) ∧
      (∑' i, w i * ∑' d, M d i) = ∑' z, f z := by
  classical
  intro X f M hf
  let e (z : Σ d, X d) : HmsosSampledSourceCoefficient × D := (⟨degree z.1, z.2⟩, z.1)
  have he : Function.Injective e := by
    rintro ⟨d, x⟩ ⟨d', x'⟩ h
    obtain rfl : d = d' := congrArg Prod.snd h
    exact congrArg (Sigma.mk d) (Sigma.mk.inj (congrArg Prod.fst h)).2.eq
  let F (z : HmsosSampledSourceCoefficient × D) := w z.1 * M z.2 z.1
  have hF : Function.extend e f 0 = F := by
    funext z
    rcases z with ⟨⟨n, α, x⟩, d⟩
    by_cases hn : n = degree d
    · subst n
      let z : Σ d, X d := ⟨d, α, x⟩
      change Function.extend e f 0 (e z) = F (e z)
      rw [he.extend_apply]
      simp only [F, e, M, hmsosSampledSourceRetainedRowMass, dite_true, cast_eq, f, z]
    · have ho : ¬ ∃ z, e z = (⟨n, α, x⟩, d) := by
        rintro ⟨⟨j, u⟩, h⟩
        obtain rfl : j = d := congrArg Prod.snd h
        exact hn (congrArg (fun z => z.1.1) h).symm
      rw [Function.extend_apply' _ _ _ ho]
      simp only [F, M, hmsosSampledSourceRetainedRowMass, dite_eq_right hn, mul_zero, Pi.zero_apply]
  have hSF := hf.hasSum
  rw [← hasSum_extend_zero he, hF] at hSF
  refine ⟨fun i => (summable_mul_left_iff (hw i).ne').mp (hSF.summable.prod_factor i), ?_⟩
  have hs : Summable (fun i => ∑' d, F (i, d)) := hSF.summable.prod
  have hEq (i : HmsosSampledSourceCoefficient) : (∑' d, F (i, d)) = w i * ∑' d, M d i := by
    dsimp only [F]
    rw [tsum_mul_left]
  refine ⟨hs.congr hEq, ?_⟩
  simp_rw [← hEq]
  exact hSF.summable.tsum_prod.symm.trans hSF.tsum_eq

end TiltedIsing.Impl.RG
