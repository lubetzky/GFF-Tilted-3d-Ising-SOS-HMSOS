-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCoefficientWindow
public import TiltedIsing.Impl.Sos.OuterConfinement

/-! # Quantitative physical and transverse period embedding

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Nonzero projected physical periods have a
uniform lower bound controlled by the compact positive slope range.
Consequently narrow physical and transverse windows embed, with every
period offset retained in its actual sorting quotient.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

theorem planarHistory_axisPeriod_lower_bound (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (c : ℝ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n : ℝ) ≤ Θ₁)
    (hθ₂ : c * (n : ℝ) ≤ Θ₂) {v : Square}
    (hv : v ∈ (axisPeriodMap n Θ₁ Θ₂ i).range) (hne : v ≠ 0) :
    c * (n : ℝ) ≤ max |(v.1 : ℝ)| |(v.2 : ℝ)| := by
  obtain ⟨p, hp⟩ := hv
  have hnat (z : ℤ) (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
    have hz' : z.natAbs ≠ 0 := by simpa using hz
    have hz'' : 1 ≤ z.natAbs := Nat.one_le_iff_ne_zero.mpr hz'
    have hzcast : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
      have hzint : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
      have hzreal := congrArg (fun a : ℤ => (a : ℝ)) hzint
      simpa only [Int.cast_natCast, Int.cast_abs] using hzreal
    have hzbound : (1 : ℝ) ≤ ((z.natAbs : ℕ) : ℝ) := by exact_mod_cast hz''
    rw [hzcast] at hzbound
    exact hzbound
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hθ₁pos : (0 : ℝ) < (Θ₁ : ℝ) := by exact_mod_cast Θ₁.pos
  have hθ₂pos : (0 : ℝ) < (Θ₂ : ℝ) := by exact_mod_cast Θ₂.pos
  have hnbase : c * ((n : ℕ) : ℝ) ≤ (n : ℕ) := by nlinarith
  fin_cases i
  · have hv' : v = (p.2 * (n : ℕ), -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ)) := by
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using hp.symm
    by_cases hp₂ : p.2 = 0
    · have hp₁ : p.1 ≠ 0 := by
        intro hz
        apply hne
        rw [hv', hp₂, hz]
        simp
      have hcoord : |(v.2 : ℝ)| = |(p.1 : ℝ)| * (Θ₁ : ℝ) := by
        rw [hv']
        simp [hp₂, Int.cast_mul, Int.cast_sub, Int.cast_neg, abs_mul,
          abs_of_nonneg hθ₁pos.le]
      rw [hcoord]
      have hmul : (Θ₁ : ℝ) ≤ |(p.1 : ℝ)| * (Θ₁ : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.1 hp₁) hθ₁pos.le
      exact (hθ₁.trans hmul).trans (le_max_right _ _)
    · have hcoord : |(v.1 : ℝ)| = |(p.2 : ℝ)| * ((n : ℕ) : ℝ) := by
        rw [hv']
        simp [Int.cast_mul, abs_mul, abs_of_nonneg hn.le]
      rw [hcoord]
      have hmul : ((n : ℕ) : ℝ) ≤ |(p.2 : ℝ)| * ((n : ℕ) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.2 hp₂) hn.le
      exact (hnbase.trans hmul).trans (le_max_left _ _)
  · have hv' : v = (p.1 * (n : ℕ), -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ)) := by
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using hp.symm
    by_cases hp₁ : p.1 = 0
    · have hp₂ : p.2 ≠ 0 := by
        intro hz
        apply hne
        rw [hv', hp₁, hz]
        simp
      have hcoord : |(v.2 : ℝ)| = |(p.2 : ℝ)| * (Θ₂ : ℝ) := by
        rw [hv']
        simp [hp₁, Int.cast_mul, Int.cast_sub, Int.cast_neg, abs_mul,
          abs_of_nonneg hθ₂pos.le]
      rw [hcoord]
      have hmul : (Θ₂ : ℝ) ≤ |(p.2 : ℝ)| * (Θ₂ : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.2 hp₂) hθ₂pos.le
      exact (hθ₂.trans hmul).trans (le_max_right _ _)
    · have hcoord : |(v.1 : ℝ)| = |(p.1 : ℝ)| * ((n : ℕ) : ℝ) := by
        rw [hv']
        simp [Int.cast_mul, abs_mul, abs_of_nonneg hn.le]
      rw [hcoord]
      have hmul : ((n : ℕ) : ℝ) ≤ |(p.1 : ℝ)| * ((n : ℕ) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.1 hp₁) hn.le
      exact (hnbase.trans hmul).trans (le_max_left _ _)
  · have hv' : v = (p.1 * (n : ℕ), p.2 * (n : ℕ)) := by
      simpa [axisPeriodMap, axisProjection, axisPlanePoint, physicalPeriods] using hp.symm
    by_cases hp₁ : p.1 = 0
    · have hp₂ : p.2 ≠ 0 := by
        intro hz
        apply hne
        rw [hv', hp₁, hz]
        simp
      have hcoord : |(v.2 : ℝ)| = |(p.2 : ℝ)| * ((n : ℕ) : ℝ) := by
        rw [hv']
        simp [Int.cast_mul, abs_mul, abs_of_nonneg hn.le]
      rw [hcoord]
      have hmul : ((n : ℕ) : ℝ) ≤ |(p.2 : ℝ)| * ((n : ℕ) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.2 hp₂) hn.le
      exact (hnbase.trans hmul).trans (le_max_right _ _)
    · have hcoord : |(v.1 : ℝ)| = |(p.1 : ℝ)| * ((n : ℕ) : ℝ) := by
        rw [hv']
        simp [Int.cast_mul, abs_mul, abs_of_nonneg hn.le]
      rw [hcoord]
      have hmul : ((n : ℕ) : ℝ) ≤ |(p.1 : ℝ)| * ((n : ℕ) : ℝ) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hnat p.1 hp₁) hn.le
      exact (hnbase.trans hmul).trans (le_max_left _ _)

theorem planarHistory_axisQuotient_injOn_of_width (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (c : ℝ) (hshort : ∀ v ∈ (axisPeriodMap n Θ₁ Θ₂ i).range, v ≠ 0 →
      c * (n : ℝ) ≤ max |(v.1 : ℝ)| |(v.2 : ℝ)|)
    (B : Set Square)
    (hwidth : ∀ x ∈ B, ∀ y ∈ B,
      max |((x.1 : ℝ) - (y.1 : ℝ))| |((x.2 : ℝ) - (y.2 : ℝ))| < c * (n : ℝ)) :
    Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) B := by
  intro x hx y hy hxy
  have hperiod : x - y ∈ (axisPeriodMap n Θ₁ Θ₂ i).range :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  by_cases hzero : x - y = 0
  · exact sub_eq_zero.mp hzero
  · have hlow := hshort (x-y) hperiod hzero
    have hhi := hwidth x hx y hy
    have hlow' : c * (n : ℝ) ≤
        max |((x.1 : ℝ) - (y.1 : ℝ))| |((x.2 : ℝ) - (y.2 : ℝ))| := by
      simpa only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] using hlow
    exact False.elim ((not_lt_of_ge hlow' hhi))

theorem planarHistory_physicalQuotient_injOn_of_coordinate_width
    (n Θ₁ Θ₂ : ℕ+) (B : Set Cube)
    (hwidth : ∀ x ∈ B, ∀ y ∈ B, ∀ i : Fin 3,
      |(cubeCoord x i : ℝ) - (cubeCoord y i : ℝ)| < (n : ℝ)) :
    Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) B := by
  intro x hx y hy hxy
  have hperiod : x - y ∈ physicalLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp hxy
  obtain ⟨p, hp⟩ := hperiod
  have hfirst : p.1 = 0 := by
    by_contra hne
    have hpcoord : p.1 * (n : ℕ) = (x-y).1 := by
      simpa [physicalPeriods] using congrArg (fun q : Cube => q.1) hp
    have hpNat : p.1.natAbs ≠ 0 := by simpa using hne
    have hpNat' : 1 ≤ p.1.natAbs := Nat.one_le_iff_ne_zero.mpr hpNat
    have heqAbs := congrArg Int.natAbs hpcoord
    have heqAbs' : p.1.natAbs * (n : ℕ) = ((x-y).1).natAbs := by
      simpa [Int.natAbs_mul] using heqAbs
    have hsmall := hwidth x hx y hy 0
    have hsmallZ : |(x-y).1| < (n : ℤ) := by
      have hsmall' : |((x-y).1 : ℝ)| < (n : ℝ) := by simpa [cubeCoord] using hsmall
      exact_mod_cast hsmall'
    have hsmallNatZ : (((x-y).1).natAbs : ℤ) < (n : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hsmallZ
    have hsmallNat : ((x-y).1).natAbs < n := by exact_mod_cast hsmallNatZ
    have hmul : (n : ℕ) ≤ p.1.natAbs * (n : ℕ) := by
      calc
        (n : ℕ) = 1 * (n : ℕ) := by simp
        _ ≤ p.1.natAbs * (n : ℕ) := Nat.mul_le_mul_right (n : ℕ) hpNat'
    rw [heqAbs'] at hmul
    exact (not_lt_of_ge hmul) hsmallNat
  have hsecond : p.2 = 0 := by
    by_contra hne
    have hpcoord : p.2 * (n : ℕ) = (x-y).2.1 := by
      simpa [physicalPeriods] using congrArg (fun q : Cube => q.2.1) hp
    have hpNat : p.2.natAbs ≠ 0 := by simpa using hne
    have hpNat' : 1 ≤ p.2.natAbs := Nat.one_le_iff_ne_zero.mpr hpNat
    have heqAbs := congrArg Int.natAbs hpcoord
    have heqAbs' : p.2.natAbs * (n : ℕ) = ((x-y).2.1).natAbs := by
      simpa [Int.natAbs_mul] using heqAbs
    have hsmall := hwidth x hx y hy 1
    have hsmallZ : |(x-y).2.1| < (n : ℤ) := by
      have hsmall' : |((x-y).2.1 : ℝ)| < (n : ℝ) := by simpa [cubeCoord] using hsmall
      exact_mod_cast hsmall'
    have hsmallNatZ : (((x-y).2.1).natAbs : ℤ) < (n : ℤ) := by
      rw [Int.natCast_natAbs]
      exact hsmallZ
    have hsmallNat : ((x-y).2.1).natAbs < n := by exact_mod_cast hsmallNatZ
    have hmul : (n : ℕ) ≤ p.2.natAbs * (n : ℕ) := by
      calc
        (n : ℕ) = 1 * (n : ℕ) := by simp
        _ ≤ p.2.natAbs * (n : ℕ) := Nat.mul_le_mul_right (n : ℕ) hpNat'
    rw [heqAbs'] at hmul
    exact (not_lt_of_ge hmul) hsmallNat
  have hzero : physicalPeriods n Θ₁ Θ₂ p = 0 := by
    simp [physicalPeriods, hfirst, hsecond]
  have hxy : x - y = 0 := by rw [← hp, hzero]
  exact sub_eq_zero.mp hxy

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodEmbedding

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_axisPeriod_lower_bound`

```lean
theorem planarHistory_axisPeriod_lower_bound (n Θ₁ Θ₂ : ℕ+) (i: Fin 3) (c: ℝ)
 (hc: 0 < c) (hc1 : c ≤ 1) (hθ₁ : c * (n: ℝ) ≤ Θ₁)
 (hθ₂ : c * (n: ℝ) ≤ Θ₂) {v: Square}
 (hv: v ∈ (axisPeriodMap n Θ₁ Θ₂ i).range) (hne: v ≠ 0):
 c * (n: ℝ) ≤ max |(v.1 : ℝ)| |(v.2 : ℝ)|
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_axisQuotient_injOn_of_width`

```lean
theorem planarHistory_axisQuotient_injOn_of_width (n Θ₁ Θ₂ : ℕ+) (i: Fin 3)
 (c: ℝ) (hshort: ∀ v ∈ (axisPeriodMap n Θ₁ Θ₂ i).range, v ≠ 0 →
 c * (n: ℝ) ≤ max |(v.1 : ℝ)| |(v.2 : ℝ)|)
 (B: Set Square)
 (hwidth: ∀ x ∈ B, ∀ y ∈ B,
 max |((x.1 : ℝ) - (y.1 : ℝ))| |((x.2 : ℝ) - (y.2 : ℝ))| < c * (n: ℝ)):
 Set.InjOn (QuotientAddGroup.mk: Square → AxisSquareTorus n Θ₁ Θ₂ i) B
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_physicalQuotient_injOn_of_coordinate_width`

```lean
theorem planarHistory_physicalQuotient_injOn_of_coordinate_width
 (n Θ₁ Θ₂ : ℕ+) (B: Set Cube)
 (hwidth: ∀ x ∈ B, ∀ y ∈ B, ∀ i: Fin 3,
 |(cubeCoord x i: ℝ) - (cubeCoord y i: ℝ)| < (n: ℝ)):
 Set.InjOn (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) B
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
