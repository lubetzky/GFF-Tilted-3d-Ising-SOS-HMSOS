-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarSupport
public import TiltedIsing.Impl.Lozenge.TorusLocality

/-! # Extracting the collar of a small transverse chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]: a transverse support and its fixed neighborhood embed once
its coordinate diameter, including the collar, is shorter than every period.
The period lower bound is supplied by `periodicLocality_liftDiameter`.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- Every collar point is within one unit in each coordinate of a supported
square. This also covers the empty support, whose collar is empty. -/
theorem exists_support_near_collar (S : Finset Square) {x : Square}
    (hx : x ∈ nbhd1 (S : Set Square)) :
    ∃ y ∈ S, |x.1-y.1| ≤ 1 ∧ |x.2-y.2| ≤ 1 := by
  classical
  rw [← defectNeighborhood_coe] at hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp hx
  refine ⟨y, hy, ?_⟩
  simp only [Finset.mem_Icc, Prod.le_def] at hxy
  constructor <;> apply abs_le.mpr <;> omega

/-- An explicit coordinate-diameter criterion for the actual one-step
support collar. The additive four is the total width of its two collars. -/
theorem embeddedSupportChart_of_coordinateDiameter
    (Q : FiniteTransverseQuotient) (S : Finset Square) (D : ℝ)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S,
      |(x.1 : ℝ)-y.1| + |(x.2 : ℝ)-y.2| ≤ D)
    (hshort : ∀ v ∈ Q.periods, v ≠ 0 →
      D+4 < coordinateLength (realHex v)) :
    EmbeddedSupportChart Q S := by
  intro x hx y hy he
  obtain ⟨a, ha, hxa, hxa'⟩ := exists_support_near_collar S hx
  obtain ⟨b, hb, hyb, hyb'⟩ := exists_support_near_collar S hy
  by_contra hne
  have hp : x-y ∈ Q.periods := QuotientAddGroup.eq_iff_sub_mem.mp he
  have hs := hshort (x-y) hp (sub_ne_zero.mpr hne)
  have hd := hdiam a ha b hb
  have hxaR : |(x.1 : ℝ)-a.1| ≤ 1 := by exact_mod_cast hxa
  have hxaR' : |(x.2 : ℝ)-a.2| ≤ 1 := by exact_mod_cast hxa'
  have hybR : |(y.1 : ℝ)-b.1| ≤ 1 := by exact_mod_cast hyb
  have hybR' : |(y.2 : ℝ)-b.2| ≤ 1 := by exact_mod_cast hyb'
  have ht (u v a b : ℝ) : |u-v| ≤ |u-a|+|a-b|+|v-b| := by
    have h₁ := abs_sub_le u a b
    have h₂ := abs_sub_le u b v
    rw [abs_sub_comm b v] at h₂
    linarith
  have h₁ := ht (x.1 : ℝ) y.1 a.1 b.1
  have h₂ := ht (x.2 : ℝ) y.2 a.2 b.2
  simp only [coordinateLength, realHex, Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at hs
  linarith

/-- The shortest-period clause already proved for a small lifted pattern
absorbs a one-step collar as soon as the whole-face lift has width at least
one. No lower bound on the torus size is assumed. -/
theorem embeddedSupportChart_of_liftDiameter
    {n Θ₁ Θ₂ : ℕ+} (S : Finset Square) (D : ℝ)
    (hunit : 1 ≤ 90*D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S,
      |(x.1 : ℝ)-y.1| + |(x.2 : ℝ)-y.2| ≤ 90*D)
    (hshort : ∀ v ∈ transverseLattice n Θ₁ Θ₂, v ≠ 0 →
      90*D < periodDistance false (realHex v) 0 / 10) :
    EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S := by
  apply embeddedSupportChart_of_coordinateDiameter _ S (90*D) hdiam
  intro v hv hne
  have hs := hshort v hv hne
  have hc := (periodDistance_comparison false (realHex v) 0).2
  simp only [sub_zero] at hc
  linarith

/-- Transverse sites lying exactly over real points of a lifted pattern,
the proof of Lemma 4.10 [`lem:periodic-locality`]. Coordinates are the original physical second and third
coordinates, the sorting plane used by the periodic footprint. -/
def surfaceLiftTransverseSites (A : Set (Fin 3 → ℝ)) : Set Square :=
  {v | ∃ x ∈ A, x 1 = (v.1 : ℝ) ∧ x 2 = (v.2 : ℝ)}

/-- Whole-face lift diameter bounds every finite transverse support in it. -/
theorem surfaceLiftTransverseSites_diameter (A : Set (Fin 3 → ℝ)) (D : ℝ)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, |x 1-y 1|+|x 2-y 2| ≤ D)
    {S : Finset Square} (hS : (S : Set Square) ⊆ surfaceLiftTransverseSites A) :
    ∀ x ∈ S, ∀ y ∈ S, |(x.1 : ℝ)-y.1|+|(x.2 : ℝ)-y.2| ≤ D := by
  intro a ha b hb
  obtain ⟨x, hx, hx₁, hx₂⟩ := hS ha
  obtain ⟨y, hy, hy₁, hy₂⟩ := hS hb
  simpa only [hx₁, hx₂, hy₁, hy₂] using hdiam x hx y hy

/-- A bounded set of integer transverse sites is finite. No lattice
quotient or choice of representatives enters this assertion. -/
theorem surfaceLiftTransverseSites_finite (A : Set (Fin 3 → ℝ)) (D : ℝ)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, |x 1-y 1|+|x 2-y 2| ≤ D) :
    (surfaceLiftTransverseSites A).Finite := by
  classical
  by_cases hn : (surfaceLiftTransverseSites A).Nonempty
  · obtain ⟨a, ha⟩ := hn
    obtain ⟨x, hx, hx₁, hx₂⟩ := ha
    let N : ℤ := ⌈D⌉
    apply (Set.finite_Icc (a.1-N, a.2-N) (a.1+N, a.2+N)).subset
    intro b hb
    obtain ⟨y, hy, hy₁, hy₂⟩ := hb
    have hd := hdiam y hy x hx
    rw [hx₁, hx₂, hy₁, hy₂] at hd
    have hN : D ≤ (N : ℝ) := Int.le_ceil D
    have h₁R : |(b.1 : ℝ)-a.1| ≤ (N : ℝ) := by
      linarith [abs_nonneg ((b.2 : ℝ)-a.2)]
    have h₂R : |(b.2 : ℝ)-a.2| ≤ (N : ℝ) := by
      linarith [abs_nonneg ((b.1 : ℝ)-a.1)]
    have h₁ : |b.1-a.1| ≤ N := by exact_mod_cast h₁R
    have h₂ : |b.2-a.2| ≤ N := by exact_mod_cast h₂R
    have h₁' := abs_le.mp h₁
    have h₂' := abs_le.mp h₂
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Set.finite_empty

/-- Every transverse site of the whole lifted pattern projects injectively.
In particular a fixed collar already contained in the lift costs no
additional size assumption on the torus; the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
theorem surfaceLiftTransverseSites_injOn
    {n Θ₁ Θ₂ : ℕ+} (A : Set (Fin 3 → ℝ)) (D : ℝ)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, |x 1-y 1|+|x 2-y 2| ≤ D)
    (hshort : ∀ v ∈ transverseLattice n Θ₁ Θ₂, v ≠ 0 →
      D < periodDistance false (realHex v) 0) :
    Set.InjOn (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))
      (surfaceLiftTransverseSites A) := by
  intro a ha b hb he
  obtain ⟨x, hx, hx₁, hx₂⟩ := ha
  obtain ⟨y, hy, hy₁, hy₂⟩ := hb
  by_contra hne
  have hp : a-b ∈ transverseLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp he
  have hs := hshort (a-b) hp (sub_ne_zero.mpr hne)
  have hc := (periodDistance_comparison false (realHex (a-b)) 0).2
  have hd := hdiam x hx y hy
  rw [hx₁, hx₂, hy₁, hy₂] at hd
  simp only [sub_zero, coordinateLength, realHex, Prod.fst_sub, Prod.snd_sub,
    Int.cast_sub] at hc hs
  linarith

/-- Any candidate whose entire one-step collar is in the same lifted
pattern satisfies the activity bridge's embedded-chart predicate. -/
theorem embeddedSupportChart_of_collar_in_surfaceLift
    {n Θ₁ Θ₂ : ℕ+} (A : Set (Fin 3 → ℝ)) (D : ℝ)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, |x 1-y 1|+|x 2-y 2| ≤ D)
    (hshort : ∀ v ∈ transverseLattice n Θ₁ Θ₂, v ≠ 0 →
      D < periodDistance false (realHex v) 0)
    (S : Finset Square) (hS : nbhd1 (S : Set Square) ⊆ surfaceLiftTransverseSites A) :
    EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S :=
  (surfaceLiftTransverseSites_injOn A D hdiam hshort).mono hS

end
end TiltedIsing.Impl.RG

