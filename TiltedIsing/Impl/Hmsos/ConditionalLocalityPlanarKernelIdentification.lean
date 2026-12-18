-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedGas
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel
public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarPhysicalActivity
public import TiltedIsing.Impl.RG.PeriodicLocalityChartWeights
public import TiltedIsing.Impl.RG.PeriodicLocalityChartCandidateFamilies
public import TiltedIsing.Impl.Lozenge.TorusSetting
public import TiltedIsing.Impl.Lozenge.TorusBoundaryLayer
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicCycles

/-! # Finite-coordinate planar identity for a fixed support

The source asserts the planar/torus kernel identity at §6.3.1 [`sec:hmsos-reconstruction`].
This module proves its finite-coordinate fixed-support ingredient using the actual cut-and-paste
fiber equivalence and the normalized-law reindexing lemma.
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris
open scoped Classical
attribute [local instance] Classical.propDecidable

noncomputable local instance conditionalPlanarTransverseDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
noncomputable local instance conditionalPlanarChartSiteDecidableEq
    (Q : FiniteTransverseQuotient) : DecidableEq (TransverseQuotientSites Q) :=
  Classical.decEq _

/-- Every nonzero vector in the physical diagonal period lattice has flat hex length at least
`n / 2`. The two diagonal generators are `(n + Θ₁, Θ₁)` and `(Θ₂, n + Θ₂)`; their coordinate
difference is `n` times the difference of their integer coefficients. This is the uniform
diagonal-lattice systole estimate (`TorusLattice.lean`; `TorusSetting.lean`).
-/
theorem diagonalLattice_systole (n Θ₁ Θ₂ : ℕ+) (v : HexCoord)
    (hv : v ∈ diagonalLattice n Θ₁ Θ₂) (hne : v ≠ 0) :
    (n : ℝ) / 2 ≤ periodDistance true (realHex v) 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hv
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht₁ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have ht₂ : (0 : ℤ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  have hnZ : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have hneCoeff : (a, b) ≠ (0, 0) := by
    intro h
    apply hne
    simp [diagonalPeriods_apply, h]
  have hcoord := diagonalPeriods_apply n Θ₁ Θ₂ (a, b)
  have hxy :
      ((diagonalPeriods n Θ₁ Θ₂ (a, b)).1 : ℝ) -
        (diagonalPeriods n Θ₁ Θ₂ (a, b)).2 = ((a - b) * (n : ℕ) : ℝ) := by
    rw [hcoord]
    push_cast
    ring
  have hsqLower : (n : ℝ) ^ 2 / 4 ≤
      (2 / 3 : ℝ) * (((diagonalPeriods n Θ₁ Θ₂ (a, b)).1 : ℝ) ^ 2 -
        (diagonalPeriods n Θ₁ Θ₂ (a, b)).1 *
          (diagonalPeriods n Θ₁ Θ₂ (a, b)).2 +
        (diagonalPeriods n Θ₁ Θ₂ (a, b)).2 ^ 2) := by
    by_cases hab : a = b
    · subst b
      have ha : a ≠ 0 := by
        intro ha
        apply hne
        simp [diagonalPeriods_apply, ha]
      have haabs : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
      have hsum : 0 ≤ (n : ℤ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) := by omega
      have hval :
          diagonalPeriods n Θ₁ Θ₂ (a, a) =
            (a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)),
              a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ))) := by
        rw [diagonalPeriods_apply]
        congr 1 <;> ring
      rw [hval]
      have hlarge : (n : ℝ) ≤
          |(a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ)| := by
        rw [abs_mul, abs_of_nonneg hsum]
        have hfactor : (n : ℤ) ≤ (n : ℤ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) := by omega
        have hcast : (n : ℝ) ≤ ((n : ℤ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) : ℝ) := by exact_mod_cast hfactor
        have haR : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast haabs
        have hprod := mul_le_mul haR hcast (by positivity) (by positivity)
        push_cast at hprod ⊢
        nlinarith
      have hq : (n : ℝ) ^ 2 / 4 ≤ (2 / 3 : ℝ) *
          ((a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ) : ℝ) ^ 2 := by
        have hlargeR : (n : ℝ) ≤
            |((a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ) : ℝ)| := by
          exact_mod_cast hlarge
        have hsqAbs : (n : ℝ) ^ 2 ≤
            |((a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ) : ℝ)| ^ 2 :=
          (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 hlargeR
        have hsq : (n : ℝ) ^ 2 ≤
            ((a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ) : ℝ) ^ 2 := by
          nlinarith [sq_abs
            (((a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) : ℤ) : ℝ))]
        nlinarith
      simpa [pow_two] using hq
    · have hdiff : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
      have hdiffCoeff : (1 : ℝ) ≤ |((a - b : ℤ) : ℝ)| := by exact_mod_cast hdiff
      have hdiffR : (n : ℝ) ≤ |((a - b : ℤ) : ℝ) * (n : ℕ)| := by
        rw [abs_mul, abs_of_pos hn]
        have hmul := mul_le_mul_of_nonneg_right hdiffCoeff hn.le
        nlinarith
      have hdiffSq : (n : ℝ) ^ 2 ≤
          (((diagonalPeriods n Θ₁ Θ₂ (a, b)).1 : ℝ) -
            (diagonalPeriods n Θ₁ Θ₂ (a, b)).2) ^ 2 := by
        rw [hxy]
        have hsqAbs : (n : ℝ) ^ 2 ≤
            |((a - b : ℤ) : ℝ) * (n : ℕ)| ^ 2 :=
          (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 hdiffR
        rw [sq_abs] at hsqAbs
        push_cast at hsqAbs
        exact hsqAbs
      have hquad :
          (((diagonalPeriods n Θ₁ Θ₂ (a, b)).1 : ℝ) -
              (diagonalPeriods n Θ₁ Θ₂ (a, b)).2) ^ 2 * (3 / 4 : ℝ) ≤
            ((diagonalPeriods n Θ₁ Θ₂ (a, b)).1 : ℝ) ^ 2 -
              (diagonalPeriods n Θ₁ Θ₂ (a, b)).1 *
                (diagonalPeriods n Θ₁ Θ₂ (a, b)).2 +
              (diagonalPeriods n Θ₁ Θ₂ (a, b)).2 ^ 2 := by
        nlinarith [sq_nonneg
          (((diagonalPeriods n Θ₁ Θ₂ (a, b)).1 : ℝ) +
            (diagonalPeriods n Θ₁ Θ₂ (a, b)).2)]
      nlinarith [sq_nonneg
        (((diagonalPeriods n Θ₁ Θ₂ (a, b)).1 : ℝ) -
          (diagonalPeriods n Θ₁ Θ₂ (a, b)).2)]
  have hnonneg : 0 ≤ (n : ℝ) / 2 := by positivity
  have hradnon : 0 ≤ (2 / 3 : ℝ) *
      (((diagonalPeriods n Θ₁ Θ₂ (a, b)).1 : ℝ) ^ 2 -
        (diagonalPeriods n Θ₁ Θ₂ (a, b)).1 *
          (diagonalPeriods n Θ₁ Θ₂ (a, b)).2 +
        (diagonalPeriods n Θ₁ Θ₂ (a, b)).2 ^ 2) := by
    nlinarith [hsqLower]
  have hroot := (Real.le_sqrt hnonneg hradnon).2 (by nlinarith [hsqLower])
  simpa [periodDistance, triangularDistanceSq, realHex] using hroot

/-- The minimum nonzero flat length in the diagonal period lattice is at least `n / 2`.
This is the infimum form of `diagonalLattice_systole`, with no slope restriction. -/
theorem diagonalLattice_flatTorusSystole_ge_half (n Θ₁ Θ₂ : ℕ+) :
    (n : ℝ) / 2 ≤ flatTorusSystole n Θ₁ Θ₂ := by
  change (n : ℝ) / 2 ≤ sInf {r : ℝ | ∃ v ∈ diagonalLattice n Θ₁ Θ₂,
    v ≠ 0 ∧ r = periodDistance true (realHex v) 0}
  apply le_csInf
  · refine ⟨periodDistance true
      (realHex (diagonalPeriods n Θ₁ Θ₂ (1, 0))) 0, ?_⟩
    refine ⟨diagonalPeriods n Θ₁ Θ₂ (1, 0), ⟨(1, 0), rfl⟩, ?_, rfl⟩
    intro hzero
    have hfirst : (diagonalPeriods n Θ₁ Θ₂ (1, 0)).1 = 0 :=
      congrArg Prod.fst hzero
    simp only [diagonalPeriods_apply] at hfirst
    have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
    have hθ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
    omega
  · intro r hr
    rcases hr with ⟨v, hv, hvne, rfl⟩
    exact diagonalLattice_systole n Θ₁ Θ₂ v hv hvne

/-- A lifted coordinate `ℓ¹` ball of radius `R` embeds in the physical diagonal quotient once
`n > 2R`. The shortest-vector estimate is independent of the other two period parameters. -/
theorem diagonalTorus_injectiveOn_centeredL1Ball (n Θ₁ Θ₂ : ℕ+)
    (R : ℤ) (hR : 0 ≤ R) (hdiam : 2 * R < (n : ℕ))
    (center : HexCoord) :
    Set.InjOn (QuotientAddGroup.mk : HexCoord → DiagonalTorus n Θ₁ Θ₂)
      {v | |v.1 - center.1| + |v.2 - center.2| ≤ R} := by
  intro v hv w hw hquot
  have hperiod : v - w ∈ diagonalLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp hquot
  by_contra hne
  have hshort := diagonalLattice_shortest n Θ₁ Θ₂ (v - w) hperiod
    (sub_ne_zero.mpr hne)
  have h₁ := abs_sub_le v.1 center.1 w.1
  rw [abs_sub_comm center.1 w.1] at h₁
  have h₂ := abs_sub_le v.2 center.2 w.2
  rw [abs_sub_comm center.2 w.2] at h₂
  change |v.1 - center.1| + |v.2 - center.2| ≤ R at hv
  change |w.1 - center.1| + |w.2 - center.2| ≤ R at hw
  have hcoord : |v.1 - w.1| + |v.2 - w.2| ≤ 2 * R := by omega
  change ((n : ℕ) : ℤ) ≤ |v.1 - w.1| + |v.2 - w.2| at hshort
  omega

/-- For each fixed radius and absolute footprint margin, a lifted `ℓ¹` ball of radius `r+C`
has one injective chart on every diagonal torus with `n` above a threshold depending only on
that radius. The center is arbitrary and no slope restriction is used. -/
theorem diagonalTorus_radiusBall_embeds (r C : ℕ) :
    ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) → ∀ center : HexCoord,
      Set.InjOn (QuotientAddGroup.mk : HexCoord → DiagonalTorus n Θ₁ Θ₂)
        {v | |v.1 - center.1| + |v.2 - center.2| ≤ (r + C : ℤ)} := by
  refine ⟨2 * (r + C) + 1, ?_⟩
  intro n Θ₁ Θ₂ hn center
  have hdimNat : 2 * (r + C) < (n : ℕ) := by omega
  have hdim : 2 * (r + C : ℤ) < (n : ℕ) := by exact_mod_cast hdimNat
  apply diagonalTorus_injectiveOn_centeredL1Ball n Θ₁ Θ₂ (r + C : ℤ)
    (by omega) hdim center

/-- The quotient map is injective on every lifted honeycomb graph ball of fixed radius once the
diagonal systole exceeds twice that radius. A shortest graph walk from the center changes the
integer anchor by at most one in `ℓ¹` per edge (`GeometryPeriodicCycles.lean`). -/
theorem diagonalQuotient_injectiveOn_honeycombBall (n Θ₁ Θ₂ : ℕ+)
    (center : HexVertex) (R : ℕ) (hR : 2 * (R : ℤ) < (n : ℕ)) :
    Set.InjOn (quotientHex (diagonalLattice n Θ₁ Θ₂))
      (honeycomb.ball center ((R + 1 : ℕ) : ℕ∞)) := by
  intro x hx y hy hquot
  change honeycomb.edist x center < ((R + 1 : ℕ) : ℕ∞) at hx
  change honeycomb.edist y center < ((R + 1 : ℕ) : ℕ∞) at hy
  have hxne : honeycomb.edist x center ≠ ⊤ := ne_top_of_lt hx
  have hyne : honeycomb.edist y center ≠ ⊤ := ne_top_of_lt hy
  obtain ⟨px, hpx⟩ := honeycomb.exists_walk_of_edist_ne_top hxne
  obtain ⟨py, hpy⟩ := honeycomb.exists_walk_of_edist_ne_top hyne
  have hpxNat : px.length ≤ R := by
    have hlt : (px.length : ℕ∞) < ((R + 1 : ℕ) : ℕ∞) := by simpa [hpx] using hx
    have hltNat : px.length < R + 1 := by exact_mod_cast hlt
    omega
  have hpyNat : py.length ≤ R := by
    have hlt : (py.length : ℕ∞) < ((R + 1 : ℕ) : ℕ∞) := by simpa [hpy] using hy
    have hltNat : py.length < R + 1 := by exact_mod_cast hlt
    omega
  have hxcenter : |x.1.1 - center.1.1| + |x.1.2 - center.1.2| ≤ (R : ℤ) := by
    have h := honeycomb_walk_anchor_length (px.reverse)
    have h' : |center.1.1 - x.1.1| + |center.1.2 - x.1.2| ≤ (px.length : ℤ) := by
      simpa using h
    rw [abs_sub_comm center.1.1 x.1.1, abs_sub_comm center.1.2 x.1.2] at h'
    exact h'.trans (by exact_mod_cast hpxNat)
  have hycenter : |y.1.1 - center.1.1| + |y.1.2 - center.1.2| ≤ (R : ℤ) := by
    have h := honeycomb_walk_anchor_length (py.reverse)
    have h' : |center.1.1 - y.1.1| + |center.1.2 - y.1.2| ≤ (py.length : ℤ) := by
      simpa using h
    rw [abs_sub_comm center.1.1 y.1.1, abs_sub_comm center.1.2 y.1.2] at h'
    exact h'.trans (by exact_mod_cast hpyNat)
  have hcoord₁ := abs_sub_le x.1.1 center.1.1 y.1.1
  rw [abs_sub_comm center.1.1 y.1.1] at hcoord₁
  have hcoord₂ := abs_sub_le x.1.2 center.1.2 y.1.2
  rw [abs_sub_comm center.1.2 y.1.2] at hcoord₂
  have hdiam : |x.1.1 - y.1.1| + |x.1.2 - y.1.2| ≤ 2 * (R : ℤ) := by
    omega
  by_contra hne
  have hperiod : x.1 - y.1 ∈ diagonalLattice n Θ₁ Θ₂ :=
    (quotientHex_eq_iff _ _ _).mp hquot |>.1
  have hcolor : x.2 = y.2 := ((quotientHex_eq_iff _ _ _).mp hquot).2
  have hxyne : x.1 ≠ y.1 := by
    intro hxy
    apply hne
    exact Prod.ext hxy hcolor
  have hshort := diagonalLattice_shortest n Θ₁ Θ₂ (x.1 - y.1) hperiod
    (sub_ne_zero.mpr hxyne)
  have hshort' : (n : ℤ) ≤ |x.1.1 - y.1.1| + |x.1.2 - y.1.2| := by
    simpa using hshort
  omega

/-- For fixed graph radius `r+C`, one lifted honeycomb ball embeds in every physical
diagonal quotient once `n` exceeds a threshold depending only on that radius. This is uniform
over all positive transverse periods and is the chart-scale consequence used by the planar
kernel statement (`TorusLattice.lean`). -/
theorem diagonalQuotient_radiusBall_embeds (r C : ℕ) :
    ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ∀ center : HexVertex,
        Set.InjOn (quotientHex (diagonalLattice n Θ₁ Θ₂))
          (honeycomb.ball center ((r + C + 1 : ℕ) : ℕ∞)) := by
  refine ⟨2 * (r + C) + 1, ?_⟩
  intro n Θ₁ Θ₂ hn center
  have hR : 2 * ((r + C : ℕ) : ℤ) < (n : ℕ) := by omega
  exact diagonalQuotient_injectiveOn_honeycombBall n Θ₁ Θ₂ center (r + C) hR

/-- A unit transverse period prevents every nonempty finite support from having an injective
two-step square collar. This records the distinction between the diagonal systole and the
transverse chart predicate used by the imported planar-kernel statement. -/
theorem no_nonempty_transverseChart_of_unit_period (n Θ₂ : ℕ+)
    (S : Finset Square) (hS : S.Nonempty) :
    ¬ Set.InjOn (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n (1 : ℕ+) Θ₂))
      (nbhd2 (S : Set Square)) := by
  intro hinj
  obtain ⟨x, hx⟩ := hS
  let y : Square := (x.1, x.2 - 1)
  have hgen : transversePeriods n (1 : ℕ+) Θ₂ (-1, 0) = (0, 1) := by
    simpa using (transversePeriods_generators n (1 : ℕ+) Θ₂).1
  have hperiod : (0, 1) ∈ transverseLattice n (1 : ℕ+) Θ₂ := ⟨(-1, 0), hgen⟩
  have hxnb : x ∈ nbhd2 (S : Set Square) := by
    change sqStarDistToSet x (S : Set Square) ≤ 2
    calc
      sqStarDistToSet x (S : Set Square) ≤ (sqStarDist x x : WithTop ℕ) :=
        sInf_le ⟨x, hx, rfl⟩
      _ ≤ 2 := by simp [sqStarDist_eq_supDist]
  have hynb : y ∈ nbhd2 (S : Set Square) := by
    change sqStarDistToSet y (S : Set Square) ≤ 2
    calc
      sqStarDistToSet y (S : Set Square) ≤ (sqStarDist y x : WithTop ℕ) :=
        sInf_le ⟨x, hx, rfl⟩
      _ ≤ 2 := by simp [sqStarDist_eq_supDist, y]
  have hquot :
      (QuotientAddGroup.mk x : TransverseTorus n (1 : ℕ+) Θ₂) =
        QuotientAddGroup.mk y := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    have hdiff : x - y = (0, 1) := by
      apply Prod.ext <;> simp [y]
    rw [hdiff]
    exact hperiod
  have heq := hinj hxnb hynb hquot
  have hsecond := congrArg Prod.snd heq
  simp [y] at hsecond
  omega

/-- Under the standing compact positive-slope assumption, the flat diagonal-torus systole is
bounded below linearly in `n`. The constant is selected from the fixed slope set before the
period parameters (§3.1.3 [`sec:periodic-hmsos`]). -/
theorem hmsosConditionalLocality_systoleLowerBound
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      c * (n : ℕ) ≤ flatTorusSystole n Θ₁ Θ₂ := by
  obtain ⟨c, hc, hshort⟩ := periodicHmsos_shortest K hK
  refine ⟨c, hc, ?_⟩
  intro n Θ₁ Θ₂ hs
  change c * (n : ℕ) ≤ sInf {r : ℝ | ∃ v ∈ diagonalLattice n Θ₁ Θ₂,
    v ≠ 0 ∧ r = periodDistance true (realHex v) 0}
  apply le_csInf
  · refine ⟨periodDistance true
      (realHex (diagonalPeriods n Θ₁ Θ₂ (1, 0))) 0, ?_⟩
    refine ⟨diagonalPeriods n Θ₁ Θ₂ (1, 0), ⟨(1, 0), rfl⟩, ?_, rfl⟩
    intro hzero
    have hfirst : (diagonalPeriods n Θ₁ Θ₂ (1, 0)).1 = 0 := by
      simpa using congrArg Prod.fst hzero
    simp only [diagonalPeriods_apply] at hfirst
    have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
    have hΘ₁ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
    norm_num at hfirst
    omega
  · intro r hr
    rcases hr with ⟨v, hv, hvne, rfl⟩
    exact (hshort n Θ₁ Θ₂ hs v hvne).2 hv

/-!
## Compact-slope systole consequence

Lean statement, verbatim:

```lean
theorem hmsosConditionalLocality_systoleLowerBound
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      c * (n : ℕ) ≤ flatTorusSystole n Θ₁ Θ₂
```

* Standing slope regime: fix the compact positive set first as `K` and `hK`.
* Uniform shortest-period constant: `c`, chosen before `n`, `Θ₁`, and `Θ₂`.
* Slope membership and linear systole bound: the universal clause and conclusion.
```

The shortest-vector premise is supplied by `periodicHmsos_shortest`; the definition of the
systole is the infimum over nonzero vectors in the actual diagonal period lattice.
-/

/-- The finite-coordinate spin-change mark supported on a prescribed planar square set. -/
noncomputable def hmsosPlanarFiniteCoordinateMark (S : Finset Square)
    (reference configuration : Cube → Bool) : Cube → Bool :=
  fun c => if squareOfCube c ∈ S then decide (configuration c ≠ reference c) else false

/-- The quotient states with one fixed lifted support and both HMSOS coordinate tests. -/
abbrev HmsosConditionalLocalityPlanarFiberState {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square) :=
  {s : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight //
    quotientFiberDefectSupport (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight s =
        (QuotientAddGroup.mk (s := (periodicFootprintQuotient n Θ₁ Θ₂).periods)) ''
          (S : Set Square) ∧ HMSOSLocalMonotonicity s.val}

/-- The planar states paired with `HmsosConditionalLocalityPlanarFiberState` by the finite chart
equivalence. -/
abbrev HmsosConditionalLocalityPlanarLiftState {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (S : Finset Square) :=
  {σ : Cube → Bool //
    IsAdmissiblePreimage σ (TiltedIsing.columnHeight
      (periodicSortingPlanarReference φ).spin) ∧
    PlaneDiffSupport σ (TiltedIsing.columnHeight
      (periodicSortingPlanarReference φ).spin) = (S : Set Square) ∧
    HMSOSLocalMonotonicity σ}

/-- A quotient state and its planar cut-and-paste lift have the same full spin-change mark
on every coordinate in the finite support. The mark is zero outside that support. -/
theorem hmsosPlanarFiniteCoordinateMark_eq_of_fiberEquiv
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (S : Finset Square)
    (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S)
    (s : HmsosConditionalLocalityPlanarFiberState φ S) :
    hmsosPlanarFiniteCoordinateMark S (sosSpin φ.quotientHeight.val) s.val.val =
      hmsosPlanarFiniteCoordinateMark S
        (periodicSortingPlanarReference φ).spin
        (quotientPlanarHmsosFiberEquiv (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight S hS
          (by
            rw [φ.quotientHeight_spin]
            exact ⟨hmsos_antitone_of_monotone3 φ.sortSpin_monotone 0,
              hmsos_antitone_of_monotone3 φ.sortSpin_monotone 1⟩) s).val := by
  classical
  let hbase : HMSOSLocalMonotonicity (sosSpin φ.quotientHeight.val) := by
    rw [φ.quotientHeight_spin]
    exact ⟨hmsos_antitone_of_monotone3 φ.sortSpin_monotone 0,
      hmsos_antitone_of_monotone3 φ.sortSpin_monotone 1⟩
  let e := quotientPlanarHmsosFiberEquiv (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight S hS hbase
  have href (c : Cube) : sosSpin φ.quotientHeight.val c =
      (periodicSortingPlanarReference φ).spin c := by
    simpa [periodicSortingPlanarReference] using congrFun φ.quotientHeight_spin c
  have heq (c : Cube) (hc : squareOfCube c ∈ S) :
      (e s).val c = s.val.val c := by
    change replaceDefectExterior φ.quotientHeight.val S s.val.val c = s.val.val c
    exact quotientFiber_planarIsolation_agrees
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight S hS
      s.val s.property.1 c (support_mem_nbhd1 S hc)
  change hmsosPlanarFiniteCoordinateMark S
      (sosSpin φ.quotientHeight.val) s.val.val =
    hmsosPlanarFiniteCoordinateMark S
      (periodicSortingPlanarReference φ).spin (e s).val
  funext c
  by_cases hc : squareOfCube c ∈ S
  · simp [hmsosPlanarFiniteCoordinateMark, hc, href c, heq c hc]
  · simp [hmsosPlanarFiniteCoordinateMark, hc]

/-- On a fixed embedded finite support, normalized quotient and planar state laws agree on the
finite-coordinate spin-change mark. The four normalizer facts needed to assemble the whole
radius-truncated carrier remain explicit here; this helper isolates the local bijection and its
exact weight identity but does not prove those global normalizer identities. -/
theorem hmsosConditionalLocality_planarFiniteCoordinateLaw_eq
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (S : Finset Square)
    (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S)
    (hqpos : (∑' s : HmsosConditionalLocalityPlanarFiberState φ S,
      ENNReal.ofReal (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s.val)) ≠ 0)
    (hqtop : (∑' s : HmsosConditionalLocalityPlanarFiberState φ S,
      ENNReal.ofReal (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s.val)) ≠ ⊤)
    (hppos : (∑' s : HmsosConditionalLocalityPlanarLiftState φ S,
      defectBoltzmannWeight β (preimageExcessOn s.val S)) ≠ 0)
    (hptop : (∑' s : HmsosConditionalLocalityPlanarLiftState φ S,
      defectBoltzmannWeight β (preimageExcessOn s.val S)) ≠ ⊤) :
    (PMF.normalize
      (fun s : HmsosConditionalLocalityPlanarFiberState φ S =>
        ENNReal.ofReal (quotientFiberBoltzmannWeight β
          (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s.val)) hqpos hqtop).map
        (fun s => hmsosPlanarFiniteCoordinateMark S
          (sosSpin φ.quotientHeight.val) s.val.val) =
    (PMF.normalize
      (fun s : HmsosConditionalLocalityPlanarLiftState φ S =>
        defectBoltzmannWeight β (preimageExcessOn s.val S)) hppos hptop).map
        (fun s => hmsosPlanarFiniteCoordinateMark S
          (periodicSortingPlanarReference φ).spin s.val) := by
  classical
  let hbase : HMSOSLocalMonotonicity (sosSpin φ.quotientHeight.val) := by
    rw [φ.quotientHeight_spin]
    exact ⟨hmsos_antitone_of_monotone3 φ.sortSpin_monotone 0,
      hmsos_antitone_of_monotone3 φ.sortSpin_monotone 1⟩
  let e := quotientPlanarHmsosFiberEquiv (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight S hS hbase
  have hweight (s : HmsosConditionalLocalityPlanarFiberState φ S) :
      ENNReal.ofReal (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s.val) =
      defectBoltzmannWeight β (preimageExcessOn (e s).val S) := by
    change ENNReal.ofReal (Real.exp (-β *
        (quotientFiberExcess (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight s.val : ℝ))) =
      ENNReal.ofReal (Real.exp (-β * (preimageExcessOn (e s).val S : ℝ)))
    have henergy := quotientPlanarFiberEquiv_excess
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight S hS
      ⟨s.val, s.property.1⟩
    change quotientFiberExcess (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight s.val = preimageExcessOn (e s).val S at henergy
    rw [henergy]
  have hobserve (s : HmsosConditionalLocalityPlanarFiberState φ S) :
      hmsosPlanarFiniteCoordinateMark S
          (sosSpin φ.quotientHeight.val) s.val.val =
        hmsosPlanarFiniteCoordinateMark S
          (periodicSortingPlanarReference φ).spin (e s).val := by
    exact hmsosPlanarFiniteCoordinateMark_eq_of_fiberEquiv φ S hS s
  exact normalizedMarkedLaw_map_eq_of_equiv
    (fun s : HmsosConditionalLocalityPlanarFiberState φ S =>
      ENNReal.ofReal (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight s.val))
    (fun s : HmsosConditionalLocalityPlanarLiftState φ S =>
      defectBoltzmannWeight β (preimageExcessOn s.val S))
    e
    (fun s => hmsosPlanarFiniteCoordinateMark S
      (sosSpin φ.quotientHeight.val) s.val.val)
    (fun s => hmsosPlanarFiniteCoordinateMark S
      (periodicSortingPlanarReference φ).spin s.val)
    hweight hobserve hqpos hqtop hppos hptop

/-- A single embedded chart identifies the normalizers of two finite hard-core gases whose
support families are carried by the chart and its quotient image. The predicate `admissible`
may encode connectedness, pairwise compatibility, and the radius cutoff; `hadmissible` records
that these family conditions are preserved by the common chart. The `weight` identity is the
factorwise local activity identity. This is the finite-family normalizer reindexing needed after
the common chart is constructed (§6.3.1 [`sec:hmsos-reconstruction`]). It does not assert chart
existence. -/
theorem hmsosPlanarChartFamilyNormalizer_eq
    {Q : FiniteTransverseQuotient} (U : Finset Square)
    (hU : EmbeddedSupportChart Q U)
    (admissiblePlanar : Finset (Finset Square) → Prop)
    (admissibleQuotient : Finset (Finset (TransverseQuotientSites Q)) → Prop)
    (hAdmissible : ∀ F : {F : Finset (Finset Square) // ∀ S ∈ F, S ⊆ U},
      admissiblePlanar F.1 ↔
        admissibleQuotient (chartFamilyProject Q F.1))
    (weightPlanar : Finset Square → ENNReal)
    (weightQuotient : Finset (TransverseQuotientSites Q) → ENNReal)
    (hweight : ∀ (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U),
      (∏ D ∈ chartFamilyProject Q F, weightQuotient D) =
        ∏ S ∈ F, weightPlanar S) :
    (∑' F : {F : Finset (Finset Square) //
        (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F},
      ∏ S ∈ F.1, weightPlanar S) =
    ∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
        (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
          admissibleQuotient F},
      ∏ D ∈ F.1, weightQuotient D := by
  classical
  let e :
      {F : Finset (Finset Square) // ∀ S ∈ F, S ⊆ U} ≃
        {F : Finset (Finset (TransverseQuotientSites Q)) //
          ∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))} :=
    chartFamilyEquiv Q U hU.injOn_support
  let e' :
      {F : Finset (Finset Square) //
        (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F} ≃
      {F : Finset (Finset (TransverseQuotientSites Q)) //
        (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
          admissibleQuotient F} := {
    toFun F := by
      let q := e ⟨F.1, F.2.1⟩
      exact ⟨q.1, ⟨q.2, (hAdmissible ⟨F.1, F.2.1⟩).mp F.2.2⟩⟩
    invFun F := by
      let p := e.symm ⟨F.1, F.2.1⟩
      have hchart : chartFamilyProject Q p.1 = F.1 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨F.1, F.2.1⟩)
      exact ⟨p.1, ⟨p.2, (hAdmissible p).mpr (by rw [hchart]; exact F.2.2)⟩⟩
    left_inv F := by
      apply Subtype.ext
      dsimp
      exact congrArg Subtype.val (e.left_inv ⟨F.1, F.2.1⟩)
    right_inv F := by
      apply Subtype.ext
      dsimp
      exact congrArg Subtype.val (e.right_inv ⟨F.1, F.2.1⟩)
  }
  calc
    _ = ∑' F : {F : Finset (Finset Square) //
        (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F},
          ∏ D ∈ (e' F).1, weightQuotient D := by
      apply tsum_congr
      intro F
      change (∏ S ∈ F.1, weightPlanar S) =
        ∏ D ∈ (e' F).1, weightQuotient D
      rw [show (e' F).1 = chartFamilyProject Q F.1 by rfl]
      exact (hweight F.1 F.2.1).symm
    _ = ∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
        (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
          admissibleQuotient F},
          ∏ D ∈ F.1, weightQuotient D :=
      e'.tsum_eq (fun F => ∏ D ∈ F.1, weightQuotient D)

/-- A common-chart equivalence transports the normalized probability law on finite compatible
support families, including any observable preserved by the chart. `Equiv.tsum_eq` reindexes the
support-family partition function and the fiber over each observable value, while `hweight`
preserves each aggregate support activity (§6.3.1 [`sec:hmsos-reconstruction`]). This is the
support-family probability identity; it does not identify the full marked defect-list kernel.
-/
theorem hmsosPlanarChartFamilyProbability_eq
    {Q : FiniteTransverseQuotient} (U : Finset Square)
    (hU : EmbeddedSupportChart Q U)
    (admissiblePlanar : Finset (Finset Square) → Prop)
    (admissibleQuotient : Finset (Finset (TransverseQuotientSites Q)) → Prop)
    (hAdmissible : ∀ F : {F : Finset (Finset Square) // ∀ S ∈ F, S ⊆ U},
      admissiblePlanar F.1 ↔
        admissibleQuotient (chartFamilyProject Q F.1))
    (weightPlanar : Finset Square → ENNReal)
    (weightQuotient : Finset (TransverseQuotientSites Q) → ENNReal)
    (hweight : ∀ (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U),
      (∏ D ∈ chartFamilyProject Q F, weightQuotient D) =
        ∏ S ∈ F, weightPlanar S)
    {γ : Type*} (observePlanar :
      {F : Finset (Finset Square) //
        (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F} → γ)
    (observeQuotient :
      {F : Finset (Finset (TransverseQuotientSites Q)) //
        (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
          admissibleQuotient F} → γ)
    (hobserve : ∀ F : {F : Finset (Finset Square) //
        (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F}, observePlanar F =
      observeQuotient (by
        let p : {F : Finset (Finset Square) // ∀ S ∈ F, S ⊆ U} :=
          ⟨F.1, F.2.1⟩
        let e := chartFamilyEquiv Q U hU.injOn_support
        exact ⟨chartFamilyProject Q F.1,
          ⟨(e p).2, (hAdmissible p).mp F.2.2⟩⟩))
    (hPpos : (∑' F : {F : Finset (Finset Square) //
      (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F},
        ∏ S ∈ F.1, weightPlanar S) ≠ 0)
    (hPtop : (∑' F : {F : Finset (Finset Square) //
      (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F},
        ∏ S ∈ F.1, weightPlanar S) ≠ ⊤)
    (hQpos : (∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
      (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
        admissibleQuotient F},
        ∏ D ∈ F.1, weightQuotient D) ≠ 0)
    (hQtop : (∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
      (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
        admissibleQuotient F},
        ∏ D ∈ F.1, weightQuotient D) ≠ ⊤) :
    (PMF.normalize
      (fun F : {F : Finset (Finset Square) //
        (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F} =>
          ∏ S ∈ F.1, weightPlanar S) hPpos hPtop).map observePlanar =
    (PMF.normalize
      (fun F : {F : Finset (Finset (TransverseQuotientSites Q)) //
        (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
          admissibleQuotient F} =>
          ∏ D ∈ F.1, weightQuotient D) hQpos hQtop).map observeQuotient := by
  classical
  let eBase := chartFamilyEquiv Q U hU.injOn_support
  let e :
      {F : Finset (Finset Square) //
        (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F} ≃
      {F : Finset (Finset (TransverseQuotientSites Q)) //
        (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
          admissibleQuotient F} := {
    toFun F := by
      let q := eBase ⟨F.1, F.2.1⟩
      exact ⟨q.1, ⟨q.2, (hAdmissible ⟨F.1, F.2.1⟩).mp F.2.2⟩⟩
    invFun F := by
      let p := eBase.symm ⟨F.1, F.2.1⟩
      have hchart : chartFamilyProject Q p.1 = F.1 :=
        congrArg Subtype.val (eBase.apply_symm_apply ⟨F.1, F.2.1⟩)
      exact ⟨p.1, ⟨p.2, (hAdmissible p).mpr (by rw [hchart]; exact F.2.2)⟩⟩
    left_inv F := by
      apply Subtype.ext
      dsimp
      exact congrArg Subtype.val (eBase.left_inv ⟨F.1, F.2.1⟩)
    right_inv F := by
      apply Subtype.ext
      dsimp
      exact congrArg Subtype.val (eBase.right_inv ⟨F.1, F.2.1⟩)
  }
  have hweight' (F : {F : Finset (Finset Square) //
      (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F}) :
      (∏ S ∈ F.1, weightPlanar S) =
        ∏ D ∈ (e F).1, weightQuotient D := by
    change (∏ S ∈ F.1, weightPlanar S) =
      ∏ D ∈ chartFamilyProject Q F.1, weightQuotient D
    exact (hweight F.1 F.2.1).symm
  have hobserve' (F : {F : Finset (Finset Square) //
      (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F}) :
      observePlanar F = observeQuotient (e F) := by
    exact hobserve F
  exact normalizedMarkedLaw_map_eq_of_equiv
    (fun F : {F : Finset (Finset Square) //
      (∀ S ∈ F, S ⊆ U) ∧ admissiblePlanar F} =>
        ∏ S ∈ F.1, weightPlanar S)
    (fun F : {F : Finset (Finset (TransverseQuotientSites Q)) //
      (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods))) ∧
        admissibleQuotient F} =>
        ∏ D ∈ F.1, weightQuotient D)
    e observePlanar observeQuotient hweight' hobserve' hPpos hPtop hQpos hQtop

/-- For one common embedded chart `U`, the actual planar and quotient hard-core normalizers
agree after transporting every support, compatibility test, and factor activity through the
same chart. Each candidate support is required to lie in `U`; this is the family-level identity
used when a single chart contains the entire radius cutoff (§6.3.1 [`sec:hmsos-reconstruction`]). Chart existence is a separate geometric obligation. -/
theorem hmsosPlanarSupportFamiliesNormalizer_eq
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂) (β : ℝ)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U) :
    (∑' F : {F : Finset (Finset Square) //
        (∀ S ∈ F, S ⊆ U) ∧
          (∀ S ∈ F, IsPlanarDefectSupport S) ∧
          (∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ footprintIncompatible S T)},
      ∏ S ∈ F.1, hmsosDefectActivity (periodicSortingPlanarReference φ) β S) =
    ∑' F : {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) //
        (∀ D ∈ F, D ⊆ U.image (QuotientAddGroup.mk
          (s := (periodicFootprintQuotient n Θ₁ Θ₂).periods))) ∧
          (∀ D ∈ F, PeriodicSupportConnected D) ∧
          (∀ D ∈ F, ∀ E ∈ F, D ≠ E → periodicMixedCompatible D E)},
      ∏ D ∈ F.1, periodicHmsosDefectActivity φ β D := by
  let admissiblePlanar : Finset (Finset Square) → Prop := fun F =>
    (∀ S ∈ F, IsPlanarDefectSupport S) ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → ¬ footprintIncompatible S T)
  let admissibleQuotient : Finset (Finset (TransverseTorus n Θ₁ Θ₂)) → Prop := fun F =>
    (∀ D ∈ F, PeriodicSupportConnected D) ∧
      (∀ D ∈ F, ∀ E ∈ F, D ≠ E → periodicMixedCompatible D E)
  have hAdmissible : ∀ F : {F : Finset (Finset Square) // ∀ S ∈ F, S ⊆ U},
      admissiblePlanar F.1 ↔
        admissibleQuotient
          (chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F.1) := by
    intro F
    constructor
    · rintro ⟨hconn, hcompat⟩
      constructor
      · exact (chartFamilyProject_connected_iff U hU F.1 F.2).mpr hconn
      · exact (chartFamilyProject_compatible_iff U hU F.1 F.2).mpr hcompat
    · rintro ⟨hconn, hcompat⟩
      constructor
      · exact (chartFamilyProject_connected_iff U hU F.1 F.2).mp hconn
      · exact (chartFamilyProject_compatible_iff U hU F.1 F.2).mp hcompat
  have hweight : ∀ (F : Finset (Finset Square)) (hF : ∀ S ∈ F, S ⊆ U),
      (∏ D ∈ chartFamilyProject (periodicFootprintQuotient n Θ₁ Θ₂) F,
        periodicHmsosDefectActivity φ β D) =
      ∏ S ∈ F, hmsosDefectActivity (periodicSortingPlanarReference φ) β S := by
    intro F hF
    exact periodicHmsosDefectActivity_chartFamily_prod φ β U hU F hF
  exact hmsosPlanarChartFamilyNormalizer_eq U hU admissiblePlanar admissibleQuotient
      hAdmissible
      (hmsosDefectActivity (periodicSortingPlanarReference φ) β)
      (periodicHmsosDefectActivity φ β) hweight

end TiltedIsing.Impl.Hmsos

end
