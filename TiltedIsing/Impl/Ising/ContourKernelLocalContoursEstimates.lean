-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelLocalContours
public import TiltedIsing.Impl.Ising.ContourKernelRestrictedGasTV
public import TiltedIsing.Impl.Ising.IsingContourKernelPathWeightNode

import Mathlib.Tactic

/-! # Exponential comparison for local contour coordinates

The finite contour-coordinate laws obey the same alternating-path tail estimate as the spin
windows (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

private theorem localContourGasAllowedPair_finite
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S T : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    Finite (GasAllowedPair
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let f₁ : GasAllowedFamily (G := G) (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) →
      S.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have hf₁ : Function.Injective f₁ := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : S.powerset => X.val) h
  let f₂ : GasAllowedFamily (G := G) (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)) →
      T.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have hf₂ : Function.Injective f₂ := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : T.powerset => X.val) h
  letI : Finite (GasAllowedFamily (G := G) (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    Finite.of_injective f₁ hf₁
  letI : Finite (GasAllowedFamily (G := G) (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    Finite.of_injective f₂ hf₂
  exact inferInstance

private theorem finiteEvent_tsum_real_le_of_ennreal
    {α : Type*} [Fintype α] (eventENN : α → ENNReal) (eventReal : α → ℝ)
    (t : ℝ) (hvalue : ∀ a, eventReal a = (eventENN a).toReal)
    (hfinite : ∀ a, eventENN a ≠ ⊤)
    (hbound : (∑' a, eventENN a) ≤ ENNReal.ofReal t) (ht : 0 ≤ t) :
    (∑' a, eventReal a) ≤ t := by
  have hsum : (∑' a, eventReal a) = (∑' a, eventENN a).toReal := by
    calc
      _ = ∑ a, eventReal a := by rw [tsum_fintype]
      _ = ∑ a, (eventENN a).toReal := by
        apply Finset.sum_congr rfl
        intro a ha
        exact hvalue a
      _ = (∑ a, eventENN a).toReal := by
        rw [ENNReal.toReal_sum]
        intro a ha
        exact hfinite a
      _ = (∑' a, eventENN a).toReal := by rw [tsum_fintype]
  calc
    _ = (∑' a, eventENN a).toReal := hsum
    _ ≤ (ENNReal.ofReal t).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = t := ENNReal.toReal_ofReal ht

private theorem matchingSectorSimplePathRadiusBound :
    ∃ β₀ C : ℝ, 0 < β₀ ∧ 0 < C ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (S U : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (hUS : U ⊆ S)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (r : ℕ),
            matchingSectorContoursNear n Θ₁ Θ₂ M S A r = U →
            Summable (fun j => simpleContourPathLevel β S A
              {γ : S | γ.val ∉ U} j) ∧
              (∑' j, simpleContourPathLevel β S A
                {γ : S | γ.val ∉ U} j) ≤
                Real.exp (-(7 / 240 : ℝ) * β * r) * (C * (A.card : ℝ)) := by
  obtain ⟨βpath, Bpath, cpath, hβpath, hBpath, hcpath, hbound⟩ :=
    isingContourKernel_pathWeightBound
  refine ⟨2 * βpath, 2 * Bpath, by positivity, by positivity, ?_⟩
  intro β hβ n Θ₁ Θ₂ M S U hUS A reference r hnear
  have hβhalf : βpath ≤ β / 2 := by nlinarith
  have hβfull : βpath ≤ β := by linarith [hβhalf]
  have hβnonneg : 0 ≤ β := by nlinarith [hβhalf]
  obtain ⟨κ, hκ, hκ', hbody⟩ := hbound β hβfull
  obtain ⟨_, hsummable, _⟩ := hbody n Θ₁ Θ₂ M S U hUS A reference
  obtain ⟨κhalf, hκhalf, hκhalf', hbodyhalf⟩ := hbound (β / 2) hβhalf
  obtain ⟨_, _, hpathHalf⟩ := hbodyhalf n Θ₁ Θ₂ M S U hUS A reference
  have hscale := simpleContourPathDataTransferWeight_tsum_le_radiusFactor
    M S A r β hβnonneg
  rw [hnear] at hscale
  refine ⟨hsummable, ?_⟩
  have hhalfBound :
      (∑' j, simpleContourPathLevel (β / 2) S A {γ : S | γ.val ∉ U} j) ≤
        2 * Bpath * (A.card : ℝ) := by
    have hden : 0 < 1 - κhalf := by linarith
    have hcontract : 1 ≤ 2 * (1 - κhalf) := by linarith
    have hnum : 0 ≤ Bpath * (A.card : ℝ) * Real.exp (-cpath * (β / 2)) := by
      positivity
    have hfrac : Bpath * (A.card : ℝ) * Real.exp (-cpath * (β / 2)) /
        (1 - κhalf) ≤ 2 * (Bpath * (A.card : ℝ) * Real.exp (-cpath * (β / 2))) := by
      apply (div_le_iff₀ hden).2
      nlinarith [mul_le_mul_of_nonneg_left hcontract hnum]
    have hexp : Real.exp (-cpath * (β / 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hcpath])
    calc
      _ ≤ Bpath * (A.card : ℝ) * Real.exp (-cpath * (β / 2)) /
          (1 - κhalf) := hpathHalf
      _ ≤ 2 * (Bpath * (A.card : ℝ) * Real.exp (-cpath * (β / 2))) := hfrac
      _ ≤ 2 * Bpath * (A.card : ℝ) := by
        have hcoeff : 0 ≤ 2 * Bpath * (A.card : ℝ) := by positivity
        calc
          2 * (Bpath * (A.card : ℝ) * Real.exp (-cpath * (β / 2))) =
              (2 * Bpath * (A.card : ℝ)) * Real.exp (-cpath * (β / 2)) := by ring
          _ ≤ (2 * Bpath * (A.card : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp hcoeff
          _ = 2 * Bpath * (A.card : ℝ) := by ring
  calc
    _ ≤ Real.exp (-(7 / 240 : ℝ) * β * r) *
        (∑' j, simpleContourPathLevel (β / 2) S A {γ : S | γ.val ∉ U} j) := hscale
    _ ≤ Real.exp (-(7 / 240 : ℝ) * β * r) * (2 * Bpath * (A.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hhalfBound (Real.exp_pos _).le
    _ = Real.exp (-(7 / 240 : ℝ) * β * r) * ((2 * Bpath) * (A.card : ℝ)) := by ring

private theorem simpleContourPathLevel_nonneg_here
    {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (R : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (E : Set S) (j : ℕ) :
    0 ≤ simpleContourPathLevel β S R E j := by
  have hT (i j : S) : 0 ≤ contourTransfer β S i j := by
    unfold contourTransfer
    split_ifs
    · dsimp [contourPathActivity, activity]
      positivity
    · exact le_rfl
  have hw (i : S) : 0 ≤ contourPathActivity β i.val := by
    dsimp [contourPathActivity, activity]
    positivity
  have hroot : ∀ (n : ℕ) (color : Fin 2) (i : S)
      (p : ContourContinuation S n),
      IsSimpleContourPath S R E n color i p →
      ∃ v ∈ R, filling i.val v = true := by
    intro n color i p hp
    exact hp.2.2.2.1
  unfold simpleContourPathLevel
  exact (filteredContourPathLevel_le (contourTransfer β S)
    (fun i : S => contourPathActivity β i.val)
    (fun v i => filling i.val v = true) R
    (IsSimpleContourPath S R E) hT hw hroot j).1

private theorem matchingSectorRemovedProbability_le_pathSeries
    {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (R : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (S U : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (hUS : U ⊆ S)
    (hβ : 0 ≤ β)
    (hsummable : Summable (fun j => simpleContourPathLevel β S R
      {γ : S | γ.val ∉ U} j)) :
    (∑' p : GasAllowedPair (G := cylinderContourGas
        (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M))
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)),
      if removedComponentEvent (G := cylinderContourGas
          (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M))
          (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
          (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (contourWindowTypes R) p then
        pairProbability
          (ContourGas.finiteLaw (G := cylinderContourGas
            (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M))
            (contourBoltzmannActivity β) S)
          (ContourGas.finiteLaw (G := cylinderContourGas
            (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M))
            (contourBoltzmannActivity β) U) p else 0) ≤
      ∑' j, simpleContourPathLevel β S R {γ : S | γ.val ∉ U} j := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let π := ContourGas.finiteLaw (G := G) z S
  let ρ := ContourGas.finiteLaw (G := G) z U
  have hpathNonneg : 0 ≤ ∑' j, simpleContourPathLevel β S R
      {γ : S | γ.val ∉ U} j :=
    tsum_nonneg (fun j => simpleContourPathLevel_nonneg_here β M S R
      {γ : S | γ.val ∉ U} j)
  have hremovedEN := ContourGas.removedComponentEvent_mass_le_pathLevel_tsum
    β hβ S U hUS R π ρ hsummable
  letI : Finite (GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (U : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    localContourGasAllowedPair_finite M S U
  letI : Fintype (GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (U : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Fintype.ofFinite _
  let eventENN : GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → ENNReal := fun p =>
    if removedComponentEvent (G := G)
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (contourWindowTypes R) p then
      ContourGas.lawPMF π p.1 * ContourGas.lawPMF ρ p.2 else 0
  let eventReal : GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → ℝ := fun p =>
    if removedComponentEvent (G := G)
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (contourWindowTypes R) p then
      ContourGas.pairProbability π ρ p else 0
  have hEventReal : (∑' p, eventReal p) ≤
      ∑' j, simpleContourPathLevel β S R {γ : S | γ.val ∉ U} j := by
    apply finiteEvent_tsum_real_le_of_ennreal eventENN eventReal _ ?_ ?_
      hremovedEN hpathNonneg
    · intro p
      by_cases he : removedComponentEvent (G := G)
          (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
          (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (contourWindowTypes R) p
      · simp [eventReal, eventENN, he, ContourGas.pairProbability,
          ContourGas.probability, ENNReal.toReal_mul]
      · simp [eventReal, eventENN, he]
    · intro p
      by_cases he : removedComponentEvent (G := G)
          (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
          (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (contourWindowTypes R) p
      · simp only [eventENN, if_pos he]
        exact ENNReal.mul_ne_top ((ContourGas.lawPMF π).apply_ne_top _)
          ((ContourGas.lawPMF ρ).apply_ne_top _)
      · simp [eventENN, he]
  simpa only [eventReal] using hEventReal

private theorem contourIndicatorWindowTV_le_eventProbabilityBound
    {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L U : Set G.Carrier}
    (hUL : U ⊆ L) (π : ContourGas.Law z L) (ρ : ContourGas.Law z U)
    (A : Finset G.Carrier) (R : Set G.Carrier) (hAR : (A : Set G.Carrier) ⊆ R)
    (K : ℝ)
    (hEvent : (∑' p : GasAllowedPair (G := G) L U,
      if removedComponentEvent L U R p then pairProbability π ρ p else 0) ≤ K) :
    contourGasIndicatorWindowTV π ρ A ≤ ((2 : ℝ) ^ A.card) * K := by
  have hTV := @contourGasIndicatorWindowTV_le_root_cover G z L U hUL π ρ A R hAR
  have hcard : (Fintype.card (A → Bool) : ℝ) = (2 : ℝ) ^ A.card := by
    simp [Fintype.card_fun, Fintype.card_coe]
  calc
    _ ≤ (Fintype.card (A → Bool) : ℝ) * K :=
      hTV.trans (mul_le_mul_of_nonneg_left hEvent (Nat.cast_nonneg _))
    _ = (2 : ℝ) ^ A.card * K := by rw [hcard]

theorem matchingSectorCutoffContourWindowTV_local :
    ∃ β₀ B : ℝ, 0 < β₀ ∧ 0 < B ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) (r m : ℕ),
          let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)
          let z := contourBoltzmannActivity β
          let S := matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference
          let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference
            (contourWindowRootCubes A) r
          U ⊆ S →
          contourGasIndicatorWindowTV
            (ContourGas.finiteLaw (G := G) z S)
            (ContourGas.finiteLaw (G := G) z U) A ≤
          ((2 : ℝ) ^ A.card) *
              (B * ((contourWindowRootCubes A).card : ℝ) *
                Real.exp (-(7 / 240 : ℝ) * β * r)) := by
  obtain ⟨βtail, Ctail, hβtail, hCtail, htail⟩ :=
    matchingSectorSimplePathRadiusBound
  refine ⟨βtail, Ctail, hβtail, hCtail, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A r m G z S U hUS
  let R := contourWindowRootCubes A
  have hβnonneg : 0 ≤ β := by linarith
  have hnear : matchingSectorContoursNear n Θ₁ Θ₂ M S
      (R) r = U := by
    change matchingSectorContoursNear n Θ₁ Θ₂ M
      (matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference) R r =
      matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference R r
    exact matchingSectorContoursNear_fixedInterfaceCutoff_eq
      n Θ₁ Θ₂ M reference R r m hUS
  obtain ⟨hsummable, hseriesBound⟩ := htail β hβ n Θ₁ Θ₂ M S U hUS R reference r hnear
  have hroot : (A : Set (MatchingSectorContour n Θ₁ Θ₂ M)) ⊆ contourWindowTypes R := by
    change (A : Set (MatchingSectorContour n Θ₁ Θ₂ M)) ⊆
      contourWindowTypes (contourWindowRootCubes A)
    intro γ hγ
    exact contour_mem_windowTypes_rootCubes A hγ
  let π := ContourGas.finiteLaw (G := G) z S
  let ρ := ContourGas.finiteLaw (G := G) z U
  have hprob := matchingSectorRemovedProbability_le_pathSeries
    β M A R S U hUS hβnonneg hsummable
  have hEventBound :
      (∑' p : GasAllowedPair (G := G)
          (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
          (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)),
        if removedComponentEvent (G := G)
            (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (U : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (contourWindowTypes R) p then
          ContourGas.pairProbability π ρ p else 0) ≤
        Ctail * (R.card : ℝ) * Real.exp (-(7 / 240 : ℝ) * β * r) := by
    calc
      _ ≤ Real.exp (-(7 / 240 : ℝ) * β * r) *
          (Ctail * (R.card : ℝ)) := hprob.trans hseriesBound
      _ = _ := by ring
  have hUSset : (U : Set (MatchingSectorContour n Θ₁ Θ₂ M)) ⊆
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) := by
    intro γ hγ
    exact hUS hγ
  have hTV := contourIndicatorWindowTV_le_eventProbabilityBound
    hUSset π ρ A (contourWindowTypes R) hroot
    (Ctail * (R.card : ℝ) * Real.exp (-(7 / 240 : ℝ) * β * r)) hEventBound
  exact hTV

end TiltedIsing.Impl.Ising
end
