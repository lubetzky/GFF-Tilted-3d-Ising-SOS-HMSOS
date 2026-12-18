-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelMixingTV
public import TiltedIsing.Impl.Ising.IsingContourKernelPathWeightNode

import Mathlib.Tactic

/-! # Switching for the union of separated contour windows

The removed-path estimate can be applied with either of the two starting sets. This yields the
joint-window switching bound for the gas restricted to the union of the two local contour
classes (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private theorem matchingSectorUnionRemovedPath_mass_ge_radius
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A B W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hW : W ⊆ A ∪ B)
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hScompat : ∀ γ ∈ S,
      matchingSectorContourCompatibleWithReference reference γ)
    (d : SimpleContourPathData S W
      {γ : S | γ.val ∉
        (matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ∪
          matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r)}) :
    r ≤ 15 * simpleContourPathDataMass d := by
  let UA := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  let UB := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
  rcases d with ⟨len, color, initial, continuation, hsimple⟩
  rcases hsimple with ⟨hlen, hnodup, hchain, hroot, hremoved, hcolor⟩
  let endpoint := contourContinuationLast len.val initial continuation
  have hnotUnion : endpoint.val ∉ UA ∪ UB := by
    simpa [endpoint, UA, UB] using hremoved
  obtain ⟨v, hv, hfill⟩ := hroot
  rcases Finset.mem_union.mp (hW hv) with hvA | hvB
  · have hnotUA : endpoint.val ∉ UA := by
      intro he
      exact hnotUnion (Finset.mem_union.mpr (Or.inl he))
    have hnotLocalA : endpoint.val ∉ matchingSectorLocalContours n Θ₁ Θ₂ M A r := by
      intro hlocal
      have hfin : endpoint.val ∈ matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r :=
        (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r endpoint.val).mpr hlocal
      have hUA : endpoint.val ∈ UA :=
        Finset.mem_filter.mpr ⟨hfin, hScompat endpoint.val endpoint.property⟩
      exact hnotUA hUA
    have hcut : ¬ matchingSectorContourHat n Θ₁ Θ₂ M endpoint.val ⊆
        matchingSectorWindowNeighborhood n Θ₁ Θ₂ M A r := by
      intro h
      exact hnotLocalA h
    have hremovedA : endpoint ∈
        {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r} := by
      change endpoint.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r
      simpa [matchingSectorContoursNear, hcut]
    let dA : SimpleContourPathData S A
        {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S A r} :=
      ⟨len, color, initial, continuation,
        ⟨hlen, hnodup, hchain, ⟨v, hvA, hfill⟩, hremovedA, hcolor⟩⟩
    have hmass := simpleContourPathDataMass_ge_radius_of_removedEndpoint M S A r dA
    simpa [dA, simpleContourPathDataMass] using hmass
  · have hnotUB : endpoint.val ∉ UB := by
      intro he
      exact hnotUnion (Finset.mem_union.mpr (Or.inr he))
    have hnotLocalB : endpoint.val ∉ matchingSectorLocalContours n Θ₁ Θ₂ M B r := by
      intro hlocal
      have hfin : endpoint.val ∈ matchingSectorLocalContourFinset n Θ₁ Θ₂ M B r :=
        (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M B r endpoint.val).mpr hlocal
      have hUB : endpoint.val ∈ UB :=
        Finset.mem_filter.mpr ⟨hfin, hScompat endpoint.val endpoint.property⟩
      exact hnotUB hUB
    have hcut : ¬ matchingSectorContourHat n Θ₁ Θ₂ M endpoint.val ⊆
        matchingSectorWindowNeighborhood n Θ₁ Θ₂ M B r := by
      intro h
      exact hnotLocalB h
    have hremovedB : endpoint ∈
        {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S B r} := by
      change endpoint.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S B r
      simpa [matchingSectorContoursNear, hcut]
    let dB : SimpleContourPathData S B
        {γ : S | γ.val ∉ matchingSectorContoursNear n Θ₁ Θ₂ M S B r} :=
      ⟨len, color, initial, continuation,
        ⟨hlen, hnodup, hchain, ⟨v, hvB, hfill⟩, hremovedB, hcolor⟩
      ⟩
    have hmass := simpleContourPathDataMass_ge_radius_of_removedEndpoint M S B r dB
    simpa [dB, simpleContourPathDataMass] using hmass

/-- Reweighting a removed path pays the radius when its terminal type lies outside both
fixed-reference local contour classes. -/
private theorem matchingSectorUnionPathLevel_radiusFactor
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A B W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hW : W ⊆ A ∪ B)
    (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hScompat : ∀ γ ∈ S,
      matchingSectorContourCompatibleWithReference reference γ)
    (β : ℝ) (hβ : 0 ≤ β) :
    let UA := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
    let UB := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
    (∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ (UA ∪ UB)} j) ≤
      Real.exp (-(7 / 240 : ℝ) * β * r) *
        ∑' j, simpleContourPathLevel (β / 2) S W
          {γ : S | γ.val ∉ (UA ∪ UB)} j := by
  dsimp
  let removed : Set {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S} :=
    {γ | γ.val ∉
      (matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ∪
        matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r)}
  rw [← simpleContourPathDataTransferWeight_sum_eq_tsum S W removed β,
    ← simpleContourPathDataTransferWeight_sum_eq_tsum S W removed (β / 2)]
  calc
    (∑ d : SimpleContourPathData S W removed,
        simpleContourPathDataTransferWeight β d) ≤
      ∑ d : SimpleContourPathData S W removed,
        Real.exp (-(7 / 240 : ℝ) * β * r) *
          simpleContourPathDataTransferWeight (β / 2) d := by
      apply Finset.sum_le_sum
      intro d hd
      have hm := matchingSectorUnionRemovedPath_mass_ge_radius
        n Θ₁ Θ₂ M reference A B W r hW S hScompat d
      have hmass : (r : ℝ) ≤ 15 * (simpleContourPathDataMass d : ℝ) := by
        exact_mod_cast hm
      have hcoeff : (7 / 240 : ℝ) * β * (r : ℝ) ≤
          (7 / 16 : ℝ) * β * (simpleContourPathDataMass d : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hmass
          (show 0 ≤ (7 / 240 : ℝ) * β by positivity)
        nlinarith
      have harg : -(7 / 8 : ℝ) * β * (simpleContourPathDataMass d : ℝ) ≤
          (-(7 / 240 : ℝ) * β * r) +
            (-(7 / 8 : ℝ) * (β / 2) * (simpleContourPathDataMass d : ℝ)) := by
        nlinarith
      rw [simpleContourPathDataTransferWeight_eq_exp_mass,
        simpleContourPathDataTransferWeight_eq_exp_mass]
      calc
        Real.exp (-(7 / 8 : ℝ) * β * (simpleContourPathDataMass d : ℝ)) ≤
            Real.exp ((-(7 / 240 : ℝ) * β * r) +
              (-(7 / 8 : ℝ) * (β / 2) * (simpleContourPathDataMass d : ℝ))) :=
          Real.exp_le_exp.mpr harg
        _ = Real.exp (-(7 / 240 : ℝ) * β * r) *
            Real.exp (-(7 / 8 : ℝ) * (β / 2) *
              (simpleContourPathDataMass d : ℝ)) := by rw [Real.exp_add]
    _ = Real.exp (-(7 / 240 : ℝ) * β * r) *
        (∑ d : SimpleContourPathData S W removed,
          simpleContourPathDataTransferWeight (β / 2) d) := by
      rw [← Finset.mul_sum]

private theorem matchingSectorMixingGasAllowedPairFinite
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S T : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
    Finite (ContourGas.GasAllowedPair
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := by
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let encS : ContourGas.GasAllowedFamily (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → S.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  let encT : ContourGas.GasAllowedFamily (G := G)
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → T.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have hS : Function.Injective encS := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : S.powerset => X.val) h
  have hT : Function.Injective encT := by
    intro F H h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : T.powerset => X.val) h
  letI : Finite (ContourGas.GasAllowedFamily (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Finite.of_injective encS hS
  letI : Finite (ContourGas.GasAllowedFamily (G := G)
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Finite.of_injective encT hT
  exact inferInstance

private theorem matchingSectorMixingPathLevel_nonneg
    {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (β : ℝ) (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
    (removed : Set S) (j : ℕ) :
    0 ≤ simpleContourPathLevel β S A removed j := by
  unfold simpleContourPathLevel filteredContourPathLevel
  apply Finset.sum_nonneg
  intro color hc
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro p hp
  split_ifs
  · exact mul_nonneg (by dsimp [contourPathActivity, activity]; positivity)
      (contourContinuationWeight_nonneg (contourTransfer β S)
        (fun γ δ => by
          dsimp [contourTransfer]
          split_ifs
          · dsimp [contourPathActivity, activity]
            positivity
          · exact le_rfl) j i p)
  · exact le_rfl

/-- Switching from a finite compatible contour family to the union of the two local gases has
an error proportional to the starting window, with the exponential radius loss from the path
mass estimate. -/
theorem matchingSectorFixedReferenceUnionLocalGasTV
    :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
        (A B W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
        (hW : W ⊆ A ∪ B) (r : ℕ)
        (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
        (hScompat : ∀ γ ∈ S,
          matchingSectorContourCompatibleWithReference reference γ)
        (hA : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆ S)
        (hB : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r ⊆ S),
        let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M)
        let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
          contourBoltzmannActivity β
        let UA := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
        let UB := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
        let T : Finset (MatchingSectorContour n Θ₁ Θ₂ M) := UA ∪ UB
        let π := ContourGas.finiteLaw (G := G) z S
        let ρ := ContourGas.finiteLaw (G := G) z T
        contourWindowTV π ρ reference W ≤
          C * (W.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨βpath, Bpath, cpath, hβpath, hBpath, hcpath, hbound⟩ :=
    isingContourKernel_pathWeightBound
  refine ⟨2 * βpath, 2 * Bpath, 7 / 240, by positivity, by positivity,
    by norm_num, ?_⟩
  intro β hβ
  intro n Θ₁ Θ₂ M reference A B W hW r S hScompat hA hB
  have hβlarge : βpath ≤ β := by nlinarith
  have hβhalf : βpath ≤ β / 2 := by nlinarith
  have hβnonneg : 0 ≤ β := by nlinarith [hβpath]
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let UA := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  let UB := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
  let T : Finset (MatchingSectorContour n Θ₁ Θ₂ M) := UA ∪ UB
  let π := ContourGas.finiteLaw (G := G) z S
  let ρ := ContourGas.finiteLaw (G := G) z T
  have hT : T ⊆ S := Finset.union_subset hA hB
  obtain ⟨κ, hκ, hκ', hbody⟩ := hbound β hβlarge
  obtain ⟨htv, hsummable, hpath⟩ := hbody n Θ₁ Θ₂ M S T hT W reference
  obtain ⟨κhalf, hκhalf, hκhalf', hbodyhalf⟩ := hbound (β / 2) hβhalf
  obtain ⟨_, hsummableHalf, hpathHalf⟩ :=
    hbodyhalf n Θ₁ Θ₂ M S T hT W reference
  have hscale := matchingSectorUnionPathLevel_radiusFactor
    n Θ₁ Θ₂ M reference A B W r hW S hScompat β hβnonneg
  have hlevelNonneg (j : ℕ) :
      0 ≤ simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j :=
    matchingSectorMixingPathLevel_nonneg β S W {γ : S | γ.val ∉ T} j
  have hpathNonneg : 0 ≤ ∑' j, simpleContourPathLevel β S W
      {γ : S | γ.val ∉ T} j := tsum_nonneg hlevelNonneg
  have hremovedEN := ContourGas.removedComponentEvent_mass_le_pathLevel_tsum
    β hβnonneg S T hT W π ρ hsummable
  have hhalfBound :
      (∑' j, simpleContourPathLevel (β / 2) S W {γ : S | γ.val ∉ T} j) ≤
        2 * Bpath * (W.card : ℝ) := by
    have hden : 0 < 1 - κhalf := by linarith
    have hcontract : 1 ≤ 2 * (1 - κhalf) := by linarith
    have hnum : 0 ≤ Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2)) := by
      positivity
    have hfrac : Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2)) /
        (1 - κhalf) ≤ 2 * (Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2))) := by
      apply (div_le_iff₀ hden).2
      nlinarith [mul_le_mul_of_nonneg_left hcontract hnum]
    have hexp : Real.exp (-cpath * (β / 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hcpath])
    calc
      _ ≤ Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2)) /
          (1 - κhalf) := hpathHalf
      _ ≤ 2 * (Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2))) := hfrac
      _ = (2 * Bpath * (W.card : ℝ)) * Real.exp (-cpath * (β / 2)) := by ring
      _ ≤ 2 * Bpath * (W.card : ℝ) := by
        have hcoeff : 0 ≤ 2 * Bpath * (W.card : ℝ) := by positivity
        calc
          (2 * Bpath * (W.card : ℝ)) * Real.exp (-cpath * (β / 2)) ≤
              (2 * Bpath * (W.card : ℝ)) * 1 := mul_le_mul_of_nonneg_left hexp hcoeff
          _ = 2 * Bpath * (W.card : ℝ) := by ring
  have hseries :
      (∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j) ≤
        Real.exp (-(7 / 240 : ℝ) * β * r) *
          (∑' j, simpleContourPathLevel (β / 2) S W
            {γ : S | γ.val ∉ T} j) := hscale
  have hseriesBound :
      (∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j) ≤
        Real.exp (-(7 / 240 : ℝ) * β * r) * (2 * Bpath * (W.card : ℝ)) :=
    hseries.trans (mul_le_mul_of_nonneg_left hhalfBound (Real.exp_pos _).le)
  letI : Finite (ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    matchingSectorMixingGasAllowedPairFinite n Θ₁ Θ₂ M S T
  letI : Fintype (ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Fintype.ofFinite _
  let eventENN : ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → ENNReal := fun p =>
    if ContourGas.removedComponentEvent (G := G)
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (contourWindowTypes W) p then
      ContourGas.lawPMF π p.1 * ContourGas.lawPMF ρ p.2 else 0
  let eventReal : ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → ℝ := fun p =>
    if ContourGas.removedComponentEvent (G := G)
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (contourWindowTypes W) p then ContourGas.pairProbability π ρ p else 0
  have heventSum : (∑' p, eventReal p) = (∑' p, eventENN p).toReal := by
    calc
      _ = ∑ p, eventReal p := by rw [tsum_fintype]
      _ = ∑ p, (eventENN p).toReal := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases he : ContourGas.removedComponentEvent (G := G)
            (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (contourWindowTypes W) p
        · simp [eventReal, eventENN, he, ContourGas.pairProbability,
            ContourGas.probability, ENNReal.toReal_mul]
        · simp [eventReal, eventENN, he]
      _ = (∑ p, eventENN p).toReal := by
        rw [ENNReal.toReal_sum]
        intro p hp
        by_cases he : ContourGas.removedComponentEvent (G := G)
            (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (contourWindowTypes W) p
        · simp only [eventENN, if_pos he]
          exact ENNReal.mul_ne_top ((ContourGas.lawPMF π).apply_ne_top _)
            ((ContourGas.lawPMF ρ).apply_ne_top _)
        · simp [eventENN, he]
      _ = (∑' p, eventENN p).toReal := by rw [tsum_fintype]
  have hEventReal : (∑' p, eventReal p) ≤
      ∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j := by
    calc
      _ = (∑' p, eventENN p).toReal := heventSum
      _ ≤ (ENNReal.ofReal (∑' j, simpleContourPathLevel β S W
          {γ : S | γ.val ∉ T} j)).toReal :=
        ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hremovedEN
      _ = _ := ENNReal.toReal_ofReal hpathNonneg
  have hresult : contourWindowTV π ρ reference W ≤
      2 * Bpath * (W.card : ℝ) * Real.exp (-(7 / 240 : ℝ) * β * r) := by
    calc
      contourWindowTV π ρ reference W ≤ ∑' p, eventReal p := htv
      _ ≤ ∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j := hEventReal
      _ ≤ Real.exp (-(7 / 240 : ℝ) * β * r) *
          (2 * Bpath * (W.card : ℝ)) := hseriesBound
      _ = 2 * Bpath * (W.card : ℝ) *
          Real.exp (-(7 / 240 : ℝ) * β * r) := by ring
  simpa [G, z, UA, UB, T, π, ρ] using hresult

/- Statement — `matchingSectorFixedReferenceUnionLocalGasTV`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceUnionLocalGasTV
    :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
        (A B W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
        (hW : W ⊆ A ∪ B) (r : ℕ)
        (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
        (hScompat : ∀ γ ∈ S,
          matchingSectorContourCompatibleWithReference reference γ)
        (hA : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆ S)
        (hB : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r ⊆ S),
        let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M)
        let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
          contourBoltzmannActivity β
        let UA := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
        let UB := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
        let T : Finset (MatchingSectorContour n Θ₁ Θ₂ M) := UA ∪ UB
        let π := ContourGas.finiteLaw (G := G) z S
        let ρ := ContourGas.finiteLaw (G := G) z T
        contourWindowTV π ρ reference W ≤
          C * (W.card : ℝ) * Real.exp (-c * β * r)
```

- `hScompat` is satisfied by the fixed-interface cutoff; it lets an omitted path endpoint be
  recognized as outside its local class when it is outside the union gas.
- `hA` and `hB` ensure that the two local classes are subfamilies of the larger gas.
- `W ⊆ A ∪ B` permits the path estimate to start at either window, giving the `W.card` cost.
- The constants come from the compiled source path-weight bound and are independent of the
  cylinder, windows, cutoff and reference interface.
-/

/-- The same switching estimate holds at every finite height cutoff. The comparison gas is
the part of the cutoff carrier whose enlarged contours lie near either observation window;
intersecting with the cutoff makes this valid even when some local contour types are not yet
admitted. The constants remain uniform in the reference and cutoff height
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteHeightUnionLocalGasTV
    :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
        (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
        (A B W : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
        (hW : W ⊆ A ∪ B) (r : ℕ)
        (S : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
        (hScompat : ∀ γ ∈ S,
          matchingSectorContourCompatibleWithReference reference γ),
        let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
          (contourSectorHeight n Θ₁ Θ₂ M)
        let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
          contourBoltzmannActivity β
        let UA₀ := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
        let UB₀ := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
        let UA := S.filter fun γ => γ ∈ UA₀
        let UB := S.filter fun γ => γ ∈ UB₀
        let T := UA ∪ UB
        let π := ContourGas.finiteLaw (G := G) z S
        let ρ := ContourGas.finiteLaw (G := G) z T
        contourWindowTV π ρ reference W ≤
          C * (W.card : ℝ) * Real.exp (-c * β * r) := by
  obtain ⟨βpath, Bpath, cpath, hβpath, hBpath, hcpath, hbound⟩ :=
    isingContourKernel_pathWeightBound
  refine ⟨2 * βpath, 2 * Bpath, 7 / 240, by positivity, by positivity,
    by norm_num, ?_⟩
  intro β hβ n Θ₁ Θ₂ M reference A B W hW r S hScompat
  have hβlarge : βpath ≤ β := by nlinarith
  have hβhalf : βpath ≤ β / 2 := by nlinarith
  have hβnonneg : 0 ≤ β := by nlinarith [hβpath]
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let UA₀ := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  let UB₀ := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
  let UA := S.filter fun γ => γ ∈ UA₀
  let UB := S.filter fun γ => γ ∈ UB₀
  let T := UA ∪ UB
  let T₀ := UA₀ ∪ UB₀
  let π := ContourGas.finiteLaw (G := G) z S
  let ρ := ContourGas.finiteLaw (G := G) z T
  have hT : T ⊆ S := Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hlocalMembership {γ : MatchingSectorContour n Θ₁ Θ₂ M} (hγ : γ ∈ S) :
      (γ ∈ T ↔ γ ∈ T₀) := by
    simp [T, T₀, UA, UB, hγ]
  have hremoved :
      {γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S} |
        γ.val ∉ T} =
      {γ : {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ S} |
        γ.val ∉ T₀} := by
    ext γ
    simp only [Set.mem_setOf_eq]
    rw [hlocalMembership γ.property]
  obtain ⟨κ, hκ, hκ', hbody⟩ := hbound β hβlarge
  obtain ⟨htv, hsummable, hpath⟩ := hbody n Θ₁ Θ₂ M S T hT W reference
  obtain ⟨κhalf, hκhalf, hκhalf', hbodyhalf⟩ := hbound (β / 2) hβhalf
  obtain ⟨_, hsummableHalf, hpathHalf⟩ :=
    hbodyhalf n Θ₁ Θ₂ M S T hT W reference
  have hremovedEN := ContourGas.removedComponentEvent_mass_le_pathLevel_tsum
    β hβnonneg S T hT W π ρ hsummable
  have hscale₀ := matchingSectorUnionPathLevel_radiusFactor
    n Θ₁ Θ₂ M reference A B W r hW S hScompat β hβnonneg
  have hscale :
      (∑' j, simpleContourPathLevel β S W
        {γ : S | γ.val ∉ T} j) ≤
        Real.exp (-(7 / 240 : ℝ) * β * r) *
          (∑' j, simpleContourPathLevel (β / 2) S W
            {γ : S | γ.val ∉ T} j) := by
    rw [hremoved]
    exact hscale₀
  have hlevelNonneg (j : ℕ) :
      0 ≤ simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j :=
    matchingSectorMixingPathLevel_nonneg β S W {γ : S | γ.val ∉ T} j
  have hpathNonneg : 0 ≤ ∑' j, simpleContourPathLevel β S W
      {γ : S | γ.val ∉ T} j := tsum_nonneg hlevelNonneg
  have hhalfBound :
      (∑' j, simpleContourPathLevel (β / 2) S W {γ : S | γ.val ∉ T} j) ≤
        2 * Bpath * (W.card : ℝ) := by
    have hden : 0 < 1 - κhalf := by linarith
    have hcontract : 1 ≤ 2 * (1 - κhalf) := by linarith
    have hnum : 0 ≤ Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2)) := by
      positivity
    have hfrac : Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2)) /
        (1 - κhalf) ≤ 2 * (Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2))) := by
      apply (div_le_iff₀ hden).2
      nlinarith [mul_le_mul_of_nonneg_left hcontract hnum]
    have hexp : Real.exp (-cpath * (β / 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hcpath])
    calc
      _ ≤ Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2)) /
          (1 - κhalf) := hpathHalf
      _ ≤ 2 * (Bpath * (W.card : ℝ) * Real.exp (-cpath * (β / 2))) := hfrac
      _ = (2 * Bpath * (W.card : ℝ)) * Real.exp (-cpath * (β / 2)) := by ring
      _ ≤ 2 * Bpath * (W.card : ℝ) := by
        have hcoeff : 0 ≤ 2 * Bpath * (W.card : ℝ) := by positivity
        calc
          (2 * Bpath * (W.card : ℝ)) * Real.exp (-cpath * (β / 2)) ≤
              (2 * Bpath * (W.card : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp hcoeff
          _ = 2 * Bpath * (W.card : ℝ) := by ring
  have hseries :
      (∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j) ≤
        Real.exp (-(7 / 240 : ℝ) * β * r) *
          (∑' j, simpleContourPathLevel (β / 2) S W
            {γ : S | γ.val ∉ T} j) := hscale
  have hseriesBound :
      (∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j) ≤
        Real.exp (-(7 / 240 : ℝ) * β * r) * (2 * Bpath * (W.card : ℝ)) :=
    hseries.trans (mul_le_mul_of_nonneg_left hhalfBound (Real.exp_pos _).le)
  letI : Finite (ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) :=
    matchingSectorMixingGasAllowedPairFinite n Θ₁ Θ₂ M S T
  letI : Fintype (ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))) := Fintype.ofFinite _
  let eventENN : ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → ENNReal := fun p =>
    if ContourGas.removedComponentEvent (G := G)
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (contourWindowTypes W) p then
      ContourGas.lawPMF π p.1 * ContourGas.lawPMF ρ p.2 else 0
  let eventReal : ContourGas.GasAllowedPair (G := G)
      (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
      (T : Set (MatchingSectorContour n Θ₁ Θ₂ M)) → ℝ := fun p =>
    if ContourGas.removedComponentEvent (G := G)
        (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))
        (contourWindowTypes W) p then ContourGas.pairProbability π ρ p else 0
  have heventSum : (∑' p, eventReal p) = (∑' p, eventENN p).toReal := by
    calc
      _ = ∑ p, eventReal p := by rw [tsum_fintype]
      _ = ∑ p, (eventENN p).toReal := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases he : ContourGas.removedComponentEvent (G := G)
            (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (contourWindowTypes W) p
        · simp [eventReal, eventENN, he, ContourGas.pairProbability,
            ContourGas.probability, ENNReal.toReal_mul]
        · simp [eventReal, eventENN, he]
      _ = (∑ p, eventENN p).toReal := by
        rw [ENNReal.toReal_sum]
        intro p hp
        by_cases he : ContourGas.removedComponentEvent (G := G)
            (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (T : Set (MatchingSectorContour n Θ₁ Θ₂ M))
            (contourWindowTypes W) p
        · simp only [eventENN, if_pos he]
          exact ENNReal.mul_ne_top ((ContourGas.lawPMF π).apply_ne_top _)
            ((ContourGas.lawPMF ρ).apply_ne_top _)
        · simp [eventENN, he]
      _ = _ := by rw [tsum_fintype]
  have hEventReal : (∑' p, eventReal p) ≤
      ∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j := by
    calc
      _ = (∑' p, eventENN p).toReal := heventSum
      _ ≤ (ENNReal.ofReal (∑' j, simpleContourPathLevel β S W
          {γ : S | γ.val ∉ T} j)).toReal :=
        ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hremovedEN
      _ = _ := ENNReal.toReal_ofReal hpathNonneg
  have hresult : contourWindowTV π ρ reference W ≤
      2 * Bpath * (W.card : ℝ) * Real.exp (-(7 / 240 : ℝ) * β * r) := by
    calc
      contourWindowTV π ρ reference W ≤ ∑' p, eventReal p := htv
      _ ≤ ∑' j, simpleContourPathLevel β S W {γ : S | γ.val ∉ T} j := hEventReal
      _ ≤ Real.exp (-(7 / 240 : ℝ) * β * r) *
          (2 * Bpath * (W.card : ℝ)) := hseriesBound
      _ = 2 * Bpath * (W.card : ℝ) *
          Real.exp (-(7 / 240 : ℝ) * β * r) := by ring
  simpa [G, z, UA₀, UB₀, UA, UB, T, π, ρ] using hresult

end TiltedIsing.Impl.Ising
end
