-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelFullLatticeMixing

import Mathlib.Tactic

/-! # Switching to the union of two separated local contour gases

The two-window switching estimate retains all contours localized near either window. A path
rooted at a spin in the union pays the radius cost using the corresponding one of the two windows
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

private theorem fullLatticeUnion_tsum_real_le_of_ennreal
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
    _ ≤ (ENNReal.ofReal t).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = t := ENNReal.toReal_ofReal ht

private theorem fullLatticeUnionPath_radiusFactor
    {S : Finset PlanarContour} {A B : Finset Cube} {r : ℕ}
    {removed : Set {γ : PlanarContour // γ ∈ S}}
    (hAwayA : ∀ γ : {γ : PlanarContour // γ ∈ S}, γ ∈ removed →
      ¬ planarContourAllowedNear A r γ.val)
    (hAwayB : ∀ γ : {γ : PlanarContour // γ ∈ S}, γ ∈ removed →
      ¬ planarContourAllowedNear B r γ.val)
    (β : ℝ) (hβ : 0 ≤ β)
    (d : ContourGas.SimpleCarrierPathData (G := fullLatticeContourGas)
      S (A ∪ B) (fun v γ => γ.filling v = true) removed) :
    ContourGas.simpleCarrierPathTransferWeight
        (fun γ : {γ : PlanarContour // γ ∈ S} => planarContourPathActivity β γ.val)
        (planarCarrierTransfer β S) d ≤
      Real.exp (-(7 / 288 : ℝ) * β * r) *
        ContourGas.simpleCarrierPathTransferWeight
          (fun γ : {γ : PlanarContour // γ ∈ S} =>
            planarContourPathActivity (β / 2) γ.val)
          (planarCarrierTransfer (β / 2) S) d := by
  rcases d.2.2.2.2 with ⟨hlen, hnodup, hchain, hroot, hremoved, hpairwise⟩
  rcases hroot with ⟨v, hv, hfill⟩
  rcases Finset.mem_union.mp hv with hvA | hvB
  · let dA : ContourGas.SimpleCarrierPathData (G := fullLatticeContourGas)
        S A (fun v γ => γ.filling v = true) removed :=
      ⟨d.1, d.2.1, d.2.2.1,
        ⟨d.2.2.2.1, ⟨hlen, hnodup, hchain, ⟨v, hvA, hfill⟩, hremoved, hpairwise⟩⟩⟩
    have hrad := planarCarrierPathTransferWeight_radiusFactor
      (S := S) (A := A) (r := r) (removed := removed) hAwayA β hβ dA
    simpa [ContourGas.simpleCarrierPathTransferWeight, dA] using hrad
  · let dB : ContourGas.SimpleCarrierPathData (G := fullLatticeContourGas)
        S B (fun v γ => γ.filling v = true) removed :=
      ⟨d.1, d.2.1, d.2.2.1,
        ⟨d.2.2.2.1, ⟨hlen, hnodup, hchain, ⟨v, hvB, hfill⟩, hremoved, hpairwise⟩⟩⟩
    have hrad := planarCarrierPathTransferWeight_radiusFactor
      (S := S) (A := B) (r := r) (removed := removed) hAwayB β hβ dB
    simpa [ContourGas.simpleCarrierPathTransferWeight, dB] using hrad

/-- The joint spin window is exponentially close to the gas retaining contours near either
window. The constants are uniform in the finite containing carrier, reference, and windows. -/
theorem planarContourWindowTV_le_unionLocalGas :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (S : Finset PlanarContour) (A B : Finset Cube) (r : ℕ)
          (reference : Cube → Bool),
          let UA := fullLatticeReferenceLocalContours reference A r
          let UB := fullLatticeReferenceLocalContours reference B r
          let R := UA ∪ UB
          let z : PlanarContour → NNReal := planarContourBoltzmannActivity β
          (∀ γ ∈ S, fullLatticeContourCompatibleWithReference reference γ) →
          (∀ γ ∈ UA, γ ∈ S) → (∀ γ ∈ UB, γ ∈ S) →
          planarContourWindowTV
            (ContourGas.finiteLaw (G := fullLatticeContourGas) z S)
            (ContourGas.finiteLaw (G := fullLatticeContourGas) z R)
            reference (A ∪ B) ≤
              C * ((A.card + B.card : ℕ) : ℝ) * Real.exp (-c * β * r) := by
  classical
  obtain ⟨βp, Cp, cp, hβp, hCp, hcp, hpath⟩ := planarContourPathWeightBound
  refine ⟨2 * βp, 2 * Cp, 7 / 288, by positivity, by positivity, by norm_num, ?_⟩
  intro β hβ S A B r reference UA UB R z hScompat hA hB
  let W := A ∪ B
  have hβhalf : βp ≤ β / 2 := by nlinarith
  have hβnonneg : 0 ≤ β := by linarith [hβhalf]
  obtain ⟨κ, hκ, hκ', hpathBody⟩ := hpath (β / 2) hβhalf
  obtain ⟨hlevel, hlevelBound⟩ := hpathBody S W
  have hden : 0 < 1 - κ := by linarith
  have hdenLower : (1 / 2 : ℝ) ≤ 1 - κ := by linarith
  have hcontract : 1 ≤ 2 * (1 - κ) := by linarith
  have hexp : Real.exp (-cp * (β / 2)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hcp.le (show 0 ≤ β / 2 by linarith)]
  have hcoeff : 0 ≤ Cp * (W.card : ℝ) := by positivity
  have hnum : 0 ≤ Cp * (W.card : ℝ) * Real.exp (-cp * (β / 2)) := by positivity
  have hhalfBound :
      (∑' n, contourWindowPathLevel
        (fun γ δ : S => if planarContourIncompatible γ.val δ.val
          then planarContourPathActivity (β / 2) δ.val else 0)
        (fun γ : S => planarContourPathActivity (β / 2) γ.val)
        (fun v γ => γ.val.filling v = true) W n) ≤ 2 * Cp * (W.card : ℝ) := by
    calc
      _ ≤ Cp * (W.card : ℝ) * Real.exp (-cp * (β / 2)) / (1 - κ) := hlevelBound
      _ ≤ 2 * (Cp * (W.card : ℝ) * Real.exp (-cp * (β / 2))) := by
        apply (div_le_iff₀ hden).2
        have hscaled := mul_le_mul_of_nonneg_left hcontract hnum
        nlinarith [hscaled]
      _ ≤ 2 * Cp * (W.card : ℝ) := by
        have hprod : 0 ≤ 2 * Cp * (W.card : ℝ) := by positivity
        calc
          _ = (2 * Cp * (W.card : ℝ)) * Real.exp (-cp * (β / 2)) := by ring
          _ ≤ (2 * Cp * (W.card : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp hprod
          _ = _ := by ring
  let Rset : Set PlanarContour := R
  let w : PlanarContour → ℝ := planarContourPathActivity β
  let wHalf : PlanarContour → ℝ := planarContourPathActivity (β / 2)
  let T : {γ : PlanarContour // γ ∈ S} → {γ : PlanarContour // γ ∈ S} → ℝ :=
    fun γ δ => if planarContourIncompatible γ.val δ.val then w δ.val else 0
  let THalf : {γ : PlanarContour // γ ∈ S} → {γ : PlanarContour // γ ∈ S} → ℝ :=
    fun γ δ => if planarContourIncompatible γ.val δ.val then wHalf δ.val else 0
  let hits : Cube → PlanarContour → Prop := fun v γ => γ.filling v = true
  let removed : Set {γ : PlanarContour // γ ∈ S} := {γ | γ.val ∉ Rset}
  let π := ContourGas.finiteLaw (G := fullLatticeContourGas)
    (planarContourBoltzmannActivity β) S
  let ρ := ContourGas.finiteLaw (G := fullLatticeContourGas)
    (planarContourBoltzmannActivity β) R
  have hRsubset : (R : Set PlanarContour) ⊆ (S : Set PlanarContour) := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with hγA | hγB
    · exact hA γ hγA
    · exact hB γ hγB
  have hw : ∀ γ : PlanarContour, 0 ≤ w γ := by
    intro γ
    dsimp [w, planarContourPathActivity, planarContourActivity]
    positivity
  have hwHalf : ∀ γ : PlanarContour, 0 ≤ wHalf γ := by
    intro γ
    dsimp [wHalf, planarContourPathActivity, planarContourActivity]
    positivity
  have hTform : ∀ γ δ, T γ δ =
      if ¬ ContourGas.Compatible fullLatticeContourGas γ.val δ.val then w δ.val else 0 := by
    intro γ δ
    change (if planarContourIncompatible γ.val δ.val then w δ.val else 0) = _
    by_cases hi : planarContourIncompatible γ.val δ.val
    · have hnc : ¬ ContourGas.Compatible fullLatticeContourGas γ.val δ.val :=
        (planarContourIncompatible_iff_not_compatible γ.val δ.val).mp hi
      simp [hi, hnc]
    · have hc : ContourGas.Compatible fullLatticeContourGas γ.val δ.val := by
        by_contra hnc
        exact hi ((planarContourIncompatible_iff_not_compatible γ.val δ.val).mpr hnc)
      simp [hi, hc]
  have hz : ∀ γ, γ ∈ S →
      (planarContourBoltzmannActivity β γ : ENNReal) ≤ ENNReal.ofReal (w γ) := by
    intro γ hγ
    exact planarContourBoltzmann_le_pathActivity hβnonneg γ
  have hlevelBetaHalf : Summable (contourWindowPathLevel THalf
      (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val)
      (fun v γ => hits v γ.val) W) := by
    simpa [THalf, wHalf, hits] using hlevel
  letI : Fintype (ContourGas.GasAllowedFamily
      (G := fullLatticeContourGas) (S : Set PlanarContour)) :=
    ContourGas.gasAllowedFamilyFintype (G := fullLatticeContourGas) S
  letI : Fintype (ContourGas.GasAllowedFamily
      (G := fullLatticeContourGas) (R : Set PlanarContour)) :=
    ContourGas.gasAllowedFamilyFintype (G := fullLatticeContourGas) R
  letI : Fintype (ContourGas.GasAllowedPair
      (G := fullLatticeContourGas) (S : Set PlanarContour) (R : Set PlanarContour)) :=
    inferInstance
  letI : Fintype {γ : PlanarContour // γ ∈ S} := Finset.Subtype.fintype S
  letI : Fintype (ContourGas.SimpleCarrierPathData
      (G := fullLatticeContourGas) S W hits removed) := by
    unfold ContourGas.SimpleCarrierPathData
    exact @Sigma.instFintype (Fin S.card)
      (fun n => Σ color : Fin 2, Σ i : {γ : PlanarContour // γ ∈ S},
        {q : ContourContinuation {γ : PlanarContour // γ ∈ S} n.val //
          ContourGas.IsSimpleCarrierPath (G := fullLatticeContourGas)
            S W hits removed n.val color i q})
      (fun n => @Sigma.instFintype (Fin 2)
        (fun color => Σ i : {γ : PlanarContour // γ ∈ S},
          {q : ContourContinuation {γ : PlanarContour // γ ∈ S} n.val //
            ContourGas.IsSimpleCarrierPath (G := fullLatticeContourGas)
              S W hits removed n.val color i q})
        (fun color => @Sigma.instFintype {γ : PlanarContour // γ ∈ S}
          (fun i => {q : ContourContinuation {γ : PlanarContour // γ ∈ S} n.val //
            ContourGas.IsSimpleCarrierPath (G := fullLatticeContourGas)
              S W hits removed n.val color i q})
          (fun i => @Subtype.fintype
            (ContourContinuation {γ : PlanarContour // γ ∈ S} n.val)
            (fun q => ContourGas.IsSimpleCarrierPath (G := fullLatticeContourGas)
              S W hits removed n.val color i q)
            (fun q => Classical.propDecidable _)
            (contourContinuationFintype _ n.val))
          (Finset.Subtype.fintype S))
        (Fin.fintype 2))
      (Fin.fintype S.card)
  have hTnonneg : ∀ γ δ, 0 ≤ T γ δ := by
    intro γ δ
    dsimp [T]
    split_ifs
    · exact hw δ.val
    · exact le_rfl
  have hTHalfnonneg : ∀ γ δ, 0 ≤ THalf γ δ := by
    intro γ δ
    dsimp [THalf]
    split_ifs
    · exact hwHalf δ.val
    · exact le_rfl
  have htransferHalfNonneg : ∀ d : ContourGas.SimpleCarrierPathData
      (G := fullLatticeContourGas) S W hits removed,
      0 ≤ ContourGas.simpleCarrierPathTransferWeight
        (G := fullLatticeContourGas)
        (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d := by
    intro d
    exact mul_nonneg (hwHalf d.2.2.1.val)
      (contourContinuationWeight_nonneg THalf
        (fun γ δ => hTHalfnonneg γ δ) d.1.val d.2.2.1 d.2.2.2.1)
  have htransferNonneg : ∀ d : ContourGas.SimpleCarrierPathData
      (G := fullLatticeContourGas) S W hits removed,
      0 ≤ ContourGas.simpleCarrierPathTransferWeight
        (G := fullLatticeContourGas)
        (fun γ : {γ : PlanarContour // γ ∈ S} => w γ.val) T d := by
    intro d
    exact mul_nonneg (hw d.2.2.1.val)
      (contourContinuationWeight_nonneg T
        (fun γ δ => hTnonneg γ δ) d.1.val d.2.2.1 d.2.2.2.1)
  have hremovedAwayA : ∀ γ : {γ : PlanarContour // γ ∈ S}, γ ∈ removed →
      ¬ planarContourAllowedNear A r γ.val := by
    intro γ hγ hnear
    have hmem : γ.val ∈ UA := (mem_fullLatticeReferenceLocalContours
      reference A r γ.val).2 ⟨hScompat γ.val γ.property, hnear⟩
    exact hγ (Finset.mem_union_left UB hmem)
  have hremovedAwayB : ∀ γ : {γ : PlanarContour // γ ∈ S}, γ ∈ removed →
      ¬ planarContourAllowedNear B r γ.val := by
    intro γ hγ hnear
    have hmem : γ.val ∈ UB := (mem_fullLatticeReferenceLocalContours
      reference B r γ.val).2 ⟨hScompat γ.val γ.property, hnear⟩
    exact hγ (Finset.mem_union_right UA hmem)
  have hpathSum :
      (∑' d : ContourGas.SimpleCarrierPathData
          (G := fullLatticeContourGas) S W hits removed,
        ENNReal.ofReal (ContourGas.simpleCarrierPathTransferWeight
          (G := fullLatticeContourGas)
          (fun γ : {γ : PlanarContour // γ ∈ S} => w γ.val) T d)) ≤
        ENNReal.ofReal (Real.exp (-(7 / 288 : ℝ) * β * r) *
          (2 * Cp * (W.card : ℝ))) := by
    rw [tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · have hsumRadius :
        (∑ d : ContourGas.SimpleCarrierPathData
            (G := fullLatticeContourGas) S W hits removed,
          ContourGas.simpleCarrierPathTransferWeight
            (G := fullLatticeContourGas)
            (fun γ : {γ : PlanarContour // γ ∈ S} => w γ.val) T d) ≤
          Real.exp (-(7 / 288 : ℝ) * β * r) *
            (∑ d : ContourGas.SimpleCarrierPathData
                (G := fullLatticeContourGas) S W hits removed,
              ContourGas.simpleCarrierPathTransferWeight
                (G := fullLatticeContourGas)
                (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d) := by
        calc
          _ ≤ ∑ d : ContourGas.SimpleCarrierPathData
              (G := fullLatticeContourGas) S W hits removed,
              Real.exp (-(7 / 288 : ℝ) * β * r) *
                ContourGas.simpleCarrierPathTransferWeight
                  (G := fullLatticeContourGas)
                  (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d := by
            apply Finset.sum_le_sum
            intro d hd
            exact fullLatticeUnionPath_radiusFactor hremovedAwayA hremovedAwayB
              β hβnonneg d
          _ = _ := by rw [Finset.mul_sum]
      have hsumHalfRaw :=
        ContourGas.simpleCarrierPathTransferWeight_sum_le_windowTsum
          (G := fullLatticeContourGas)
          S W hits removed (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val)
          THalf (fun γ => hwHalf γ.val) hTHalfnonneg hlevelBetaHalf
      have hsumHalf :
          (∑ d : ContourGas.SimpleCarrierPathData
              (G := fullLatticeContourGas) S W hits removed,
            ContourGas.simpleCarrierPathTransferWeight
              (G := fullLatticeContourGas)
              (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d) ≤
            ∑' n, contourWindowPathLevel THalf
              (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val)
              (fun v γ => hits v γ.val) W n := hsumHalfRaw
      calc
        _ ≤ ENNReal.ofReal
            (Real.exp (-(7 / 288 : ℝ) * β * r) *
              (∑ d : ContourGas.SimpleCarrierPathData
                  (G := fullLatticeContourGas) S W hits removed,
                ContourGas.simpleCarrierPathTransferWeight
                  (G := fullLatticeContourGas)
                  (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d)) :=
            ENNReal.ofReal_le_ofReal hsumRadius
        _ ≤ ENNReal.ofReal
            (Real.exp (-(7 / 288 : ℝ) * β * r) *
              (∑' n, contourWindowPathLevel THalf
                (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val)
                (fun v γ => hits v γ.val) W n)) :=
            ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left hsumHalf (Real.exp_pos _).le)
        _ ≤ _ := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hhalfBound (Real.exp_pos _).le)
    · intro d hd
      exact htransferNonneg d
  have hremoved := ContourGas.removedComponentEvent_mass_le_simpleCarrierPathTransferSum
    (G := fullLatticeContourGas) S R hRsubset W hits π ρ w hw T hTform hz
  let eventENN : ContourGas.GasAllowedPair
      (G := fullLatticeContourGas) (S : Set PlanarContour) (R : Set PlanarContour) → ENNReal :=
    fun p => if ContourGas.removedComponentEvent (G := fullLatticeContourGas)
        (S : Set PlanarContour) (R : Set PlanarContour) (planarContourWindowTypes W) p then
      ContourGas.lawPMF π p.1 * ContourGas.lawPMF ρ p.2 else 0
  let eventReal : ContourGas.GasAllowedPair
      (G := fullLatticeContourGas) (S : Set PlanarContour) (R : Set PlanarContour) → ℝ :=
    fun p => if ContourGas.removedComponentEvent (G := fullLatticeContourGas)
        (S : Set PlanarContour) (R : Set PlanarContour) (planarContourWindowTypes W) p then
      ContourGas.pairProbability π ρ p else 0
  have hEventBound : (∑' p, eventENN p) ≤
      ENNReal.ofReal (Real.exp (-(7 / 288 : ℝ) * β * r) *
        (2 * Cp * (W.card : ℝ))) := hremoved.trans hpathSum
  have hpairValue : ∀ p, eventReal p = (eventENN p).toReal := by
    intro p
    by_cases he : ContourGas.removedComponentEvent (G := fullLatticeContourGas)
        (S : Set PlanarContour) (R : Set PlanarContour) (planarContourWindowTypes W) p
    · simp [eventReal, eventENN, he, ContourGas.pairProbability,
        ContourGas.probability, ENNReal.toReal_mul]
    · simp [eventReal, eventENN, he]
  have hpairFinite : ∀ p, eventENN p ≠ ⊤ := by
    intro p
    by_cases he : ContourGas.removedComponentEvent (G := fullLatticeContourGas)
        (S : Set PlanarContour) (R : Set PlanarContour) (planarContourWindowTypes W) p
    · simp only [eventENN, if_pos he]
      have hπ : (ContourGas.lawPMF π) p.1 ≠ ⊤ :=
        (ContourGas.lawPMF π).apply_ne_top p.1
      have hρ : (ContourGas.lawPMF ρ) p.2 ≠ ⊤ :=
        (ContourGas.lawPMF ρ).apply_ne_top p.2
      exact ENNReal.mul_ne_top hπ hρ
    · simp [eventENN, he]
  have hpair : (∑' p, eventReal p) ≤
      Real.exp (-(7 / 288 : ℝ) * β * r) * (2 * Cp * (W.card : ℝ)) :=
    fullLatticeUnion_tsum_real_le_of_ennreal eventENN eventReal _ hpairValue hpairFinite
      hEventBound (by positivity)
  have hTV := planarContourWindowTV_le_removedComponent hRsubset π ρ reference W
  have hcard : (W.card : ℝ) ≤ ((A.card + B.card : ℕ) : ℝ) := by
    dsimp [W]
    exact_mod_cast Finset.card_union_le A B
  have hcoeff : 0 ≤ 2 * Cp := by positivity
  calc
    planarContourWindowTV π ρ reference W ≤ ∑' p, eventReal p := hTV
    _ ≤ Real.exp (-(7 / 288 : ℝ) * β * r) * (2 * Cp * (W.card : ℝ)) := hpair
    _ ≤ Real.exp (-(7 / 288 : ℝ) * β * r) *
        (2 * Cp * ((A.card + B.card : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hcard hcoeff
    _ = 2 * Cp * ((A.card + B.card : ℕ) : ℝ) *
        Real.exp (-(7 / 288 : ℝ) * β * (r : ℝ)) := by ring

end TiltedIsing.Impl.Ising
end

