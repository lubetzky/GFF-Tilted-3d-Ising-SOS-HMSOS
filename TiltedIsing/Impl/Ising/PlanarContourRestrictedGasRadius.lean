-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.PlanarContourPathRadius
public import TiltedIsing.Impl.Ising.ContourKernelCarrierPathBridge

import Mathlib.Tactic

/-! # Radius switching for the planar restricted contour gas

The path endpoint outside the enlarged window pays an exponential size cost; the remaining
half-temperature path series is bounded by the planar carrier path estimate
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
noncomputable section

open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

namespace TiltedIsing.Impl.Ising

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
    _ ≤ (ENNReal.ofReal t).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = t := ENNReal.toReal_ofReal ht

/-- The finite planar gas and its radius restriction have exponentially close spin windows.
The constants are uniform over the containing finite contour family, window, and reference. -/
theorem planarContourRestrictedGasTV_radius :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (S : Finset PlanarContour) (A : Finset Cube) (r : ℕ)
          (reference : Cube → Bool),
          let U := planarContoursNear S A r
          let G := fullLatticeContourGas
          let z := planarContourBoltzmannActivity β
          planarContourWindowTV
            (ContourGas.finiteLaw (G := G) z S)
            (ContourGas.finiteLaw (G := G) z U)
            reference A ≤ C * (A.card : ℝ) * Real.exp (-c * β * r) := by
  classical
  obtain ⟨βp, Cp, cp, hβp, hCp, hcp, hpath⟩ := planarContourPathWeightBound
  refine ⟨2 * βp, 2 * Cp, 7 / 288, by positivity, by positivity, by norm_num, ?_⟩
  intro β hβ S A r reference U G z
  have hβhalf : βp ≤ β / 2 := by nlinarith
  have hβnonneg : 0 ≤ β := by linarith [hβhalf]
  obtain ⟨κ, hκ, hκ', hpathBody⟩ := hpath (β / 2) hβhalf
  obtain ⟨hlevel, hlevelBound⟩ := hpathBody S A
  have hden : 0 < 1 - κ := by linarith
  have hdenLower : (1 / 2 : ℝ) ≤ 1 - κ := by linarith
  have hcontract : 1 ≤ 2 * (1 - κ) := by linarith
  have hexp : Real.exp (-cp * (β / 2)) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hcp.le (show 0 ≤ β / 2 by linarith)]
  have hcoeff : 0 ≤ Cp * (A.card : ℝ) := by positivity
  have hnum : 0 ≤ Cp * (A.card : ℝ) * Real.exp (-cp * (β / 2)) := by positivity
  have hhalfBound :
      (∑' n, contourWindowPathLevel
        (fun γ δ : S => if planarContourIncompatible γ.val δ.val
          then planarContourPathActivity (β / 2) δ.val else 0)
        (fun γ : S => planarContourPathActivity (β / 2) γ.val)
        (fun v γ => γ.val.filling v = true) A n) ≤ 2 * Cp * (A.card : ℝ) := by
    calc
      _ ≤ Cp * (A.card : ℝ) * Real.exp (-cp * (β / 2)) / (1 - κ) := hlevelBound
      _ ≤ 2 * (Cp * (A.card : ℝ) * Real.exp (-cp * (β / 2))) := by
        apply (div_le_iff₀ hden).2
        have hscaled := mul_le_mul_of_nonneg_left hcontract hnum
        nlinarith [hscaled]
      _ ≤ 2 * Cp * (A.card : ℝ) := by
        have hprod : 0 ≤ 2 * Cp * (A.card : ℝ) := by positivity
        calc
          _ = (2 * Cp * (A.card : ℝ)) * Real.exp (-cp * (β / 2)) := by ring
          _ ≤ (2 * Cp * (A.card : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp hprod
          _ = _ := by ring
  let R : Finset PlanarContour := U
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
    exact (Finset.mem_filter.mp hγ).1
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
      (fun v γ => hits v γ.val) A) := by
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
      (G := fullLatticeContourGas) S A hits removed) := by
    unfold ContourGas.SimpleCarrierPathData
    exact @Sigma.instFintype (Fin S.card)
      (fun n => Σ color : Fin 2, Σ i : {γ : PlanarContour // γ ∈ S},
        {q : ContourContinuation {γ : PlanarContour // γ ∈ S} n.val //
          ContourGas.IsSimpleCarrierPath (G := fullLatticeContourGas)
            S A hits removed n.val color i q})
      (fun n => @Sigma.instFintype (Fin 2)
        (fun color => Σ i : {γ : PlanarContour // γ ∈ S},
          {q : ContourContinuation {γ : PlanarContour // γ ∈ S} n.val //
            ContourGas.IsSimpleCarrierPath (G := fullLatticeContourGas)
              S A hits removed n.val color i q})
        (fun color => @Sigma.instFintype {γ : PlanarContour // γ ∈ S}
          (fun i => {q : ContourContinuation {γ : PlanarContour // γ ∈ S} n.val //
            ContourGas.IsSimpleCarrierPath (G := fullLatticeContourGas)
              S A hits removed n.val color i q})
          (fun i => @Subtype.fintype
            (ContourContinuation {γ : PlanarContour // γ ∈ S} n.val)
            (fun q => ContourGas.IsSimpleCarrierPath (G := fullLatticeContourGas)
              S A hits removed n.val color i q)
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
      (G := fullLatticeContourGas) S A hits removed,
      0 ≤ ContourGas.simpleCarrierPathTransferWeight
        (G := fullLatticeContourGas)
        (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d := by
    intro d
    exact mul_nonneg (hwHalf d.2.2.1.val)
      (contourContinuationWeight_nonneg THalf
        (fun γ δ => hTHalfnonneg γ δ) d.1.val d.2.2.1 d.2.2.2.1)
  have htransferNonneg : ∀ d : ContourGas.SimpleCarrierPathData
      (G := fullLatticeContourGas) S A hits removed,
      0 ≤ ContourGas.simpleCarrierPathTransferWeight
        (G := fullLatticeContourGas)
        (fun γ : {γ : PlanarContour // γ ∈ S} => w γ.val) T d := by
    intro d
    exact mul_nonneg (hw d.2.2.1.val)
      (contourContinuationWeight_nonneg T
        (fun γ δ => hTnonneg γ δ) d.1.val d.2.2.1 d.2.2.2.1)
  have hremovedAway : ∀ γ : {γ : PlanarContour // γ ∈ S},
      γ ∈ removed → ¬ planarContourAllowedNear A r γ.val := by
    intro γ hγ hnear
    have hmem : γ.val ∈ U := Finset.mem_filter.mpr ⟨γ.property, hnear⟩
    exact hγ (by simpa [removed, Rset, R] using hmem)
  have hpathSum :
      (∑' d : ContourGas.SimpleCarrierPathData
          (G := fullLatticeContourGas) S A hits removed,
        ENNReal.ofReal (ContourGas.simpleCarrierPathTransferWeight
          (G := fullLatticeContourGas)
          (fun γ : {γ : PlanarContour // γ ∈ S} => w γ.val) T d)) ≤
        ENNReal.ofReal (Real.exp (-(7 / 288 : ℝ) * β * r) * (2 * Cp * (A.card : ℝ))) := by
    rw [tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · have hsumRadius :
        (∑ d : ContourGas.SimpleCarrierPathData
            (G := fullLatticeContourGas) S A hits removed,
          ContourGas.simpleCarrierPathTransferWeight
            (G := fullLatticeContourGas)
            (fun γ : {γ : PlanarContour // γ ∈ S} => w γ.val) T d) ≤
          Real.exp (-(7 / 288 : ℝ) * β * r) *
            (∑ d : ContourGas.SimpleCarrierPathData
                (G := fullLatticeContourGas) S A hits removed,
              ContourGas.simpleCarrierPathTransferWeight
                (G := fullLatticeContourGas)
                (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d) := by
        calc
          _ ≤ ∑ d : ContourGas.SimpleCarrierPathData
              (G := fullLatticeContourGas) S A hits removed,
              Real.exp (-(7 / 288 : ℝ) * β * r) *
                ContourGas.simpleCarrierPathTransferWeight
                  (G := fullLatticeContourGas)
                  (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d := by
            apply Finset.sum_le_sum
            intro d hd
            exact planarCarrierPathTransferWeight_radiusFactor
              (S := S) (A := A) (r := r) hremovedAway β hβnonneg d
          _ = _ := by rw [Finset.mul_sum]
      have hsumHalfRaw :=
        ContourGas.simpleCarrierPathTransferWeight_sum_le_windowTsum
          (G := fullLatticeContourGas)
          S A hits removed (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val)
          THalf (fun γ => hwHalf γ.val) hTHalfnonneg hlevelBetaHalf
      have hsumHalf :
          (∑ d : ContourGas.SimpleCarrierPathData
              (G := fullLatticeContourGas) S A hits removed,
            ContourGas.simpleCarrierPathTransferWeight
              (G := fullLatticeContourGas)
              (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d) ≤
            ∑' n, contourWindowPathLevel THalf
              (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val)
              (fun v γ => hits v γ.val) A n :=
        hsumHalfRaw
      calc
        _ ≤ ENNReal.ofReal
            (Real.exp (-(7 / 288 : ℝ) * β * r) *
              (∑ d : ContourGas.SimpleCarrierPathData
                  (G := fullLatticeContourGas) S A hits removed,
                ContourGas.simpleCarrierPathTransferWeight
                  (G := fullLatticeContourGas)
                  (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val) THalf d)) := by
            exact ENNReal.ofReal_le_ofReal hsumRadius
        _ ≤ ENNReal.ofReal
            (Real.exp (-(7 / 288 : ℝ) * β * r) *
              (∑' n, contourWindowPathLevel THalf
                (fun γ : {γ : PlanarContour // γ ∈ S} => wHalf γ.val)
                (fun v γ => hits v γ.val) A n)) :=
            ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left hsumHalf (Real.exp_pos _).le)
        _ ≤ _ := by
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left hhalfBound (Real.exp_pos _).le)
    · intro d hd
      exact htransferNonneg d
  have hremoved := ContourGas.removedComponentEvent_mass_le_simpleCarrierPathTransferSum
    (G := fullLatticeContourGas) S R hRsubset A hits π ρ w hw T hTform hz
  let eventENN : ContourGas.GasAllowedPair
      (G := fullLatticeContourGas) (S : Set PlanarContour) (R : Set PlanarContour) → ENNReal := fun p =>
    if ContourGas.removedComponentEvent (G := fullLatticeContourGas)
        (S : Set PlanarContour) (R : Set PlanarContour) (planarContourWindowTypes A) p then
      ContourGas.lawPMF π p.1 * ContourGas.lawPMF ρ p.2 else 0
  let eventReal : ContourGas.GasAllowedPair
      (G := fullLatticeContourGas) (S : Set PlanarContour) (R : Set PlanarContour) → ℝ := fun p =>
    if ContourGas.removedComponentEvent (G := fullLatticeContourGas)
        (S : Set PlanarContour) (R : Set PlanarContour) (planarContourWindowTypes A) p then
      ContourGas.pairProbability π ρ p else 0
  have hEventBound : (∑' p, eventENN p) ≤
      ENNReal.ofReal (Real.exp (-(7 / 288 : ℝ) * β * r) *
        (2 * Cp * (A.card : ℝ))) := by
    exact (hremoved.trans hpathSum)
  have hpairValue : ∀ p, eventReal p = (eventENN p).toReal := by
    intro p
    by_cases he : ContourGas.removedComponentEvent (G := fullLatticeContourGas)
        (S : Set PlanarContour) (R : Set PlanarContour) (planarContourWindowTypes A) p
    · simp [eventReal, eventENN, he, ContourGas.pairProbability,
        ContourGas.probability, ENNReal.toReal_mul]
    · simp [eventReal, eventENN, he]
  have hpairFinite : ∀ p, eventENN p ≠ ⊤ := by
    intro p
    by_cases he : ContourGas.removedComponentEvent (G := fullLatticeContourGas)
        (S : Set PlanarContour) (R : Set PlanarContour) (planarContourWindowTypes A) p
    · simp only [eventENN, if_pos he]
      have hπ : (ContourGas.lawPMF π) p.1 ≠ ⊤ :=
        (ContourGas.lawPMF π).apply_ne_top p.1
      have hρ : (ContourGas.lawPMF ρ) p.2 ≠ ⊤ :=
        (ContourGas.lawPMF ρ).apply_ne_top p.2
      exact ENNReal.mul_ne_top hπ hρ
    · simp [eventENN, he]
  have hpair : (∑' p, eventReal p) ≤
      Real.exp (-(7 / 288 : ℝ) * β * r) *
        (2 * Cp * (A.card : ℝ)) :=
    finiteEvent_tsum_real_le_of_ennreal eventENN eventReal _ hpairValue hpairFinite
      hEventBound (by positivity)
  have hTV := planarContourWindowTV_le_removedComponent hRsubset π ρ reference A
  calc
    planarContourWindowTV π ρ reference A ≤ ∑' p, eventReal p := hTV
    _ ≤ Real.exp (-(7 / 288 : ℝ) * β * r) * (2 * Cp * (A.card : ℝ)) := hpair
    _ = (2 * Cp) * (A.card : ℝ) * Real.exp (-(7 / 288 : ℝ) * β * r) := by ring
    _ = (2 * Cp) * (A.card : ℝ) * Real.exp (-(7 / 288 : ℝ) * β * (r : ℝ)) := by
      congr 2

end TiltedIsing.Impl.Ising
end

