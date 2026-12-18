-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineRestrictedBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthActivity

import Mathlib.Tactic

/-! # The dimensionless output of a positive branching covariance birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The actual positive branching seed pays two ordinary activities, or
one ordinary and one tagged activity under the birth restriction. Both
charts measure the fixed trim and dimensionless readout. The scalar
direction is inserted once in the selected tree line or cofactor. -/
theorem KernelChart.item4_positiveBranchBirth_activity_of_split (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ L : ℝ, 0 < L ∧ ∀ {j : ℕ} (V dV : JetKernel D.p)
      (u du : ℕ → JetFlowLocalVector × ℂ) (g dg : ℕ → JetKernelOneStepPairingData D.p),
      @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
      ∀ (z : ℂ) (b c₁ cΓ η x m : ℝ), 1 ≤ b → 0 < c₁ → 0 < cΓ → 0 < η → 0 ≤ x → 0 ≤ m →
      let k := j + 1
      let H : Hist k := fun i => u i.val
      let ζ := 1 + KernelChart.z H
      let s := infraredScale D.shell k
      let R := (D.item4AddressedOut V u g j).map (D.rem k)
      let U := D.taylorMarkInput H R
      let G := rescalePairing (g k) ζ⁻¹
      let T := dg k
      let d (i : ℕ) := rescalePairing (dg i) z
      ζ ≠ 0 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
      2 * (c₁ / cΓ) * x ≤ 1 →
      (match D.loc with
      | .taylor =>
        Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl T (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ)) ∧
        (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x ∧
        (∑' i : {i : U.Ix // U.initialR i = true}, wickJoinedNormAt (U.term i.val) κ b s) ≤ ENNReal.ofReal m
      | .sine =>
        ∃ (M : ℝ) (S : SineBranchShellControl G κ s c₁ cΓ M)
          (S' : SineBranchShellControl T κ s (η * c₁) (η * cΓ) M),
          S.radius = S'.radius ∧ 0 < S.radius ∧
          (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) ∧
          (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ q : sineAddressComponents a,
            D.sineInputActivity H R a q κ b s S.radius) ≤ ENNReal.ofReal x ∧
          (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤ ENNReal.ofReal m) →
      let K := D.item4Seed V dV u du g d k .branch
      let C := L * (500 * (2 * (c₁ / cΓ)))
      (∑' i, D.item4OutputActivity k κ b (K.term i)) ≤ ENNReal.ofReal (C * (‖z‖ * η) * x ^ 2) ∧
      (∑' i : {i // K.initialR i = true}, D.item4OutputActivity k κ b (K.term i.val)) ≤
        ENNReal.ofReal (C * (‖z‖ * η) * x * m) := by
  classical
  obtain ⟨cap, hcap, hOut⟩ := D.item4_outputActivity_sum_le_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨L, hL, hOut⟩ := hOut κ hκ hk
  refine ⟨L, hL, ?_⟩
  intro j V dV u du g dg hv z b c₁ cΓ η x m hb h₁ hΓ hη hx hm k H ζ s R U G T d hz hGram hSmall hData K C
  let sampler : JetSamplingKernel := D.sampler
  let C₀ := 500 * (2 * (c₁ / cΓ))
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hFull : 0 ≤ C₀ * (‖z‖ * η) * x ^ 2 := by positivity
  have hTag : 0 ≤ C₀ * (‖z‖ * η) * x * m := by positivity
  suffices h :
      (∑' i, (wickJoinedReweight (K.term i) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (C₀ * (‖z‖ * η) * x ^ 2) ∧
      (∑' i : {i // K.initialR i = true}, (wickJoinedReweight (K.term i.val) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (C₀ * (‖z‖ * η) * x * m) by
    exact ⟨(hOut b hb k hv K.term _ hFull h.1).trans_eq
      (congrArg ENNReal.ofReal (by dsimp only [C, C₀]; ring)),
      (hOut b hb k hv (fun i : {i // K.initialR i = true} => K.term i.val) _ hTag h.2).trans_eq
        (congrArg ENNReal.ofReal (by dsimp only [C, C₀]; ring))⟩
  let At (loc : Loc) : Item4Seed D.p (Item4SeedIx loc (j + 1) .branch) :=
    match loc with
    | .taylor =>
      ⟨fun i => wickMarkedRoot G (rescalePairing T z) s ζ i.1.2.1.family i.1.2.1.mask
        (fun l => U.term (i.1.2.2 l)) i.2,
        fun i => decide (∃ l, U.initialR (i.1.2.2 l) = true), fun i => i.2.2.2.isLeft⟩
    | .sine =>
      ⟨fun i => wickMarkedRoot G (rescalePairing T z) s ζ i.1.2.1.family i.1.2.1.mask
        (fun l => D.sineInputComponent H R (i.1.2.2 l) (i.2.1 l)) i.2.2,
        fun i => decide (∃ l, U.initialR (i.1.2.2 l) = true), fun i => i.2.2.2.2.isLeft⟩
  let E (loc : Loc) : Prop :=
    let B := At loc
    (∑' i, (wickJoinedReweight (B.term i) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (C₀ * (‖z‖ * η) * x ^ 2) ∧
      (∑' i : {i // B.initialR i = true}, (wickJoinedReweight (B.term i.val) κ s).pretrimNorm κ b s) ≤
        ENNReal.ofReal (C₀ * (‖z‖ * η) * x * m)
  change E D.loc
  by_cases hD : D.loc = .taylor
  · rw [hD] at hData
    rw [hD]
    obtain ⟨⟨S⟩, ⟨S'⟩, hX, hR⟩ := hData
    have h := U.item4_plainBranchCovariance_pretrimMass_of_joined D.shell k hκ.le
      (zero_lt_one.trans_le hb) S S' hη ζ z hz hGram x m hx hm hSmall hX hR
    exact h
  · have hD' : D.loc = .sine := by
      cases hl : D.loc
      · exact (hD hl).elim
      · rfl
    rw [hD'] at hData
    rw [hD']
    obtain ⟨M, S, S', hSS', hR, hFin, hX, hM⟩ := hData
    have h := D.item4_sineBranchCovariance_pretrimMass_of_splitBudget H R hκ.le
      (zero_lt_one.trans_le hb) hη S S' hSS' hR z hz hGram hFin x m hx hm hSmall hX hM
    exact h

end TiltedIsing.Impl.RG.Packet3
