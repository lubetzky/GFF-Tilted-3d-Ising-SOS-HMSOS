-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointRestrictionSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4TaggedObservation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceBirthBall

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import Mathlib.Tactic

/-! # The prescribed endpoint birth on both moving charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- On a moving old-unit pairing a local replacement pays its
dimensionless prescribed direction. Its two charts use the literal
ordered selected-child addresses with the same normalization. -/
theorem KernelChart.item4_localBirthActivity_of_preparedMass (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ b cΓ M : ℝ, 1 ≤ b → 0 < cΓ → 1 ≤ M →
      ∃ C : ℝ, 0 < C ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p) {c₁ : ℝ},
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        let s := infraredScale D.shell (j + 1)
        let ζ := 1 + KernelChart.z H
        ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        ∀ x ε : ℝ, 0 ≤ x → 0 ≤ ε → (c₁ / cΓ) * x ≤ 1 →
        let U := D.taylorMarkInput H R
        (match D.loc with
          | .taylor => Nonempty (JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
              (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x
          | .sine =>
            ∃ S : SineBranchShellControl g κ s c₁ cΓ M,
              (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) ∧
              (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ w : sineAddressComponents a,
                D.sineInputActivity H R a w κ b s S.radius) ≤ ENNReal.ofReal x) →
        ∀ (q : ℂ) (v : JetFlowLocalVector × ℂ), ‖q‖ ≤ ε →
        let K (i : Bool) := if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
          else D.embed (j + 1) ⟨v.1.1, v.1.2.1, 0⟩
        let F (i : EndpointMarkStepIx U.Ix Bool) := (U.endpointMarkedContract g K i).normalize ζ
        (∑' i, D.item4OutputActivity (j + 1) κ b (F i)) ≤ ENNReal.ofReal (C * (‖v.1‖ + ε * ‖v.2‖)) := by
  cases hD : D.loc
  · obtain ⟨cap, hcap, hOut⟩ := D.item4_outputActivity_sum_le_of_joinedPretrim
    refine ⟨cap, hcap, fun κ hκ hk b cΓ M hb hcΓ hM => ?_⟩
    obtain ⟨L, hL, hOut⟩ := hOut κ hκ hk
    let A := (10 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * (6 * b ^ 2 + 5 * b ^ 4)
    have hA : 0 < A := by
      have h := jetKernelOneStep_le_self_constant 0
      norm_num at h
      have h₀ : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [h]
      dsimp only [A]
      positivity
    refine ⟨L * A, mul_pos hL hA, ?_⟩
    intro j H R g c₁ hv s ζ hz hGram x ε hx hε hsmall U hData q v hq K F
    obtain ⟨⟨S⟩, hU⟩ := hData
    have h := D.item4_taylorLocalBirth_pretrim_of_joined hD H R g κ b c₁ cΓ x ε hb hκ.le hx hε
      q v hq S hz hGram hsmall hU
    exact (hOut b hb (j + 1) hv F (A * (‖v.1‖ + ε * ‖v.2‖)) (by positivity)
      (h.trans_eq (congrArg ENNReal.ofReal (by dsimp only [A]; ring)))).trans_eq
        (congrArg ENNReal.ofReal (by ring))
  · obtain ⟨cap, hcap, hSine⟩ := D.item4_sineLocalBirth_activity_of_split hD
    refine ⟨cap, hcap, fun κ hκ hk b cΓ M hb hcΓ hM => ?_⟩
    obtain ⟨C, hC, hSine⟩ := hSine κ hκ hk b cΓ M hb hcΓ hM
    refine ⟨C, hC, ?_⟩
    intro j H R g c₁ hv s ζ hz hGram x ε hx hε hsmall U hData q v hq K F
    obtain ⟨S, hFinite, hU⟩ := hData
    exact hSine H R g hv S hz hGram hFinite x hx hsmall hU ε q v hε hq

/-- Sum the literal local part of the endpoint birth by expressing it
on the old-unit normalized selected-child address. -/
theorem Item4Pencil.item4_localBirthMass_eq_oldUnit
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D)
    (x v : Item4EndpointCoordinates D.p Q J) (j : ℕ) (κ b : ℝ) :
    let p := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + p.history
    let g := D.item4Pair P.history u P.covarianceDirection p.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let H : Hist (j + 1) := fun l => u l.val
    let ζ := 1 + KernelChart.z H
    let G := (P.basePair (j + 1)).perturb (P.covarianceDirection (j + 1)) (p.1.covariance (j + 1))
    let R := (D.item4AddressedOut V u g j).map (D.rem (j + 1))
    let U := D.taylorMarkInput H R
    let K := P.localInputVariation j x v
    let F (i : EndpointMarkStepIx U.Ix Bool) := (U.endpointMarkedContract G K i).normalize ζ
    ζ ≠ 0 →
    (∑' i : SingleMarkStepIx (Item4RootIx j) Bool,
      D.item4OutputActivity (j + 1) κ b ((P.seed x v (j + 1) .endpoint).term (.inl i))) =
      ∑' i, D.item4OutputActivity (j + 1) κ b (F i) := by
  intro p u g V H ζ G R U K F hζ
  have hG : rescalePairing (g (j + 1)) ζ⁻¹ = G := item4_rescalePairing_cancel G ζ hζ
  let J (W : KernelRoots D.p) :=
    ∑' i : EndpointMarkStepIx W.Ix Bool,
      D.item4OutputActivity (j + 1) κ b ((W.endpointMarkedContract G K i).normalize ζ)
  calc
    _ = J (D.oldUnitRootInput H (R.insert (D.oldLocal H))) := by
      apply tsum_congr
      intro i
      let W := D.oldUnitRootInput H (R.insert (D.oldLocal H))
      let T (P₀ : JetKernelOneStepPairingData D.p) :=
        D.item4OutputActivity (j + 1) κ b ((W.endpointMarkedContract P₀ K i).normalize ζ)
      exact congrArg T hG
    _ = J U := congrArg J (D.taylorMarkInput_eq H R).symm
    _ = _ := rfl

end TiltedIsing.Impl.RG.Packet3
