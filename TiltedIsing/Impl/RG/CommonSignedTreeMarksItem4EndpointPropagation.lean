-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointBirthBall
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceRestriction

import Mathlib.Tactic

/-! # The all-depth transfer of the positive prescribed endpoint birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The positive endpoint restrictions after the full marked suffix. -/
@[expose] def Item4Pencil.EndpointRestriction
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q J)
    (δ κ b C : ℝ) (k : Fin (J + 1)) : Prop :=
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let ε := (1 + ‖x‖) * P.activity
  let m := (δ + P.activity * x.endpointNorm) * memory (3 / 4) k.val 0
  let rate := C * memory (3 / 4) J k.val
  let I := Item4SuffixIx k.val (Item4SeedIx D.loc k.val .endpoint) (J - k.val)
  let F (i : I) := D.item4OutputActivity J κ b (P.mark x v ⟨k, .endpoint, i⟩)
  let tag (i : I) := (P.seed x v k.val .endpoint).initialR (item4BirthOccurrence (J - k.val) i)
  (∑' i, F i) ≤ ENNReal.ofReal (rate * (‖(d.history k.val).1‖ + ε * ‖(d.history k.val).2‖)) ∧
  (∑' i : {i : I // tag i = true}, F i.val) ≤ ENNReal.ofReal (rate * (m * ‖(d.history k.val).2‖))

/-- The endpoint suffix estimate at chosen numerical reserves. -/
@[expose] def KernelChart.Item4EndpointSuffixAt (D : KernelChart)
    (κ b c₁ cΓ M A C ε₀ : ℝ) : Prop :=
  ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ Cbirth : ℝ),
    0 ≤ δ → 0 ≤ P.activity → 0 ≤ Cbirth →
    ∀ (x v : Item4EndpointCoordinates D.p Q J) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
      let p := x.pencil P.activity P.relativeActivity P.ratio
      let u := P.history + p.history
      let g := D.item4Pair P.history u P.covarianceDirection p.1.covariance
      let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
      let R j := (D.item4AddressedOut V u g j).map (D.rem (j + 1))
      (∀ j < J,
        let H : Hist (j + 1) := fun i => u i.val
        let s := infraredScale D.shell (j + 1)
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) ∧
        ‖(H (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z H‖ ≤ ε ∧
        (∑' i, wickJoinedNormAt ((R j).term i) κ b s) ≤ ENNReal.ofReal (A * ε) ∧
        ∃ G : JetKernelOneStepPairingData D.p,
          g (j + 1) = rescalePairing G (1 + KernelChart.z H) ∧
          match D.loc with
          | .taylor => Nonempty (JetKernelTreeShellControl G (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
          | .sine => Nonempty (SineBranchShellControl G κ s c₁ cΓ M)) →
      ∀ k : Fin (J + 1), P.EndpointBirthMassAt x v δ κ b Cbirth k.val →
        P.EndpointRestriction x v δ κ b (C * Cbirth) k

/-- Transport the endpoint and initial-tagged ratio masses to any
observation shell with the same one-mark memory. -/
theorem KernelChart.item4_endpointRestriction_of_birth_and_prefix (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      Ctrim * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      D.Item4EndpointSuffixAt κ b c₁ cΓ M A C ε₀ := by
  obtain ⟨cap, hcap, hTail⟩ := D.item4_mark_restricted_activity_of_birth_and_widePrefix
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨Ctrim, hTrim, hTail⟩ := hTail κ hκ hk
  refine ⟨Ctrim, hTrim, ?_⟩
  intro b c₁ cΓ M A hb hc₁ hcΓ hM hA hGram hSelf
  obtain ⟨C, ε₀, hC, hε₀, hTail⟩ := hTail b c₁ cΓ M A hb hc₁ hcΓ hM hA hGram hSelf
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro J Q P δ Cbirth hδ hP hCbirth x v ε hε hεcap p u g V R hOrd k hBirth
  unfold Item4Pencil.EndpointRestriction
  intro d z m rate I F tag
  let q := ‖(d.history k.val).1‖ + z * ‖(d.history k.val).2‖
  let w := ‖(d.history k.val).2‖
  have hq : 0 ≤ q := by dsimp only [q, z]; positivity
  have hm : 0 ≤ m := mul_nonneg (add_nonneg hδ (mul_nonneg hP (norm_nonneg _)))
    (Real.rpow_nonneg (by norm_num) _)
  let S := Item4SeedIx D.loc k.val .endpoint
  let K := P.seed x v k.val .endpoint
  let mass (i : S) := D.item4OutputActivity k.val κ b (K.term i)
  let es : {i : S // True} ≃ S := Equiv.subtypeUnivEquiv (fun _ => trivial)
  let eo : {i : I // True} ≃ I := Equiv.subtypeUnivEquiv (fun _ => trivial)
  have hFull : (∑' i : {i : S // True}, mass i.val) ≤ ENNReal.ofReal (Cbirth * q) :=
    (es.tsum_eq mass).trans_le hBirth.1
  have hTag : (∑' i : {i : S // K.initialR i = true}, mass i.val) ≤ ENNReal.ofReal (Cbirth * (m * w)) :=
    hBirth.2.trans_eq (congrArg ENNReal.ofReal (by ring))
  have hFull' := hTail P x v ε hε hεcap hOrd k .endpoint (fun _ => True)
    (Cbirth * q) (mul_nonneg hCbirth hq) hFull
  have hTag' := hTail P x v ε hε hεcap hOrd k .endpoint (fun i => K.initialR i = true)
    (Cbirth * (m * w)) (mul_nonneg hCbirth (mul_nonneg hm (norm_nonneg _))) hTag
  exact ⟨((eo.tsum_eq F).symm.trans_le hFull').trans_eq (congrArg ENNReal.ofReal (by dsimp only [rate, q]; ring)),
    hTag'.trans_eq (congrArg ENNReal.ofReal (by dsimp only [rate, w]; ring))⟩

/-- The two positive endpoint bounds and the positive covariance
restrictions together are the corresponding clause of item 4. -/
theorem Item4Pencil.restrictedMass_of_positiveRestrictions
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (x v : Item4EndpointCoordinates D.p Q J) (δ κ b C : ℝ) (k : Fin (J + 1)) (hk : k.val ≠ 0)
    (hEnd : P.EndpointRestriction x v δ κ b C k) (hCov : P.CovarianceRestriction x v δ κ b C k) :
    P.RestrictedMass x v δ κ b C k := by
  unfold Item4Pencil.RestrictedMass
  simp only [ite_eq_right hk]
  exact ⟨hEnd.1, hEnd.2, hCov.1, hCov.2.1, hCov.2.2⟩

end TiltedIsing.Impl.RG.Packet3
