-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceBirthBall
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RestrictedPropagation

import Mathlib.Tactic

/-! # The all-depth transfer of the positive covariance births -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The unary and branching covariance restrictions through the actual
suffix, with a separate bound for every kind and retained tag. -/
@[expose] def Item4Pencil.CovarianceRestriction
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q J)
    (δ κ b C : ℝ) (k : Fin (J + 1)) : Prop :=
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let a := ‖d.1.covariance k.val‖ * P.relativeActivity k.val
  let ε := (1 + ‖x‖) * P.activity
  let m := (δ + P.activity * x.endpointNorm) * memory (3 / 4) k.val 0
  let rate := C * memory (3 / 4) J k.val
  let I (c : Item4BirthChannel) := Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val)
  let mass (c : Item4BirthChannel) (i : I c) := D.item4OutputActivity J κ b (P.mark x v ⟨k, c, i⟩)
  let tag (c : Item4BirthChannel) (i : I c) :=
    (P.seed x v k.val c).initialR (item4BirthOccurrence (J - k.val) i)
  let line (c : Item4BirthChannel) (i : I c) :=
    (P.seed x v k.val c).treeLine (item4BirthOccurrence (J - k.val) i)
  (∑' i, mass .unary i) ≤ ENNReal.ofReal (rate * a * ε) ∧
  (∑' i, mass .branch i) ≤ ENNReal.ofReal (rate * a * ε ^ 2) ∧
  ∀ tree : Bool,
    (∑' i : {i : I .unary // line .unary i = tree}, mass .unary i.val) ≤
      ENNReal.ofReal (rate * a * ε) ∧
    (∑' i : {i : I .branch // line .branch i = tree}, mass .branch i.val) ≤
      ENNReal.ofReal (rate * a * ε ^ 2) ∧
    (∑' i : {i : I .unary // line .unary i = tree ∧ tag .unary i = true}, mass .unary i.val) ≤
      ENNReal.ofReal (rate * a * m) ∧
    (∑' i : {i : I .branch // line .branch i = tree ∧ tag .branch i = true}, mass .branch i.val) ≤
      ENNReal.ofReal (rate * a * ε * m)

/-- The covariance suffix estimate at chosen numerical reserves. -/
@[expose] def KernelChart.Item4CovarianceSuffixAt (D : KernelChart)
    (κ b c₁ cΓ M A C ε₀ : ℝ) : Prop :=
  ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ Cbirth : ℝ),
    0 ≤ δ → 0 ≤ P.activity → 0 ≤ Cbirth →
    (∀ k ≤ J, 0 < P.relativeActivity k) →
    P.PositiveCovarianceBirthMass (Q := Q) (J := J) δ κ b Cbirth →
    ∀ x ∈ Metric.ball (0 : Item4EndpointCoordinates D.p Q J) item4InnerRadius, ∀ v,
    ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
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
      ∀ k : Fin (J + 1), k.val ≠ 0 → P.CovarianceRestriction x v δ κ b (C * Cbirth) k

/-- The positive covariance seed bounds imply the all-depth
restrictions on a quantitative prefix. The tree-line and cofactor
subtypes use the same ordered occurrence family and the tagged bounds
use a positive restriction of the transferred initial-tag mass. -/
theorem KernelChart.item4_covarianceRestriction_of_birth_and_prefix (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      Ctrim * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      D.Item4CovarianceSuffixAt κ b c₁ cΓ M A C ε₀ := by
  obtain ⟨cap, hcap, hTail⟩ := D.item4_mark_restricted_activity_of_birth_and_widePrefix
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨Ctrim, hTrim, hTail⟩ := hTail κ hκ hk
  refine ⟨Ctrim, hTrim, ?_⟩
  intro b c₁ cΓ M A hb hc₁ hcΓ hM hA hGram hSelf
  obtain ⟨C, ε₀, hC, hε₀, hTail⟩ := hTail b c₁ cΓ M A hb hc₁ hcΓ hM hA hGram hSelf
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro J Q P δ Cbirth hδ hP hCbirth hη hBirth x hx v ε hε hεcap p u g V R hOrd k hk
  let j := k.val - 1
  have hsucc : j + 1 = k.val := by dsimp only [j]; omega
  have hj : j < J := by have := k.isLt; omega
  have hSeed : P.CovarianceBirthMassAt x v δ κ b Cbirth (j + 1) := hBirth x hx v j hj
  rw [hsucc] at hSeed
  dsimp only [Item4Pencil.CovarianceBirthMassAt] at hSeed
  unfold Item4Pencil.CovarianceRestriction
  intro d a z m rate I mass tag line
  have ha : 0 ≤ a := mul_nonneg (norm_nonneg _) (hη _ (Nat.le_of_lt_succ k.isLt)).le
  have hz : 0 ≤ z := mul_nonneg (add_nonneg zero_le_one (norm_nonneg _)) hP
  have hm : 0 ≤ m := mul_nonneg (add_nonneg hδ (mul_nonneg hP (norm_nonneg _)))
    (Real.rpow_nonneg (by norm_num) _)
  have hmrate : 0 ≤ memory (3 / 4) J k.val := Real.rpow_nonneg (by norm_num) _
  let S (c : Item4BirthChannel) := Item4SeedIx D.loc k.val c
  let F (c : Item4BirthChannel) (i : S c) :=
    D.item4OutputActivity k.val κ b ((P.seed x v k.val c).term i)
  have hFull (c : Item4BirthChannel) (q : ℝ) (hq : 0 ≤ q)
      (h : (∑' i, F c i) ≤ ENNReal.ofReal (Cbirth * q)) :
      (∑' i, mass c i) ≤ ENNReal.ofReal (rate * q) := by
    let es : {i : S c // True} ≃ S c := Equiv.subtypeUnivEquiv (fun _ => trivial)
    let eo : {i : I c // True} ≃ I c := Equiv.subtypeUnivEquiv (fun _ => trivial)
    have hS : (∑' i : {i : S c // True}, F c i.val) ≤ ENNReal.ofReal (Cbirth * q) :=
      (es.tsum_eq (F c)).trans_le h
    have h' := hTail P x v ε hε hεcap hOrd k c (fun _ => True)
      (Cbirth * q) (mul_nonneg hCbirth hq) hS
    exact ((eo.tsum_eq (mass c)).symm.trans_le h').trans_eq (congrArg ENNReal.ofReal (by
      dsimp only [rate]; ring))
  have hTagged (c : Item4BirthChannel) (q : ℝ) (hq : 0 ≤ q)
      (h : (∑' i : {i : S c // (P.seed x v k.val c).initialR i = true}, F c i.val) ≤
        ENNReal.ofReal (Cbirth * q)) :
      (∑' i : {i : I c // tag c i = true}, mass c i.val) ≤ ENNReal.ofReal (rate * q) :=
    (hTail P x v ε hε hεcap hOrd k c (fun i => (P.seed x v k.val c).initialR i = true)
        (Cbirth * q) (mul_nonneg hCbirth hq) h).trans_eq
      (congrArg ENNReal.ofReal (by dsimp only [rate]; ring))
  have hUnary := hFull .unary (a * z) (mul_nonneg ha hz)
    (hSeed.1.trans_eq (congrArg ENNReal.ofReal (by dsimp only [a, d, z]; ring)))
  have hBranch := hFull .branch (a * z ^ 2) (mul_nonneg ha (sq_nonneg z))
    (hSeed.2.2.1.trans_eq (congrArg ENNReal.ofReal (by dsimp only [a, d, z]; ring)))
  have hUTag := hTagged .unary (a * m) (mul_nonneg ha hm)
    (hSeed.2.1.trans_eq (congrArg ENNReal.ofReal (by dsimp only [a, d, m]; ring)))
  have hBTag := hTagged .branch (a * z * m) (mul_nonneg (mul_nonneg ha hz) hm)
    (hSeed.2.2.2.trans_eq (congrArg ENNReal.ofReal (by dsimp only [a, d, z, m]; ring)))
  rw [← mul_assoc] at hUnary hBranch hUTag
  have hBTag' := hBTag.trans_eq (congrArg ENNReal.ofReal
    (show rate * (a * z * m) = rate * a * z * m by ring))
  refine ⟨hUnary, hBranch, fun tree => ?_⟩
  have hSub (c : Item4BirthChannel) :
      Function.Injective (fun i : {i : I c // line c i = tree ∧ tag c i = true} =>
        (⟨i.val, i.property.2⟩ : {i : I c // tag c i = true})) :=
    by
      intro i j h
      exact Subtype.ext (congrArg (fun t : {i : I c // tag c i = true} => t.val) h)
  exact ⟨(ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hUnary,
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans hBranch,
    (ENNReal.tsum_comp_le_tsum_of_injective (hSub .unary) _).trans hUTag,
    (ENNReal.tsum_comp_le_tsum_of_injective (hSub .branch) _).trans hBTag'⟩

end TiltedIsing.Impl.RG.Packet3
