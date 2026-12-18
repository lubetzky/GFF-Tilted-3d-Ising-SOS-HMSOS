-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RestrictedSuffix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedMemory

import Mathlib.Tactic

/-! # Restricted birth masses on the canonical pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- On a controlled ordinary prefix, the positive mass of a restriction
on actual birth occurrences propagates with the same memory as the full
family. A single coefficient works for all selections and all observation
and birth depths. In particular the selection can retain both a covariance
kind and an ordinary initial tag. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_mark_restricted_activity_of_birth_and_widePrefix (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ Ctrim : ℝ, 0 < Ctrim ∧
      ∀ b c₁ cΓ M A : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ → 1 ≤ M → 0 ≤ A →
      Real.sqrt cΓ / b ≤ 6 / 125 →
      Ctrim * (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) ≤
        (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 →
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
        (x v : Item4EndpointCoordinates D.p Q J) (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        let a := x.pencil P.activity P.relativeActivity P.ratio
        let u := P.history + a.history
        let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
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
        ∀ (k : Fin (J + 1)) (c : Item4BirthChannel)
          (S : Item4SeedIx D.loc k.val c → Prop) (m : ℝ), 0 ≤ m →
          (∑' i : {i : Item4SeedIx D.loc k.val c // S i},
            D.item4OutputActivity k.val κ b ((P.seed x v k.val c).term i.val)) ≤ ENNReal.ofReal m →
          (∑' i : {i : Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val) //
              S (item4BirthOccurrence (J - k.val) i)},
            D.item4OutputActivity J κ b (P.mark x v ⟨k, c, i.val⟩)) ≤
            ENNReal.ofReal (C * m * memory (3 / 4) J k.val) := by
  obtain ⟨cap, hcap, hSuffix⟩ := D.item4_inheritedActivity_suffix_of_widePrefix
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨Ctrim, hCtrim, hSuffix⟩ := hSuffix κ hκ hk
  refine ⟨Ctrim, hCtrim, ?_⟩
  intro b c₁ cΓ M A hb hc₁ hcΓ hM hA hGram hSelf
  obtain ⟨C, ε₀, hC, hε₀, hSuffix⟩ := hSuffix b c₁ cΓ M A hb hc₁ hcΓ hM hA hGram hSelf
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro J Q P x v ε hε he a u g V R hOrd k c S m hm hSeed
  let I := Item4SeedIx D.loc k.val c
  let n := J - k.val
  let K : I → JetKernel D.p := (P.seed x v k.val c).term
  let F : {i : I // S i} → JetKernel D.p := fun i => K i.val
  have hkJ : k.val ≤ J := Nat.le_of_lt_succ k.isLt
  have hj : k.val + n = J := Nat.add_sub_of_le hkJ
  let Z := D.item4Propagate V u g k.val F n
  have hObs : (∑' i, D.item4OutputActivity (k.val + n) κ b (Z i)) ≤
      ENNReal.ofReal (C * m * memory (3 / 4) (k.val + n) k.val) :=
    (hSuffix ε m hε he hm V u g J k.val F hOrd hSeed n hj.le).2
  rw [hj] at hObs
  let E := {i : Item4SuffixIx k.val I n // S (item4BirthOccurrence n i)}
  have hTerm (i : E) : P.mark x v ⟨k, c, i.val⟩ = D.item4Propagate V u g k.val K n i.val := rfl
  calc
    _ = ∑' i : E, D.item4OutputActivity J κ b (D.item4Propagate V u g k.val K n i.val) :=
      tsum_congr (fun i : E => congrArg (D.item4OutputActivity J κ b) (hTerm i))
    _ = ∑' i, D.item4OutputActivity J κ b (Z i) :=
      D.item4Propagate_restricted_tsum V u g k.val K S n (D.item4OutputActivity J κ b)
    _ ≤ _ := hObs

end TiltedIsing.Impl.RG.Packet3
