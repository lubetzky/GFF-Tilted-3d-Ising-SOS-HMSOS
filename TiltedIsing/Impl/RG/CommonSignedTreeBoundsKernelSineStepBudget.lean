-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchSplit
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryAddresses
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePreparedSelf
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineTaggedSelf

import Mathlib.Tactic

/-! # One positive remainder step on the complete sine-address family -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- Combine the actual carry, unary and branching address sums.
All local carry addresses cancel after the fixed sine projection.
The untagged unary contribution can also use the prescribed quartic. -/
theorem KernelChart.sineRemainder_step_joinedMass_of_splitBudget (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C Cₛ : ℝ, 0 < C ∧ 0 < Cₛ ∧ ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 1 ≤ b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance (D.oldUnitPair H).value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        let ζ := 1 + KernelChart.z H
        ‖KernelChart.z H‖ ≤ 1 / 96 →
        (∀ i, (R.term i).IsIrrelevant) →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        let I := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
        let U := D.rootInput H (R.insert (D.oldLocal H))
        let O := U.contract (D.pair H)
        let F (a : I) := ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s radius
        ∀ x m : ℝ, 0 ≤ x → 0 ≤ m → (c₁ / cΓ) * x ≤ 1 →
          (∑' i, F i) ≤ ENNReal.ofReal x →
          (∑' i : {i : R.Ix // R.initialR i = true}, wickJoinedNormAt (R.term i.val) κ b s) ≤
            ENNReal.ofReal m →
        let t := infraredScale D.shell (j + 2)
        let G (a : O.Ix) := wickJoinedNormAt (D.rem (j + 2) (O.term a)) κ b t
        let N := ∑' i, wickJoinedNormAt (R.term i) κ b s
        let q := ENNReal.ofReal (b ^ 4 * ‖ζ ^ 2 * (H (Fin.last (j + 1))).1.2.2‖)
        let c := ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)))
        let L := ENNReal.ofReal (Cₛ * (Real.sqrt cΓ / b) ^ 2)
        (∑' a, G a) ≤ c * N + L * (N + q) + ENNReal.ofReal (C * (c₁ / cΓ) * x ^ 2) ∧
          (∑' a : {a : O.Ix // O.initialR a = true}, G a.val) ≤
            (c + L) * ENNReal.ofReal m + ENNReal.ofReal (C * (c₁ / cΓ) * x * m) := by
  obtain ⟨cap₁, hcap₁, hbranch⟩ := D.sinePreparedBranch_joinedMass_of_splitBudget hD
  obtain ⟨cap₂, hcap₂, hself⟩ := D.sineRootInput_self_joinedMass_of_finiteAt hD
  obtain ⟨cap₃, hcap₃, htagged⟩ := D.sineRootInput_taggedSelf_joinedMass_of_finiteAt hD
  refine ⟨min cap₁ (min cap₂ cap₃), lt_min hcap₁ (lt_min hcap₂ hcap₃), fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, hbranch⟩ := hbranch κ hκ (hκcap.trans (min_le_left _ _))
  have hcap₂₃ := hκcap.trans (min_le_right _ _)
  obtain ⟨C₂, hC₂, hself⟩ := hself κ hκ (hcap₂₃.trans (min_le_left _ _))
  obtain ⟨C₃, hC₃, htagged⟩ := htagged κ hκ (hcap₂₃.trans (min_le_right _ _))
  refine ⟨C, max C₂ C₃, hC, hC₂.trans_le (le_max_left _ _), ?_⟩
  intro j H R hvalid s c₁ cΓ radius b S hS hr hs hb hR hline ζ hz hI hreserve I U O F x m
    hx hm hsmall hF hR₀ t G N q c L
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left] using hz
  have hne : ζ ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have S' : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell (j + 1)) c₁ cΓ := hs ▸ S
  have hR' i : wickJoinedNormAt (R.term i) κ b (infraredScale D.shell (j + 1)) < ⊤ := hs ▸ hR i
  obtain ⟨hcarry, hcarry₀⟩ :=
    D.sineRootInput_trimmedCarry_joinedMass_of_small hD H R κ b hκ hb' hz hI hR'
  have hu := hself b hb j hvalid H R c₁ cΓ S' hζ hreserve hR'
  have hu₀ := htagged b hb j hvalid H R c₁ cΓ S' hζ hreserve hR'
  obtain ⟨hbr, hbr₀⟩ :=
    (hbranch H R hvalid S hS hr hs hb hR hline hne hreserve x m hx hm hsmall hF hR₀).1
  have hL₂ : ENNReal.ofReal (C₂ * (Real.sqrt cΓ / b) ^ 2) ≤ L :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hL₃ : ENNReal.ofReal (C₃ * (Real.sqrt cΓ / b) ^ 2) ≤ L :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  obtain ⟨e, e₀⟩ := U.contract_sum_split (D.pair H) G
  constructor
  · rw [e]
    exact add_le_add (add_le_add (by simpa only [U, G, O, t, c, N, hs, KernelRoots.contract, Sum.elim_inl] using hcarry)
      ((by simpa only [U, G, O, t, N, q, ζ, hs] using hu : _ ≤ ENNReal.ofReal (C₂ * (Real.sqrt cΓ / b) ^ 2) * (N + q)).trans
        (mul_le_mul_left hL₂ _))) hbr
  · rw [e₀, add_mul]
    have huc : (∑' i : {i : R.Ix // R.initialR i = true},
        wickJoinedNormAt (R.term i.val) κ b (infraredScale D.shell (j + 1))) ≤ ENNReal.ofReal m := hs ▸ hR₀
    exact add_le_add (add_le_add (hcarry₀.trans (mul_le_mul_right huc c))
      (hu₀.trans (mul_le_mul' hL₃ huc))) hbr₀

end TiltedIsing.Impl.RG.Packet3
