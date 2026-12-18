-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ScaledReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ScaledReserve
import Mathlib.Tactic

/-! # The initial tag at the moving shell-zero endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The shell-zero ordinary fixed remainder and its initial-tagged
subfamily have mass proportional to the actual displaced endpoint
activity. The constant and the activity threshold precede the endpoint
and the observation depth. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_firstTaggedOrdinaryMass_of_endpointBudget (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
      ∀ b c₁ cΓ : ℝ, 1 ≤ b → 0 < c₁ → 0 < cΓ →
      1 / Real.sqrt 2 + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 →
      ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
        ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ : ℝ),
          0 ≤ δ → δ ≤ P.activity → P.activity ≤ ε₀ →
          κ.val ≤ Q.κ → b ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
          wickJoinedNormAt P.V κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          (P.history 0).2 = 0 → 0 < P.relativeActivity 0 →
          @JetSamplingKernel.Valid D.sampler D.shell 1 →
          JetKernelTreeShellControl (P.basePair 0) (κ.val * Real.sqrt (Real.sqrt 2))
            (infraredScale D.shell 0) c₁ cΓ →
          JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2))
            (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
          ∀ x ∈ ball (0 : Item4EndpointCoordinates D.p Q J) 1,
            let a := x.pencil P.activity P.relativeActivity P.ratio
            let u := P.history + a.history
            let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
            let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
            let O := D.item4AddressedOut V u g 0
            let t := infraredScale D.shell 1
            let F (i : O.Ix) := wickJoinedNormAt (D.rem 1 (O.term i)) κ.val b t
            let m := δ + P.activity * x.endpointNorm
            (∑' i, F i) ≤ ENNReal.ofReal (C * m) ∧
            (∑' i : {i : O.Ix // O.initialR i = true}, F i.val) ≤
              ENNReal.ofReal (C * m * memory (3 / 4) 1 0) := by
  obtain ⟨cap, hcap, H₀⟩ := D.firstPencil_mass_of_joined
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ b c₁ cΓ hb hc₁ hcΓ hGram
  obtain ⟨C₀, hC₀, hOut⟩ := H₀ κ.val κ.property hκ
  obtain ⟨A, hA, hIn⟩ := Item4Pencil.firstInputMass_of_endpointBudget (D := D) κ b hb
  let q := memory (3 / 4) 1 0
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [memory])
  let C := C₀ * A / q
  let E := 2 * (c₁ / cΓ) * A
  have hE : 0 < E := mul_pos (mul_pos (by norm_num) (div_pos hc₁ hcΓ)) hA
  refine ⟨C, E⁻¹, div_pos (mul_pos hC₀ hA) hq, inv_pos.mpr hE, ?_⟩
  intro J Q P δ hδ hδε hε hkQ hbQ hs hV hzero hη hv S T x hx a u g V O t F m
  have hP := hδ.trans hδε
  have hx₁ : x.endpointNorm ≤ 1 :=
    (norm_fst_le x).trans (mem_ball_zero_iff.mp hx).le
  have hm : 0 ≤ m := add_nonneg hδ (mul_nonneg hP (norm_nonneg _))
  have hbdd : m ≤ 2 * P.activity := by
    have he := mul_le_mul_of_nonneg_left hx₁ hP
    dsimp only [m]
    linarith
  have hAct : E * P.activity ≤ 1 :=
    (mul_le_mul_of_nonneg_left hε hE.le).trans_eq (mul_inv_cancel₀ hE.ne')
  have hSmall : (c₁ / cΓ) * (A * m) ≤ 1 := by
    calc
      _ ≤ (c₁ / cΓ) * (A * (2 * P.activity)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbdd hA.le) (div_nonneg hc₁.le hcΓ.le)
      _ = E * P.activity := by dsimp only [E]; ring
      _ ≤ 1 := hAct
  let U := D.rootInput (j := 0) (fun i => u i.val) (D.initialRoots V)
  have hU := hIn P δ hδ hP hkQ hbQ hs hV hzero x
  have hθ : ‖a.1.covariance 0‖ ≤ (P.relativeActivity 0)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hη).2
    exact (item4_covariance_norm_mul_le P x 0 (Nat.zero_le J) hη).trans (mem_ball_zero_iff.mp hx).le
  have hOut₀ := (hOut U hv hb hη S T hGram (A * m) (mul_nonneg hA.le hm) hSmall hU
    (a.1.covariance 0) hθ).2
  let root := D.pairedRootOut V u g 0
  let e := (Equiv.cast (D.pairedRootOut_ix V u g 0)).symm
  have hOut' : (∑' i, F i) ≤ ENNReal.ofReal (C₀ * (A * m)) :=
    (e.tsum_eq (fun i => wickJoinedNormAt (D.rem 1 (root.term i)) κ.val b t)).trans_le hOut₀
  have hscale : C * m * q = C₀ * (A * m) := by
    dsimp only [C]
    calc
      _ = (C₀ * A / q * q) * m := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hq.ne']; ring
  have hC : C₀ * (A * m) ≤ C * m := by
    rw [← hscale]
    exact mul_le_of_le_one_right (mul_nonneg (div_pos (mul_pos hC₀ hA) hq).le hm) hq₁
  refine ⟨hOut'.trans (ENNReal.ofReal_le_ofReal hC), ?_⟩
  have hTag := ENNReal.tsum_comp_le_tsum_of_injective
    (f := (Subtype.val : {i : O.Ix // O.initialR i = true} → O.Ix)) Subtype.val_injective F
  exact hTag.trans (hOut'.trans_eq (congrArg ENNReal.ofReal hscale.symm))

end TiltedIsing.Impl.RG.Packet3
