-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4
import Mathlib.Tactic

/-! # Item 4 on a chart with its own sampler -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The item-4 reserves and signed differential on a prescribed chart.
The body is the conclusion of `KernelChart.Item4` after its two 
identifications. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] def KernelChart.Item4Conclusion (D : KernelChart) (c₁ cΓ M κ₀ ℓ : ℝ) : Prop :=
  0 < c₁ → 0 < cΓ → 1 ≤ M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
  ∃ (κ κWide b bWide ε₀ C rWide r : ℝ) (hκ : 0 < κ) (hκWide : κ < κWide)
    (hb : 1 ≤ b) (hbWide : 2 * b ≤ bWide),
    κWide ≤ κ₀ ∧
    0 < ε₀ ∧ ε₀ ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    0 < C ∧ 0 < r ∧ r < rWide ∧ rWide < 1 ∧
    (1 + rWide) * ε₀ ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    let θ : {x : ℝ // 0 < x} :=
      ⟨Real.sqrt 2 * κWide, mul_pos (Real.sqrt_pos.2 (by norm_num)) (hκ.trans hκWide)⟩
    ∀ (ε : ConditionalRGDegreeParameter) (W : RenormalizedQuasiparticleInteraction)
      (hp : W.fermiPoint = D.p)
      (δ : ℝ) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ ε₀ → 0 ≤ δ → δ ≤ ε.val → (h 0).2 = 0 →
      1 + zRef ≠ 0 →
      conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
      (∀ k ≤ J, 0 < η k) →
      Nonempty (JetKernelTreeShellControl (D.pair (j := 0) (fun i => h i.val))
        θ.val (infraredScale D.shell 0) c₁ cΓ) →
      Nonempty (JetKernelTreeShellControl (dg 0)
        θ.val (infraredScale D.shell 0) (η 0 * c₁) (η 0 * cΓ)) →
      (∀ k < J,
        let H : Hist (k + 1) := fun i => h i.val
        let s := infraredScale D.shell (k + 1)
        ‖(h (k + 1)).1‖ ≤ ε.val ∧ ‖(h (k + 1)).2‖ ≤ ε.val ∧
        match D.loc with
        | .taylor =>
          Nonempty (JetKernelTreeShellControl (D.oldUnitPair H) θ.val s c₁ cΓ) ∧
          Nonempty (JetKernelTreeShellControl (dg (k + 1)) θ.val s
            (η (k + 1) * c₁) (η (k + 1) * cΓ))
        | .sine =>
          Nonempty (SineBranchShellControl (D.oldUnitPair H) θ.val s c₁ cΓ M) ∧
          Nonempty (SineBranchShellControl (dg (k + 1)) θ.val s
            (η (k + 1) * c₁) (η (k + 1) * cΓ) M)) →
      let V : JetKernel D.p := hp ▸ W.toJetKernel
      let Qin : JetKernelTreeNormParameters := ⟨θ.val, 2 * bWide, infraredScale D.shell 0,
        mul_pos (by norm_num) ((mul_pos (by norm_num) (zero_lt_one.trans_le hb)).trans_le hbWide),
        div_pos D.shell.dStar.property (by positivity)⟩
      let Qout : JetKernelTreeNormParameters := ⟨κ, b, infraredScale D.shell (J + 1),
        zero_lt_one.trans_le hb, div_pos D.shell.dStar.property (by positivity)⟩
      let P : Item4Pencil D := ⟨V, h, dg, η, ε.val, zRef⟩
      ∃ L : Item4Lift D Qin Qout J,
        P.NormalReserve L rWide r ∧ P.BirthDifferential L r δ κ b C ∧ P.HasDifferential L r

/-- The item-4 statement specializes the common conclusion to its chart. -/
theorem KernelChart.item4_eq_item4Conclusion (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (c₁ cΓ M κ₀ ℓ : ℝ) :
    D.Item4 A c₁ cΓ M κ₀ ℓ =
      (D.sampler = jetF54SamplingKernel A → D.shell = A.shell →
        D.Item4Conclusion c₁ cΓ M κ₀ ℓ) := rfl

end TiltedIsing.Impl.RG.Packet3
