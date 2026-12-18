-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SignedReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidRestrictedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidSignedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidRestrictedMass

/-! # The signed birth differential on the common item 4 reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The canonical signed series represents the action and fixed-trim
differentials at every base point. The same lift and reserve carry the
quantitative restricted masses for all birth shells. -/
theorem KernelChart.item4_hasSum_birthDifferential_of_valid (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1))
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    let R := D.item4ReserveConstantsOfValid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    let θ : {x : ℝ // 0 < x} := ⟨Real.sqrt 2 * R.κWide, mul_pos (Real.sqrt_pos.2 (by norm_num))
      (mul_pos (by norm_num) R.κ_pos)⟩
    ∃ C : ℝ, 0 < C ∧
    ∀ (ε : ConditionalRGDegreeParameter) (W : RenormalizedQuasiparticleInteraction)
      (hp : W.fermiPoint = D.p) (δ : ℝ) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ R.ε₀ → 0 ≤ δ → δ ≤ ε.val → (h 0).2 = 0 → 1 + zRef ≠ 0 →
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
      let Qin : JetKernelTreeNormParameters := ⟨θ.val, 2 * R.bWide, infraredScale D.shell 0,
        mul_pos (by norm_num) (mul_pos (by norm_num) (zero_lt_one.trans_le R.b_ge_one)),
        div_pos D.shell.dStar.property (by positivity)⟩
      let Qout : JetKernelTreeNormParameters := ⟨R.κ, R.b, infraredScale D.shell (J + 1),
        zero_lt_one.trans_le R.b_ge_one, div_pos D.shell.dStar.property (by positivity)⟩
      let P : Item4Pencil D := ⟨hp ▸ W.toJetKernel, h, dg, η, ε.val, zRef⟩
      letI _normedInput := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
      letI _complexInput := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Qin
      let L := P.canonicalLift (Qin := Qin) (Qout := Qout) (J := J)
      P.BirthDifferential L item4InnerRadius δ R.κ R.b C := by
  intro R θ
  obtain ⟨C, hC, hMass⟩ :=
    D.item4_restrictedMass_at_constants_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  have hSum := D.item4_signedBirthSums_at_constants_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  refine ⟨C, hC, ?_⟩
  intro ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell Qin Qout P L x hx v
  have hSigned := hSum ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell x hx v
  exact ⟨hSigned.1, hSigned.2,
    hMass ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell x hx v⟩

end TiltedIsing.Impl.RG.Packet3
