-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PrescribedDifferential
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidRestrictedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidSignedReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksBetaReadoutDerivative
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import Mathlib.Tactic

/-! # Fréchet differentiability with the supplied reference ratio -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- On the named reserve, the marked series determines the
Fréchet derivative of the action and its quartic readout throughout the
inner ball. The fixed remainder and the reference-normalized beta
are Fréchet differentiable there with the prescribed derivative.
See §5.4.1 [`sec:infrared-scales`]; Lemma 5.22 [`lem:reference-history-derivatives`]. -/
theorem KernelChart.item4_prescribed_hasFDerivAt_of_valid (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1))
    (c₁ cΓ M κ₀ ℓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M)
    (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1 / 192) :
    let R := D.item4ReserveConstantsOfValid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    let θ : {x : ℝ // 0 < x} := ⟨Real.sqrt 2 * R.κWide, mul_pos (Real.sqrt_pos.2 (by norm_num))
      (mul_pos (by norm_num) R.κ_pos)⟩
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
      P.HasDifferential L item4InnerRadius := by
  intro R θ ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell Qin Qout P L
  obtain ⟨_, _, _, hrr, hr₁, _, hNorm⟩ :=
    D.item4_normalReserve_at_constants_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  have hN := hNorm ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell
  have hSum := D.item4_signedBirthSums_at_constants_of_valid hValid c₁ cΓ M κ₀ ℓ hc₁ hcΓ hM hκ₀ hℓ hℓ₁
    ε W hp δ h J dg η zRef hε hδ hδε hz hRef hW hη h₀ t₀ hShell
  exact P.hasDifferential_of_normalReserve_and_signed L hrr.le (hrr.trans hr₁).le
    R.κ_pos R.b_ge_one rfl hRef hN (fun x hx v => (hSum x hx v).1)

end TiltedIsing.Impl.RG.Packet3
