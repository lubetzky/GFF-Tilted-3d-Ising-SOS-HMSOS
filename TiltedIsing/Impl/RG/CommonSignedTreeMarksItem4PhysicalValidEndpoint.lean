-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidConclusion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalEndpointScale
import Mathlib.Tactic

/-! # Embed a physical endpoint in the sampler-general signed reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The common item-4 conclusion supplies the signed lift with the full
physical endpoint in its independent Banach coordinate. The zero pencil
centre preserves the Fermi geometry. The same reserves apply at every
admissible history with the chart's Taylor or sine shell controls. -/
theorem KernelChart.item4Physical_endpoint_of_item4Conclusion
    {D : KernelChart} {c₁ cΓ M κ₀ ℓ : ℝ} (hItem4 : D.Item4Conclusion c₁ cΓ M κ₀ ℓ)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 1 ≤ M) (hκ₀ : 0 < κ₀) (hℓ : 0 < ℓ)
    (hℓ₁ : ℓ ≤ 1 / 192) :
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
      (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ ε₀ → (h 0).2 = 0 →
      1 + zRef ≠ 0 →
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
      let Qin : JetKernelTreeNormParameters := ⟨θ.val, 2 * bWide, infraredScale D.shell 0,
        mul_pos (by norm_num) ((mul_pos (by norm_num) (zero_lt_one.trans_le hb)).trans_le hbWide),
        div_pos D.shell.dStar.property (by positivity)⟩
      let Qout : JetKernelTreeNormParameters := ⟨κ, b, infraredScale D.shell (J + 1),
        zero_lt_one.trans_le hb, div_pos D.shell.dStar.property (by positivity)⟩
      letI inputNorm := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Qin
      ∀ V : JetKernel D.p, wickJoinedNormAt V Qin.κ Qin.ρ Qin.s < ENNReal.ofReal (ε.val * r) →
      let P : Item4Pencil D := ⟨JetKernel.zero D.p, h, dg, η, ε.val, zRef⟩
      ∃ (y : Item4EndpointCoordinates D.p Qin J) (L : Item4Lift D Qin Qout J),
        y.endpoint.smul (ε.val : ℂ) = V ∧ y.2 = 0 ∧ y ∈ ball 0 r ∧
        P.NormalReserve L rWide r ∧ P.BirthDifferential L r 0 κ b C ∧ P.HasDifferential L r := by
  obtain ⟨κ, κWide, b, bWide, ε₀, C, rWide, r, hκ, hκWide, hb, hbWide,
      hκCap, hε₀, hεCap, hC, hr, hrWide, hr₁, hCap, hLift⟩ :=
    hItem4 hc₁ hcΓ hM hκ₀ hℓ hℓ₁
  refine ⟨κ, κWide, b, bWide, ε₀, C, rWide, r, hκ, hκWide, hb, hbWide,
    hκCap, hε₀, hεCap, hC, hr, hrWide, hr₁, hCap, ?_⟩
  intro θ ε W hp h J dg η zRef hε hz hRef hη hBase hTangent hShell Qin Qout V hV P
  obtain ⟨Z, hZ, hZero, hMass⟩ := physicalItem4_exists_zeroEndpoint W
  have hCast {p q r : Fin 2 → ℝ × ℝ} (e : p = q) (f : q = r) (K : JetKernel p) :
      ((e.trans f) ▸ K) = (f ▸ (e ▸ K)) := by
    cases e
    cases f
    rfl
  have hCastZero {p q : Fin 2 → ℝ × ℝ} (e : p = q) :
      (e ▸ JetKernel.zero p) = JetKernel.zero q := by
    cases e
    rfl
  have hEndpoint : (hZ.trans hp ▸ Z.toJetKernel) = JetKernel.zero D.p := by
    rw [hCast hZ hp, hZero]
    exact hCastZero hp
  have hInput : conditionalRGInfraredEndpointNorm ε D.shell.dStar θ Z.kernel ≤ ENNReal.ofReal 0 := by
    rw [hMass]
    simp
  have hPencil := hLift ε Z (hZ.trans hp) 0 h J dg η zRef hε le_rfl ε.property.1.le
    hz hRef hInput hη hBase hTangent hShell
  have hLift' : ∃ L : Item4Lift D Qin Qout J,
      P.NormalReserve L rWide r ∧ P.BirthDifferential L r 0 κ b C ∧ P.HasDifferential L r := by
    simpa only [hEndpoint] using hPencil
  obtain ⟨L, hNormal, hBirth, hDiff⟩ := hLift'
  obtain ⟨y, hY, hYzero, hYball⟩ :=
    Item4EndpointCoordinates.exists_scaledEndpoint_of_joinedMass Qin J V ε.property.1 hr hV
  exact ⟨y, L, hY, hYzero, hYball, hNormal, hBirth, hDiff⟩

end TiltedIsing.Impl.RG.Packet3
