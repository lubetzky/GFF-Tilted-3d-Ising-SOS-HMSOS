-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CommonReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalEndpointScale
import Mathlib.Tactic

/-! # The reserved pencil with a full independent endpoint coordinate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Obtain the selected reserve at the zero interaction with the supplied
Fermi geometry. The physical endpoint can enter the full kernel
coordinate, where its activity is counted at the selected base point. -/
theorem KernelChart.Item4ReserveAt.zeroEndpoint
    {D : KernelChart} {c₁ cΓ M κ₀ ℓ : ℝ} {R : Item4ReserveConstants}
    {Result : ∀ {J : ℕ} {Qin Qout : JetKernelTreeNormParameters}, Item4Pencil D → ℝ → Prop}
    (h : D.Item4ReserveAt c₁ cΓ M κ₀ ℓ R
      (fun {J Qin Qout} => Result (J := J) (Qin := Qin) (Qout := Qout)))
    (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p) :
    let θ : {x : ℝ // 0 < x} :=
      ⟨Real.sqrt 2 * R.κWide, mul_pos (Real.sqrt_pos.2 (by norm_num))
        (mul_pos (by norm_num) R.κ_pos)⟩
    ∀ (ε : ConditionalRGDegreeParameter) (u : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
      (dg : ℕ → JetKernelOneStepPairingData D.p) (η : ℕ → ℝ) (zRef : ℂ),
      ε.val ≤ R.ε₀ → (u 0).2 = 0 → 1 + zRef ≠ 0 →
      (∀ k ≤ J, 0 < η k) →
      Nonempty (JetKernelTreeShellControl (D.pair (j := 0) (fun i => u i.val))
        θ.val (infraredScale D.shell 0) c₁ cΓ) →
      Nonempty (JetKernelTreeShellControl (dg 0)
        θ.val (infraredScale D.shell 0) (η 0 * c₁) (η 0 * cΓ)) →
      (∀ k < J,
        let H : Hist (k + 1) := fun i => u i.val
        let s := infraredScale D.shell (k + 1)
        ‖(u (k + 1)).1‖ ≤ ε.val ∧ ‖(u (k + 1)).2‖ ≤ ε.val ∧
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
      Result (J := J) (Qin := Qin) (Qout := Qout) ⟨JetKernel.zero D.p, u, dg, η, ε.val, zRef⟩ 0
    := by
  intro θ ε u J dg η zRef hε hu hζ hη h₀ hD₀ hShell Qin Qout
  obtain ⟨Z, hP, hZero, hMass⟩ := physicalItem4_exists_zeroEndpoint W
  obtain ⟨_, _, _, _, _, _, hResult⟩ := h
  let hZ := hP.trans hp
  have hCast {p q r : Fin 2 → ℝ × ℝ} (e : p = q) (f : q = r) (K : JetKernel p) :
      ((e.trans f) ▸ K) = (f ▸ (e ▸ K)) := by
    subst q
    subst r
    rfl
  have hCastZero {p q : Fin 2 → ℝ × ℝ} (e : p = q) :
      (e ▸ JetKernel.zero p) = JetKernel.zero q := by
    subst q
    rfl
  have hV : (hZ ▸ Z.toJetKernel) = JetKernel.zero D.p := by
    have ht := hCast hP hp Z.toJetKernel
    rw [hZero, hCastZero hp] at ht
    exact ht
  have hInput : conditionalRGInfraredEndpointNorm ε D.shell.dStar θ Z.kernel ≤ ENNReal.ofReal 0 := by
    rw [hMass]
    simp
  have hA := hResult ε Z hZ 0 u J dg η zRef hε le_rfl ε.property.1.le hu hζ hInput hη h₀ hD₀ hShell
  simpa only [hV] using hA

end TiltedIsing.Impl.RG.Packet3
