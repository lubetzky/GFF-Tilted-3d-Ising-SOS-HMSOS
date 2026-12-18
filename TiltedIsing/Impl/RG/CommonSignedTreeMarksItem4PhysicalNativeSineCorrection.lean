-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSinePrimitive
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineValueReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalZeroReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Centre
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalEndpointScale
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalCorrectionLine
import Mathlib.Tactic

/-! # Bounded native reverse pencils in the outgoing action and trim norms -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Metric
open scoped ENNReal

/-- A reverse covariance error with the native primitive controls has
a bounded action and fixed trim throughout the common correction ball.
The estimates apply on the calibrated native sampler. -/
theorem chartTwoStartUnit_correctionPencil_of_primitive
    (D : InfraredShellData) {c₁ cΓ cap : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hcap : 0 < cap) (hPrim : ChartTwoStartUnitPrescribedPrimitive D c₁ cΓ cap) :
    let K := chartTwoStartUnitCandidate D
    ∃ (Qin : JetKernelTreeNormParameters) (Qout : ℕ → JetKernelTreeNormParameters)
      (ε₀ : ℝ) (N : ℕ → ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 96 ∧ (∀ J, 0 ≤ N J) ∧
      Qin.s = infraredScale D 0 ∧ 0 < Qin.κ ∧ Qin.κ ≤ cap ∧
      (∀ J, 0 < (Qout J).κ ∧ 1 ≤ (Qout J).ρ ∧ (Qout J).s = infraredScale D (J + 1)) ∧
      ∀ (W : RenormalizedQuasiparticleInteraction), W.fermiPoint = K.p →
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
      ∀ (V : JetKernel K.p),
        wickJoinedNormAt V Qin.κ Qin.ρ Qin.s < ENNReal.ofReal (ε.val * item4InnerRadius) →
      ∀ (J : ℕ) (x : Item4PhysicalHistory J), ‖x‖ ≤ ε.val →
      ∀ (e : ℕ → JetKernelOneStepPairingData K.p),
        Nonempty (JetKernelTreeShellControl (e 0) Qin.κ (infraredScale D 0) c₁ cΓ) →
        (∀ k < J, Nonempty (SineBranchShellControl (e (k + 1))
          Qin.κ (infraredScale D (k + 1)) c₁ cΓ (chartInnerLineRadius D))) →
        let u := item4PhysicalHistory x
        let p : Item4Pencil K := ⟨JetKernel.zero K.p, u, e, fun _ => 1, ε.val, 0⟩
        ∃ (y : Item4EndpointCoordinates K.p Qin J) (L : Item4Lift K Qin (Qout J) J),
          y.endpoint.smul (ε.val : ℂ) = V ∧ y.2 = 0 ∧ y ∈ ball 0 item4InnerRadius ∧
          p.NormalReserve L item4OuterRadius item4InnerRadius ∧
          (∀ w ∈ ball 0 item4InnerRadius, (0 < J → ‖L.action w‖ ≤ N J) ∧ ‖L.remainder w‖ ≤ N J) ∧
          (L.action y).val = K.step (j := J) (fun i => u i.val) (K.prescribed V u J) ∧
          (L.remainder y).val = K.rem (J + 1) (L.action y).val := by
  intro K
  let κ₀ := cap / Real.sqrt 2
  have hκ₀ : 0 < κ₀ := div_pos hcap (Real.sqrt_pos.2 (by norm_num))
  have hM : 1 ≤ chartInnerLineRadius D := le_max_left _ _
  obtain ⟨T, M, B, _, hB₀, hκT, he₀, hReserve⟩ :=
    K.item4Physical_valueReserve_of_valid (fun j => chartCellSampler_valid D (j + 1))
      c₁ cΓ (chartInnerLineRadius D) κ₀ (1 / 192) hc₁ hcΓ hM hκ₀ (by norm_num) le_rfl
  have hε : T.ε₀ ≤ 1 / 96 := by
    have h := hReserve.2.2.2.2.2.1.trans (min_le_left _ _)
    exact (le_mul_of_one_le_left he₀.le (by norm_num [item4OuterRadius])).trans h
  let θ : ℝ := Real.sqrt 2 * T.κWide
  have hθ : 0 < θ := mul_pos (Real.sqrt_pos.2 (by norm_num))
    (mul_pos (by norm_num) T.κ_pos)
  have hθcap : θ ≤ cap := by
    dsimp only [θ]
    rw [mul_comm]
    exact (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mp hκT
  let Qin : JetKernelTreeNormParameters :=
    ⟨θ, 2 * T.bWide, infraredScale D 0, by
      have := T.b_ge_one
      dsimp only [Item4ReserveConstants.bWide]
      positivity, div_pos D.dStar.property (by positivity)⟩
  let Qout (J : ℕ) : JetKernelTreeNormParameters :=
    ⟨T.κ, T.b, infraredScale D (J + 1), zero_lt_one.trans_le T.b_ge_one,
      div_pos D.dStar.property (by positivity)⟩
  let N (J : ℕ) := max (B J) M
  refine ⟨Qin, Qout, T.ε₀, N, he₀, hε, fun J => (hB₀ J).trans (le_max_left _ _), rfl, hθ, hθcap,
    fun J => ⟨T.κ_pos, T.b_ge_one, rfl⟩, ?_⟩
  intro W hW ε he V hV J x hx e hE₀ hE u p
  have hNorm (k : ℕ) : ‖(u k).1‖ ≤ ε.val ∧ ‖(u k).2‖ ≤ ε.val := by
    have h := (item4PhysicalHistory_norm_le x k).trans hx
    exact ⟨(norm_fst_le _).trans h, (norm_snd_le _).trans h⟩
  have hHalf (k : ℕ) : ‖(u k).2‖ ≤ 1 / 2 :=
    (hNorm k).2.trans (he.trans (hε.trans (by norm_num)))
  obtain ⟨⟨hTop, _⟩, hPos, _⟩ := hPrim hθ.le hθcap u 0 rfl rfl (fun _ => 1)
    (fun _ => one_pos) (fun _ => by simp)
  have hData := KernelChart.Item4ReserveAt.zeroEndpoint hReserve W hW ε u J e (fun _ => 1) 0
    he rfl (by norm_num) (fun _ _ => one_pos) hTop (by simp only [one_mul]; exact hE₀)
    (by
      intro k hk
      refine ⟨(hNorm (k + 1)).1, (hNorm (k + 1)).2, ?_⟩
      exact ⟨(hPos k (hHalf _)).1, by simp only [one_mul]; exact hE k hk⟩)
  have hrI : 0 < item4InnerRadius := by norm_num [item4InnerRadius]
  obtain ⟨y, hyV, hy₀, hy⟩ := Item4EndpointCoordinates.exists_scaledEndpoint_of_joinedMass
    Qin J V ε.property.1 hrI hV
  let L := p.canonicalLift (Qin := Qin) (Qout := Qout J) (J := J)
  have hRead := hData.1.2.2.choose_spec.2 y hy
  have hZ (k : ℕ) (_ : k ≤ J) : 1 + (u k).2 ≠ 0 := by
    intro hzero
    have h := hHalf k
    rw [eq_neg_of_add_eq_zero_right hzero, norm_neg, norm_one] at h
    norm_num at h
  have hA := p.action_physicalCovarianceLine_at_endpoint y 0 hy₀ (fun _ _ => one_pos)
  have hZero : (((0, fun _ => 0), 0) : Item4Coordinates J) = 0 := rfl
  have hV₀ : p.V.add (y.endpoint.smul (p.activity : ℂ)) = V := by
    change (JetKernel.zero K.p).add (y.endpoint.smul (ε.val : ℂ)) = V
    rw [hyV]
    apply JetKernel.ext_value
    funext n l q
    exact zero_add _
  have hA' : p.action y = K.item4Action V (JetKernel.zero K.p) u e J 0 := by
    simpa only [hV₀, hZero, map_zero, add_zero] using hA
  refine ⟨y, L, hyV, hy₀, hy, hData.1, ?_, ?_, hRead.2.1.trans (congrArg _ hRead.1.symm)⟩
  · intro w hw
    obtain ⟨hA, hT⟩ := hData.2 w hw
    exact ⟨fun hj => (hA hj).trans (le_max_left _ _), hT.trans (le_max_right _ _)⟩
  · exact hRead.1.trans (hA'.trans (K.item4Action_zero V (JetKernel.zero K.p) u e J hZ))

end TiltedIsing.Impl.Reference.GMT17Native
