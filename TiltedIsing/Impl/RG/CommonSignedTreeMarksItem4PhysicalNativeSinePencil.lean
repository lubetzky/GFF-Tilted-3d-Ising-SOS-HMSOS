-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSinePrimitive
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSineSampler
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalValidEndpoint
import Mathlib.Tactic

/-! # Signed pencils and shell-indexed masses on the native prescribed history -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Metric
open scoped ENNReal

/-- The native item-4 pencil, with the actual old-unit tangent on the
prescribed prefix and costs at the birth shells. The full endpoint is
stored in the joined endpoint coordinate. -/
theorem chartTwoStartUnit_signedPrescribedPencil_of_primitive
    (D : InfraredShellData) {c₁ cΓ cap : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hcap : 0 < cap) (hPrim : ChartTwoStartUnitPrescribedPrimitive D c₁ cΓ cap) :
    let K := chartTwoStartUnitCandidate D
    ∃ (Qin : JetKernelTreeNormParameters) (Qout : ℕ → JetKernelTreeNormParameters)
      (ε₀ κ b C rWide r : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 96 ∧ 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧
      0 < r ∧ r < rWide ∧ rWide < 1 ∧ Qin.s = infraredScale D 0 ∧ Qin.κ ≤ cap ∧
      (∀ J, (Qout J).κ = κ ∧ (Qout J).ρ = b ∧ (Qout J).s = infraredScale D (J + 1)) ∧
      ∀ (W : RenormalizedQuasiparticleInteraction), W.fermiPoint = K.p →
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
      ∀ (V : JetKernel K.p), wickJoinedNormAt V Qin.κ Qin.ρ Qin.s < ENNReal.ofReal (ε.val * r) →
      ∀ (J : ℕ) (x : Item4PhysicalHistory J), ‖x‖ ≤ ε.val →
      ∀ (v : Item4PhysicalHistory J) (η : ℕ → ℝ), (∀ k, 0 < η k) →
        (∀ k, ‖(item4PhysicalHistory v k).2‖ ≤ η k) →
      let p : Item4Pencil K := ⟨JetKernel.zero K.p, item4PhysicalHistory x,
        chartTwoStartUnit_prescribedTangent (item4PhysicalHistory v) (item4PhysicalHistory x),
        η, ε.val, 0⟩
      ∃ (y : Item4EndpointCoordinates K.p Qin J) (L : Item4Lift K Qin (Qout J) J),
        y.endpoint.smul (ε.val : ℂ) = V ∧ y.2 = 0 ∧ y ∈ ball 0 r ∧
        p.NormalReserve L rWide r ∧ p.HasDifferential L r ∧ p.BirthDifferential L r 0 κ b C := by
  intro K
  let κ₀ := cap / Real.sqrt 2
  have hκ₀ : 0 < κ₀ := div_pos hcap (Real.sqrt_pos.2 (by norm_num))
  have hM : 1 ≤ chartInnerLineRadius D := le_max_left _ _
  obtain ⟨κ, κWide, b, bWide, ε₀, C, rWide, r, hκ, hκWide, hb, hbWide,
    hκCap, hε₀, hεCap, hC, hr, hrr, hrWide, _, hLift⟩ :=
    KernelChart.item4Physical_endpoint_of_item4Conclusion
      (chartTwoStartUnit_item4 D c₁ cΓ (chartInnerLineRadius D) κ₀ (1 / 192))
      hc₁ hcΓ hM hκ₀ (by norm_num) le_rfl
  let θ : ℝ := Real.sqrt 2 * κWide
  have hθ : 0 < θ := mul_pos (Real.sqrt_pos.2 (by norm_num)) (hκ.trans hκWide)
  have hθcap : θ ≤ cap := by
    dsimp only [θ]
    rw [mul_comm]
    exact (le_div_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).mp hκCap
  let Qin : JetKernelTreeNormParameters :=
    ⟨θ, 2 * bWide, infraredScale D 0, mul_pos (by norm_num)
      ((mul_pos (by norm_num) (zero_lt_one.trans_le hb)).trans_le hbWide), div_pos D.dStar.property (by positivity)⟩
  let Qout (J : ℕ) : JetKernelTreeNormParameters :=
    ⟨κ, b, infraredScale D (J + 1), zero_lt_one.trans_le hb, div_pos D.dStar.property (by positivity)⟩
  refine ⟨Qin, Qout, ε₀, κ, b, C, rWide, r, hε₀, hεCap.trans (min_le_left _ _), hκ, hb, hC,
    hr, hrr, hrWide, rfl, hθcap, fun J => ⟨rfl, rfl, rfl⟩, ?_⟩
  intro W hW ε hε V hV J x hx v η hη hηv p
  let h := item4PhysicalHistory x
  let w := item4PhysicalHistory v
  have hh (k : ℕ) : ‖(h k).1‖ ≤ ε.val ∧ ‖(h k).2‖ ≤ ε.val := by
    have hn := (item4PhysicalHistory_norm_le x k).trans hx
    exact ⟨(norm_fst_le _).trans hn, (norm_snd_le _).trans hn⟩
  have hHalf (k : ℕ) : ‖(h k).2‖ ≤ 1 / 2 :=
    (hh k).2.trans (hε.trans ((hεCap.trans (min_le_left _ _)).trans (by norm_num)))
  obtain ⟨⟨hBase, hTan⟩, hPos, _⟩ := hPrim hθ.le hθcap h w rfl rfl η hη hηv
  obtain ⟨y, L, hyV, hy₀, hy, hN, hBirth, hDiff⟩ :=
    hLift ε W hW h J p.covarianceDirection η 0 hε rfl (by norm_num)
      (fun k _ => hη k) hBase hTan (fun k _ => ⟨(hh (k + 1)).1, (hh (k + 1)).2, hPos k (hHalf _)⟩)
      V hV
  exact ⟨y, L, hyV, hy₀, hy, hN, hDiff, hBirth⟩

end TiltedIsing.Impl.Reference.GMT17Native
