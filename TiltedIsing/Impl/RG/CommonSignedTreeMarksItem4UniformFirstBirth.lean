-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointBirthEnvelope

import Mathlib.Tactic

/-! # The first-shell cutoff before the degree choice -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- Choose a shell-zero activity threshold for all three birth channels
and apply the same outgoing fixed trim to their exact pretrim envelopes.
The spatial rate cap precedes the degree choice. The activity threshold
precedes the endpoint and observation depth. See Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_uniformFirstBirthEnvelopes_of_endpointBudget (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (κ : {x : ℝ // 0 < x}), κ.val ≤ cap →
    ∀ (b B c₁ cΓ r : ℝ) (_hb : 1 ≤ b) (_hbB : b < B)
    (_hc₁ : 0 < c₁) (_hcΓ : 0 < cΓ) (_hr : 0 ≤ r)
    (_hSelf : 1 / Real.sqrt 2 + Real.sqrt ((5 / 4) * cΓ) / b ≤ 4 / 5)
    (_hBranch : 1 / Real.sqrt 2 + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1),
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (δ : ℝ),
          0 ≤ δ → δ ≤ P.activity → P.activity ≤ ε₀ →
          κ.val ≤ Q.κ → B ≤ Q.ρ → Q.s = infraredScale D.shell 0 →
          wickJoinedNormAt P.V κ.val B (infraredScale D.shell 0) ≤ ENNReal.ofReal δ →
          (P.history 0).2 = 0 → 0 < P.relativeActivity 0 →
          @JetSamplingKernel.Valid D.sampler D.shell 1 →
          let E := Item4EndpointCoordinates D.p Q J
          let s := infraredScale D.shell 0
          let g (x : E) :=
            let a := x.pencil P.activity P.relativeActivity P.ratio
            D.item4Pair P.history (P.history + a.history) P.covarianceDirection a.1.covariance
          JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2)) s
            (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ) →
          (∀ x ∈ ball (0 : E) r, Nonempty
            (JetKernelTreeShellControl (g x 0) (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
          ∀ c : Item4BirthChannel,
            ∃ v w : Item4SeedIx D.loc 0 c → ℝ, Summable v ∧ Summable w ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧
              ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i,
                let Z := (P.seed x d 0 c).term i
                let t := infraredScale D.shell 1
                Z.normAt κ.val b t ≤ ENNReal.ofReal (v i) ∧
                  wickJoinedNormAt (D.rem 1 Z) κ.val b t ≤ ENNReal.ofReal (w i) := by
  obtain ⟨cap, hcap, htrim⟩ := D.item4_seedEnvelope_of_pretrim
  refine ⟨cap, hcap, ?_⟩
  intro κ hκcap b B c₁ cΓ r hb hbB hc₁ hcΓ hr hSelf hBranch
  have hb₀ := zero_lt_one.trans_le hb
  have hB := hb.trans hbB.le
  have hΓ : Real.sqrt cΓ / b ≤ Real.sqrt ((5 / 4) * cΓ) / b :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hb₀.le
  have hSelf' : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5 := by linarith
  have hBranch' : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by linarith
  obtain ⟨Cₑ, hCₑ, hEndpoint⟩ := Item4Pencil.firstEndpointBirth_pretrimEnvelope_of_endpointBudget
    (D := D) κ b B c₁ cΓ hb₀ hB hbB hc₁.le hcΓ hSelf' hBranch'
  obtain ⟨Cᵦ, hCᵦ, hBranchBirth⟩ := Item4Pencil.firstBranchBirth_pretrimEnvelope_of_endpointBudget
    (D := D) κ b B c₁ cΓ hb₀ hB hbB hc₁ hcΓ hSelf hBranch
  let q := b / B
  have hq : 0 < q := div_pos hb₀ (hb₀.trans hbB)
  let Gₑ := ∑' n : ℕ, q ^ (n + 2)
  let Gᵦ := ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * q ^ (n + 2)
  have hGₑ : 0 ≤ Gₑ := tsum_nonneg (fun n => by positivity)
  have hGᵦ : 0 ≤ Gᵦ := tsum_nonneg (fun n => by positivity)
  let Aₑ := (c₁ / cΓ) * (5 * Cₑ * (r + 3) * Gₑ)
  let Aᵦ := (2 * (c₁ / cΓ)) * (3 * Cᵦ * (r + 1) * Gᵦ)
  have hAₑ : 0 ≤ Aₑ := by dsimp only [Aₑ]; positivity
  have hAᵦ : 0 ≤ Aᵦ := by dsimp only [Aᵦ]; positivity
  let ε₀ := (1 + Aₑ + Aᵦ)⁻¹
  have hden : 0 < 1 + Aₑ + Aᵦ := by positivity
  refine ⟨ε₀, inv_pos.mpr hden, ?_⟩
  intro J Q P δ hδ hδε hε hκQ hρ hQ hV hz hη hv E s g T hG c
  have hP : 0 ≤ P.activity := hδ.trans hδε
  have hAct : (1 + Aₑ + Aᵦ) * P.activity ≤ 1 :=
    (mul_le_mul_of_nonneg_left hε hden.le).trans_eq (mul_inv_cancel₀ hden.ne')
  have hActₑ : Aₑ * P.activity ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hP).trans hAct
  have hActᵦ : Aᵦ * P.activity ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith) hP).trans hAct
  apply htrim κ.val κ.property hκcap P b r hb 0 c hv
  cases c with
  | endpoint =>
    have hm : (c₁ / cΓ) * (5 * ∑' n : ℕ, Cₑ * (δ + P.activity * (r + 2)) * q ^ (n + 2)) ≤ 1 := by
      rw [tsum_mul_left]
      calc
        _ ≤ (c₁ / cΓ) * (5 * (Cₑ * ((r + 3) * P.activity) * Gₑ)) := by
          gcongr
          linarith only [hδε]
        _ = Aₑ * P.activity := by dsimp only [Aₑ]; ring
        _ ≤ 1 := hActₑ
    obtain ⟨w, hw₀, hw, hW⟩ := hEndpoint P δ r hδ hr hP hκQ hρ hQ hV hz hm hG
    exact ⟨w, hw, hw₀, hW⟩
  | unary =>
    obtain ⟨w, hw₀, hw, hW⟩ := P.firstUnaryBirth_pretrimEnvelope_of_endpointBudget κ b B c₁ cΓ hb₀ hB hbB
      hc₁ hcΓ hSelf δ r hδ hr hP hκQ hρ hQ hV hz hη T hG
    exact ⟨w, hw, hw₀, hW⟩
  | branch =>
    have hm : (2 * (c₁ / cΓ)) *
        (3 * ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) *
          (Cᵦ * (δ + P.activity * r) * q ^ (n + 2))) ≤ 1 := by
      have he (n : ℕ) : (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) *
            (Cᵦ * (δ + P.activity * r) * q ^ (n + 2)) =
          (Cᵦ * (δ + P.activity * r)) *
            ((((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * q ^ (n + 2)) := by ring
      simp_rw [he, tsum_mul_left]
      change (2 * (c₁ / cΓ)) * (3 * (Cᵦ * (δ + P.activity * r) * Gᵦ)) ≤ 1
      calc
        _ ≤ (2 * (c₁ / cΓ)) * (3 * (Cᵦ * ((r + 1) * P.activity) * Gᵦ)) := by
          gcongr
          linarith only [hδε]
        _ = Aᵦ * P.activity := by dsimp only [Aᵦ]; ring
        _ ≤ 1 := hActᵦ
    obtain ⟨w, hw₀, hw, hW⟩ := hBranchBirth P δ r hδ hr hP hκQ hρ hQ hV hz hη hm T hG
    exact ⟨w, hw, hw₀, hW⟩

end TiltedIsing.Impl.RG.Packet3
