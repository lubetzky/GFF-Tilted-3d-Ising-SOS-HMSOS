-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BirthLinear
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointBirthLinear

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilCarry
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import Mathlib.Tactic

/-! # All canonical seed maps are linear on the primitive coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem item4_incoming_inverse_norm_le_two (z : ℂ) (hz : ‖z‖ ≤ (1 / 96 : ℝ)) :
    ‖(1 + z)⁻¹‖ ≤ 2 := by
  have h := norm_sub_le (1 + z) z
  rw [add_sub_cancel_right, norm_one] at h
  have hpos : 0 < ‖1 + z‖ := by linarith only [h, hz]
  rw [norm_inv, inv_le_iff_one_le_mul₀ hpos]
  linarith only [h, hz]

private theorem Item4Pencil.item4_localInputVariation_finiteAt
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D)
    (x v : Item4EndpointCoordinates D.p Q J) (k : ℕ) (i : Bool)
    (κ b : ℝ) (hb : 0 < b) :
    (P.localInputVariation k x v i).FiniteAt κ b (infraredScale D.shell (k + 1)) := by
  let s := infraredScale D.shell (k + 1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  cases i
  · let Q' : JetKernelTreeNormParameters := ⟨κ, b, s, hb, hs⟩
    obtain ⟨L, hL⟩ := D.item4Embed_exists_clm Q' (k + 1) rfl
    let w := (v.pencil P.activity P.relativeActivity P.ratio).history (k + 1)
    let y : JetFlowLocalVector := (w.1.1, w.1.2.1, 0)
    change (D.embed (k + 1) (jetFlowLocalDecode y)).FiniteAt κ b s
    rw [← hL y]
    exact (L y).property
  · change (jetLocalQuartic D.p _).normAt κ b s < ⊤
    exact (jetLocalQuartic_normAt_le D.p _ κ b s hs).trans_lt ENNReal.ofReal_lt_top

/-- The primitive paired controls and the finite ordinary prefix give
linear representatives at every actual birth. This includes the degree
multiplier for an incoming ratio and the ordered child selected by a local
history or initial endpoint variation. -/
theorem Item4Pencil.item4_seed_exists_linear_of_prefix
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ} (P : Item4Pencil D)
    (x : Item4EndpointCoordinates D.p Q J) (hκ : 0 < Q.κ) (hρ : 1 ≤ Q.ρ)
    (hs : Q.s = infraredScale D.shell 0) (κ b c₁ cΓ c₁₀ cΓ₀ : ℝ)
    (hκ₀ : 0 ≤ κ) (hb : 0 < b) (hP : 0 ≤ P.activity) (h0 : (P.history 0).2 = 0)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hV : wickJoinedNormAt P.V Q.κ Q.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal δ) :
    let E := Item4EndpointCoordinates D.p Q J
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    JetKernelTreeShellControl (g 0) Q.κ Q.s c₁₀ cΓ₀ →
    (∀ k < J, ‖(u (k + 1)).2‖ ≤ 1 / 96 ∧
      Nonempty (JetKernelTreeShellControl (g (k + 1)) κ (infraredScale D.shell (k + 1)) c₁ cΓ) ∧
      (∑' i, wickJoinedNormAt (D.rem (k + 1) ((D.item4AddressedOut V u g k).term i))
        κ b (infraredScale D.shell (k + 1))) < ⊤) →
    ∀ k : Fin (J + 1), ∀ c : Item4BirthChannel, ∀ i : Item4SeedIx D.loc k.val c,
      ∃ L : E →ₗ[ℂ] JetKernel D.p, ∀ v, L v = (P.seed x v k.val c).term i := by
  intro E a u g V S₀ hPrefix k c i
  obtain ⟨hUnary, hBranch⟩ := P.item4_covarianceBirth_exists_linear x k.val
  cases c with
  | unary => exact hUnary i
  | branch => exact hBranch i
  | endpoint =>
    generalize hk : k.val = j at i ⊢
    cases j with
    | zero =>
      let θ : {x : ℝ // 0 < x} := ⟨Q.κ, hκ⟩
      let U := D.rootInput (j := 0) (fun j => u j.val) (D.initialRoots V)
      obtain ⟨C, _, hInitial⟩ := Item4Pencil.firstInputMass_of_endpointBudget (D := D) θ Q.ρ hρ
      have hMass := hInitial P δ hδ hP le_rfl le_rfl hs hV h0 x
      apply P.item4_firstEndpointBirth_exists_linear_of_finiteAt x hκ hρ hs c₁₀ cΓ₀ S₀ _ i
      intro i
      rw [hs]
      exact (wickNormAt_le_joinedNormAt _ _ _ _ hκ.le (div_pos D.shell.dStar.property (by positivity)).le).trans_lt
        ((ENNReal.le_tsum (f := fun j => wickJoinedNormAt (U.term j)
          Q.κ Q.ρ (infraredScale D.shell 0)) i).trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))
    | succ k' =>
      have hk' : k' < J := by have := k.isLt; omega
      obtain ⟨hz, ⟨S⟩, hMass⟩ := hPrefix k' hk'
      let H : Hist (k' + 1) := fun j => u j.val
      let R := (D.item4AddressedOut V u g k').map (D.rem (k' + 1))
      let U := D.rootInput H (R.insert (D.oldLocal H))
      let t := infraredScale D.shell (k' + 1)
      have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
      have hb₂ : 0 < b / 2 := by positivity
      have hinv : ‖(1 + KernelChart.z H)⁻¹‖ ≤ 2 := item4_incoming_inverse_norm_le_two _ hz
      have hζ : 1 + KernelChart.z H ≠ 0 := by
        intro he
        have h := norm_sub_le (1 + KernelChart.z H) (KernelChart.z H)
        rw [add_sub_cancel_right, norm_one, he, norm_zero, zero_add] at h
        change ‖KernelChart.z H‖ ≤ (1 / 96 : ℝ) at hz
        linarith only [h, hz]
      rcases i with locIx | ratio
      · apply P.item4_localBirth_exists_linear_of_finiteAt x k' κ (b / 2) c₁ cΓ hb₂ hζ S _ _ locIx
        · intro j
          have ho := D.positivePencil_inputNormMass_le_of_joined H R hκ₀ hb.le hz
          exact (ENNReal.le_tsum (f := fun i => (U.term i).normAt κ (b / 2) t) j).trans_lt
            (ho.trans_lt (ENNReal.add_lt_top.mpr ⟨D.preparedLocalMass_lt_top H ht hb₂.le, hMass⟩))
        · intro j v
          have h := normalize_normAt_le_of_degree_reserve (κ := κ) (P.localInputVariation k' x v j)
            (1 + KernelChart.z H) hb₂.le ht.le (by norm_num) hinv
          rw [show b / 2 * 2 = b by ring] at h
          exact h.trans_lt (P.item4_localInputVariation_finiteAt x v k' j κ b hb)
      · exact P.item4_ratioBirth_exists_linear x k' ratio

end TiltedIsing.Impl.RG.Packet3
