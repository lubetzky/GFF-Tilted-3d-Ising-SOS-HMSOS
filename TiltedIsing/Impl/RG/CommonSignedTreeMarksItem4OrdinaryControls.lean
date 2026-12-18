-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RootPrimitiveEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Prepared incoming controls for ordinary signed reconstruction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The ordinary initial mass and the prepared pairings are finite on
the entire activity-scaled ball. Positive-shell field rescaling uses the
ratio from the same pencil. See §5.4.1 [`sec:infrared-scales`]. -/
theorem Item4Pencil.ordinaryControls_of_scaledBall
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (κ : {x : ℝ // 0 < x}) (b c₁ cΓ M r δ : ℝ)
    (hb : 1 ≤ b) (hM : 1 ≤ M) (hr : r ≤ 1) (hδ : 0 ≤ δ) (hP : 0 ≤ P.activity)
    (hCap : (1 + r) * P.activity ≤ 1 / 96)
    (hκQ : κ.val ≤ Q.κ) (hbQ : b ≤ Q.ρ) (hsQ : Q.s = infraredScale D.shell 0)
    (hV : wickJoinedNormAt P.V κ.val b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ)
    (h0 : (P.history 0).2 = 0) (hRef : 1 + P.ratio ≠ 0) (hη : ∀ k ≤ J, 0 < P.relativeActivity k)
    (S₀ : JetKernelTreeShellControl (P.basePair 0) (κ.val * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) c₁ cΓ)
    (T₀ : JetKernelTreeShellControl (P.covarianceDirection 0) (κ.val * Real.sqrt (Real.sqrt 2))
      (infraredScale D.shell 0) (P.relativeActivity 0 * c₁) (P.relativeActivity 0 * cΓ))
    (hShell : ∀ k < J,
      let s := infraredScale D.shell (k + 1)
      let η := P.relativeActivity (k + 1)
      let G := P.basePair (k + 1)
      let dG := P.covarianceDirection (k + 1)
      ‖(P.history (k + 1)).1‖ ≤ P.activity ∧ ‖(P.history (k + 1)).2‖ ≤ P.activity ∧
      match D.loc with
      | .taylor =>
        Nonempty (JetKernelTreeShellControl G (κ.val * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl dG (κ.val * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
      | .sine =>
        Nonempty (SineBranchShellControl G κ.val s c₁ cΓ M) ∧
        Nonempty (SineBranchShellControl dG κ.val s (η * c₁) (η * cΓ) M)) :
    let E := Item4EndpointCoordinates D.p Q J
    ∀ x ∈ ball (0 : E) r,
      let a := x.pencil P.activity P.relativeActivity P.ratio
      let u := P.history + a.history
      let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
      let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
      let s := infraredScale D.shell
      let U₀ := D.rootInput (j := 0) (fun i => u i.val) (D.initialRoots V)
      (∀ j ≤ J, ‖(u j).2‖ ≤ 1 / 96 ∧
        ∃ c d : ℝ, Nonempty (JetKernelTreeShellControl (g j) κ.val (s j) c d)) ∧
      (∑' i, wickJoinedNormAt (U₀.term i) κ.val b (s 0)) < ⊤ := by
  intro E x hx a u V g s U₀
  obtain ⟨hC₀, hHist, hC⟩ := P.rootControls_of_scaledBall (Q := Q) κ.val c₁ cΓ M r hM hr hP hCap hη h0 hRef
    (fun k hk => ⟨(hShell k hk).1, (hShell k hk).2.1⟩) S₀ T₀ (fun k hk => (hShell k hk).2.2)
  have hrt : (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num))
  have hRate : κ.val ≤ κ.val * Real.sqrt (Real.sqrt 2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrt κ.property.le
  constructor
  · intro j hj
    cases j with
    | zero =>
      obtain ⟨S⟩ := hC₀ x hx
      have hz : (u 0).2 = 0 := by
        change (P.history 0).2 + (a.history 0).2 = 0
        simp only [Item4Coordinates.history, h0, add_zero]
      exact ⟨by rw [hz, norm_zero]; norm_num, _, _, ⟨S.lowerRate κ.property.le hRate⟩⟩
    | succ j =>
      have hj' := Nat.lt_of_succ_le hj
      obtain ⟨R, hR, hG, hDisp⟩ := hC j hj'
      obtain ⟨S, _⟩ := hG x hx
      have hz := (hHist j hj' x hx).2.2
      have hζ : ‖(1 : ℂ) + (u (j + 1)).2‖ ≤ 2 := by
        apply (norm_add_le _ _).trans
        rw [norm_one]
        linarith only [hz]
      exact ⟨hz, _, _, ⟨rescalePairing_shellControl (S.lowerRate κ.property.le hRate) _ 2 (by norm_num) hζ⟩⟩
  · obtain ⟨C, _, hFirst⟩ := Item4Pencil.firstInputMass_of_endpointBudget (D := D) κ b hb
    exact (hFirst P δ hδ hP hκQ hbQ hsQ hV h0 x).trans_lt ENNReal.ofReal_lt_top

end TiltedIsing.Impl.RG.Packet3
