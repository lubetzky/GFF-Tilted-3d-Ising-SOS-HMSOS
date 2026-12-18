-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCarriedMass
import Mathlib.Tactic

/-! # Absolute mass of a fixed-colour marked vacuum order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Bound the complete signed contraction with at least one marked input.
The normalized ordinary masses are relative and marked masses are
absolute. The extra order factor is harmless for summability on the
strict smallness interval (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumChannels_absoluteMass_le_of_degreeReserve
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {κ s Λ ρ cGram : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hρ : 0 < ρ) (hcGram : 0 ≤ cGram)
    (hReserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (htranslate : ∀ l m, g l m = g (l.1, l.2 - m.2) (m.1, 0))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hGram : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hp : ∀ l m t, ‖g (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ)
    (hm : ∀ l m, s ^ 2 * (∑ t, ‖g (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ)
    {r q m : ℕ} (hmVacuum : m = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m))
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    let Y (i : Fin (r + 1)) := Fin (a.words i).length → JetLeg × Q[Γ]
    let X := Fin (q + q + m) → JetLeg × Q[Γ]
    ∀ (K : (i : Fin (r + 1)) → Y i → ℂ),
    (∀ i ∉ pins, ∀ (y : Y i) (t : Q[Γ]), K i (fun j => ((y j).1, (y j).2 + t)) = K i y) →
    let mass (i : Fin (r + 1)) :=
      (if i ∈ pins then 1 else (s ^ 2)⁻¹) *
        ∑ y : {y : Y i // (y (pivot i)).2 = 0},
          let f (t : Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2) *
            ‖K i (fun j => ((y.val j).1, (y.val j).2 + t))‖
          if i ∈ pins then ∑ t, f t else f 0
    let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    let term (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (z : X) :=
      (∏ i, K i (z ∘ (a.words i).get)) *
        renormalizedVertexBBFChannel a
          (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd m j))) h.1.val h.2.val
    ‖factor‖ * (∑ h, ∑ z, ‖term h z‖) ≤
      ((r + 1 : ℕ) : ℝ) * witnessLastModeVacuumBranching Λ r * ∏ i, mass i := by
  subst m
  classical
  intro Y X K hK mass factor term
  have h := hmsosSampledShell_vacuumChannels_carriedMass_le_of_degreeReserve
    Γ hκ hs hΛ g htranslate A B hGram hA hB hp hm a pins root hroot pivot
    ρ cGram hρ hcGram hReserve K (fun _ _ => 0) K (fun _ _ => 0) hK (fun _ _ _ _ => rfl)
  dsimp only at h
  have hz (z : X) :
      (∏ i, if i ∈ pins then (0 : ℂ) else K i (z ∘ (a.words i).get)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ root) (ite_eq_left hroot)
  have hconst : (∏ i : Fin (r + 1), (0 : ℂ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ root) rfl
  simp only [Pi.zero_apply, ite_self, hz, hconst, sub_zero] at h
  simp only [ite_apply, apply_ite norm, norm_zero, max_eq_left (norm_nonneg _),
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ite_self] at h
  have hsum (x : ℝ) : (∑ _ : Fin (r + 1), x) = ((r + 1 : ℕ) : ℝ) * x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact h.trans_eq (by
    change witnessLastModeVacuumBranching Λ r * (∑ _ : Fin (r + 1), ∏ i, mass i) = _
    rw [hsum]
    ring)

end TiltedIsing.Impl.Transfer
