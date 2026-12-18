-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBalancedOrder

/-! # The pinned vacuum grid contribution by contraction history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- At fixed degrees and balanced colours, the anchored grid summand is the
sum of the pinned history coefficients used in the determinant comparison.
The pin is the first occurrence at vertex zero (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_colourHistories_eq_sum_pinnedChannels
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) {d r : ℕ} (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (f : Fin (r + 1) → Fin (2*d)) (b : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool) :
    let degree := fun i => (f i).val + 2
    let slot := (jetKernelOneStepInputEnum degree).symm
    let role := firstTreeChoiceRole (fun j => b (slot j).1 (slot j).2) Finset.univ
    let n := firstTreeRoleCount role .external
    let q := firstTreeRoleCount role .fastBlack
    ∀ (hb : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily degree) σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = degree i := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    let pin (i : Fin (r + 1)) := (finCongr (hlen i).symm) 0
    let Z := {z : Fin (q + q + n) → JetLeg × Q[Γ] // (z ((a.words 0).get (pin 0))).2 = 0}
    let Jz (z : Z) := jetKernelOneStepCovariance
      (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun j => z.val (Fin.castAdd n j))
    let U (z : Z) (i : Fin (r + 1)) :=
      let l (j : Fin (degree i)) :=
        z.val ((a.words i).get ((finCongr (hlen i)).symm j))
      ((degree i).factorial : ℂ)⁻¹ *
        finiteVolumeBBFRescaledInput Γ τ κ s (u i) (f i).val (b i)
          (fun j => (l j).1) (fun j => (l j).2)
    let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    (∑ y : {y : (i : Fin (r + 1)) → Fin (degree i) → JetLeg × Q[Γ] //
        (y 0 0).2 = 0}, witnessLastModeVacuumColourHistories Γ τ g κ ρ s cGram u f y.val b) =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        ∑ z : Z, factor * ((∏ i, U z i) * renormalizedVertexBBFChannel a (Jz z) h.1.val h.2.val) := by
  intro degree slot role n q hb σ a hlen pin Z Jz U factor
  rw [witnessLastMode_colourHistories_eq_balancedPinnedSum Γ τ g κ ρ s cGram u f b hb]
  change factor * ∑ z : Z, (∏ i, U z i) *
    (∑ S ∈ wickSpanningTrees (V := Fin (r + 1)),
      ∑ h' ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        renormalizedVertexBBFChannel a (Jz z) S h') = _
  simp_rw [witnessLastMode_vacuumChannel_sum_histories, Finset.mul_sum]
  exact Finset.sum_comm

end TiltedIsing.Impl.Transfer
