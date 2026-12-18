-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledCarryReserve
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledDisplacementReserve
import Mathlib.Tactic

/-! # One displacement budget for the whole carried marked word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. Choose shortest lifts for every slot of the
carried marked word before selecting internal and external fields.
The largest displacement pays the first moment from its creation
scale. At the current shell a reduced spatial weight supplies the
reserve. At older scales the pairless carry supplies the reserve and
retains the full later weight. The estimate makes no assumption on
the support of the marked word and applies at every degree of at
least two. -/
theorem witnessEndpoint_sampledMemberCarriedWordDisplacement_le
    {D : AdaptedInfraredCutoffData} {κ₀ ρ₀ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ₀ ρ₀)
    (H lo : ℝ) (P : JetFlowConstants)
    (hbudget : LastModeSampledF54ShellBudget D O.normalizedShells
      (fun a => (O.referenceNormalization (a + 1) : ℂ) / (O.referenceNormalization a : ℂ)) H lo P)
    (Γ : AddSubgroup (ℤ × ℤ)) {l : ℕ} (hl : 2 ≤ l)
    (anchor : Q[Γ]) (row : Fin l → JetLeg × Q[Γ])
    {κ ρ : ℝ} (hκ : 0 < κ) (j k : ℕ) (hkj : k ≤ j) (z : ℂ) :
    let s := infraredScale D.shell
    let Z := O.referenceNormalization
    let t (a : ℕ) : ℂ := Real.sqrt (Z a / Z (a + 1))
    let carried := ((∏ a : Fin (j - k), t (k + a.val)) ^ l) * z
    let W := witnessEndpointSampledRetainedAnchorWeight Γ
    ∃ (v : Fin l → ℤ × ℤ) (d : ℝ), 0 ≤ d ∧
      (∀ i, (v i : Q[Γ]) = (row i).2 - anchor) ∧
      (∀ i, ‖rgIntegerDisplacement (v i)‖ = finiteVolumeJetDistance Γ ((row i).2 - anchor)) ∧
      (∀ i, momentumNorm (rgIntegerDisplacement (v i)) ≤ d) ∧
      (s j) ^ 2 * W (if k = j then κ / 2 else κ) ρ (s j) anchor l row *
        ‖carried‖ * (s j * d * Real.exp ((κ / 16) * Real.sqrt (s j * d))) ≤
        (256 / κ ^ 2) * (24 / 95 : ℝ) ^ (j - k) * ((s k) ^ 2 * W κ ρ (s k) anchor l row * ‖z‖) := by
  intro s Z t carried W
  let gain (d : ℝ) := s j * d * Real.exp ((κ / 16) * Real.sqrt (s j * d))
  let out := (s j) ^ 2 * W (if k = j then κ / 2 else κ) ρ (s j) anchor l row * ‖carried‖
  let bound := (256 / κ ^ 2) * (24 / 95 : ℝ) ^ (j - k) * ((s k) ^ 2 * W κ ρ (s k) anchor l row * ‖z‖)
  have hslot (i : Fin l) :
      ∃ v : ℤ × ℤ, (v : Q[Γ]) = (row i).2 - anchor ∧
        ‖rgIntegerDisplacement v‖ = finiteVolumeJetDistance Γ ((row i).2 - anchor) ∧
        out * gain (momentumNorm (rgIntegerDisplacement v)) ≤ bound := by
    obtain hlt | rfl := hkj.lt_or_eq
    · simpa only [out, gain, bound, W, carried, t, Z, s, ite_eq_right hlt.ne] using
        witnessEndpoint_sampledMemberCarriedRowDisplacement_le O H lo P hbudget Γ hl
          anchor row i (ρ := ρ) hκ j k hlt z
    · have hs : 0 < s k := div_pos D.shell.dStar.property (by positivity)
      let gap := κ - κ / 2 - κ / 16 * Real.sqrt 2
      have hgap : κ / 8 ≤ gap := by
        have h₂ : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
        dsimp only [gap]
        linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ κ / 16 by positivity)]
      have hg : 0 < gap := (show 0 < κ / 8 by positivity).trans_le hgap
      obtain ⟨v, hv, hdist, hmoment⟩ := witnessEndpoint_sampledRowDisplacementReserve Γ anchor
        row i (ρ := ρ) (show 0 ≤ κ / 16 by positivity)
        (show κ / 16 * Real.sqrt 2 < κ - κ / 2 by dsimp only [gap] at hg; linarith)
        hs hs.le le_rfl
      refine ⟨v, hv, hdist, ?_⟩
      have hconst : (4 / gap ^ 2) ≤ 256 / κ ^ 2 := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hg) (sq_pos_of_pos hκ)).mpr
        nlinarith only [pow_le_pow_left₀ (show 0 ≤ κ / 8 by positivity) hgap 2]
      have hW : 0 ≤ W κ ρ (s k) anchor l row := by
        unfold W witnessEndpointSampledRetainedAnchorWeight finiteVolumeJetBBFPositionWeight
        positivity
      have hMoment : W (κ / 2) ρ (s k) anchor l row * gain (momentumNorm (rgIntegerDisplacement v)) ≤
          (4 / gap ^ 2) * W κ ρ (s k) anchor l row := by
        simpa only [gap, div_self hs.ne', mul_one, W, gain] using hmoment
      have hcarry : carried = z := by
        have emptySlots : IsEmpty (Fin (k - k)) := ⟨fun i => by have hi := i.isLt; omega⟩
        change (∏ a : Fin (k - k), t (k + a.val)) ^ l * z = z
        simp [Finset.univ_eq_empty]
      simp only [out, bound, hcarry, Nat.sub_self, pow_zero, mul_one, eq_self, ite_true]
      calc
        _ = ((s k) ^ 2 * ‖z‖) *
            (W (κ / 2) ρ (s k) anchor l row * gain (momentumNorm (rgIntegerDisplacement v))) := by ring
        _ ≤ ((s k) ^ 2 * ‖z‖) * ((256 / κ ^ 2) * W κ ρ (s k) anchor l row) :=
          mul_le_mul_of_nonneg_left (hMoment.trans (mul_le_mul_of_nonneg_right hconst hW)) (by positivity)
        _ = _ := by ring
  choose v hproj hdist hgain using hslot
  let step (i : Fin l) := momentumNorm (rgIntegerDisplacement (v i))
  let distances := Finset.univ.image step
  have hpos : 0 < l := by omega
  have hnonempty : distances.Nonempty := ⟨step ⟨0, hpos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let d := distances.max' hnonempty
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem distances hnonempty)
  change step i = d at hi
  refine ⟨v, d, ?_, hproj, hdist, fun u => ?_, ?_⟩
  · rw [← hi]
    exact momentumNorm_nonneg _
  · exact Finset.le_max' distances _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  · change out * gain d ≤ bound
    rw [← hi]
    exact hgain i

end TiltedIsing.Impl.Transfer
