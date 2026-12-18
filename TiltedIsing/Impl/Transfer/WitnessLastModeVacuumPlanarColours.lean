-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBalancedOrder
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumGauge
import Mathlib.Tactic

/-! # Colour consistency for the planar vacuum gauge change -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- On the complete-word colour masks, the balanced flat occurrence
order places black and white labels in the corresponding covariance
blocks (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_vacuumMask_balancedColours
    {r : ℕ} (degree : Fin (r + 1) → ℕ)
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool) :
    let E := jetKernelOneStepInputEnum (fun i => degree i + 2)
    let b := fun j => col (E.symm j).1 (E.symm j).2
    let role := firstTreeChoiceRole b Finset.univ
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    ∀ (hbal : firstTreeRoleCount role .fastWhite = q),
    let σ := firstTreeBalancedRoleEnum role hbal
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => degree i + 2)) σ
    let hlen (i : Fin (r + 1)) : (a.words i).length = degree i + 2 := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    ∀ (z : Fin (q + q + n) → JetLeg),
      (∀ i, jetKernelOneStepWordColorMask (col i)
        (fun j => z ((a.words i).get ((finCongr (hlen i)).symm j)))) →
      (∀ i : Fin q, (z (Fin.castAdd n (Fin.castAdd q i))).1.val % 2 = 0) ∧
      (∀ j : Fin q, (z (Fin.castAdd n (Fin.natAdd q j))).1.val % 2 ≠ 0) := by
  intro E b role q n hbal σ a hlen z hm
  have hget (i : Fin (r + 1)) (j : Fin (degree i + 2)) :
      (a.words i).get ((finCongr (hlen i)).symm j) = σ.symm (E ⟨i, j⟩) := by
    change (List.map σ.symm (List.ofFn (fun k : Fin (degree i + 2) =>
      E ⟨i, k⟩))).get ((finCongr (hlen i)).symm j) = _
    rw [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    rfl
  have hflat (j : Fin (q + q + n)) :
      (z j).1.val % 2 = 0 ↔ b (σ j) = true := by
    let k := E.symm (σ j)
    have hk : (a.words k.1).get ((finCongr (hlen k.1)).symm k.2) = j := by
      rw [hget, show E ⟨k.1, k.2⟩ = σ j from E.apply_symm_apply _, σ.symm_apply_apply]
    have h := hm k.1 k.2
    change (z ((a.words k.1).get ((finCongr (hlen k.1)).symm k.2))).1.val % 2 = 0 ↔
      col k.1 k.2 = true at h
    rw [hk] at h
    exact h
  constructor
  · intro i
    apply (hflat _).mpr
    exact firstTreeChoiceRole_black_colour b _ _ (firstTreeRoleBlackSlot_role role hbal i)
  · intro i hi
    have ht := (hflat _).mp hi
    have hf := firstTreeChoiceRole_white_colour b _ _ (firstTreeRoleWhiteSlot_role role hbal i)
    change b (σ (Fin.castAdd n (Fin.natAdd q i))) = false at hf
    rw [hf] at ht
    contradiction

/-- Removing the character phases from the masked complete contraction
requires colour agreement only on words that pass every mask. A
mismatched vertex makes both input products zero. -/
theorem witnessLastMode_vacuumMaskedCumulant_eq_unphased
    {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ v, ‖θ v‖ = 1)
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → (ℝ × ℝ) → ℂ) (ρ s cGram : ℝ)
    {r q n : ℕ} (hn : n = 0) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, Even (degree i + 2))
    (b : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (V : Fin (r + 1) → JetKernel p)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (hcolour : (∀ i, jetKernelOneStepWordColorMask (b i)
      (fun j => (z ((a.words i).get ((finCongr (hlen i)).symm j))).1)) →
      (∀ i : Fin q, (z (Fin.castAdd n (Fin.castAdd q i))).1.1.val % 2 = 0) ∧
      (∀ j : Fin q, (z (Fin.castAdd n (Fin.natAdd q j))).1.1.val % 2 ≠ 0)) :
    let e := fun i => (finCongr (hlen i)).symm
    let W := fun i l x =>
      witnessLastModeLiftedVacuumRow (V i) θ ρ s (degree i) (b i) (l ∘ e i) (x ∘ e i)
    let U := fun i l x =>
      let α := l ∘ e i
      ((degree i + 2).factorial : ℂ)⁻¹ *
        (((ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2) : ℝ) : ℂ) *
          (s : ℂ) ^ jetWordOrder α) *
        (if jetKernelOneStepWordColorMask (b i) α then
          (V i).value (degree i + 2) α (x ∘ e i) else 0)
    let τ := finiteVolumeBBFFlavorTwist p θ
    let G := jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value
    let G' := fun l m : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) * G l m
    let cov := fun F => jetKernelOneStepCovariance F (fun i => z (Fin.castAdd n i))
    jetKernelOneStepInputProduct a W z * renormalizedVertexCumulant a (cov G') =
      jetKernelOneStepInputProduct a U z * renormalizedVertexCumulant a (cov G) := by
  subst n
  intro e W U τ G G' cov
  by_cases hm : ∀ i, jetKernelOneStepWordColorMask (b i)
      (fun j => (z ((a.words i).get (e i j))).1)
  · obtain ⟨hB, hW⟩ := hcolour hm
    exact witnessLastMode_liftedVacuumRow_cumulant_eq_unphased θ hθ D g ρ s cGram
      a degree hlen heven b V z hB hW
  · push Not at hm
    obtain ⟨i, hi⟩ := hm
    have hi' : ¬ jetKernelOneStepWordColorMask (b i)
        ((fun j => (z ((a.words i).get j)).1) ∘ e i) := hi
    have hW : jetKernelOneStepInputProduct a W z = 0 := by
      unfold jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [W, witnessLastModeLiftedVacuumRow, ite_eq_right hi', mul_zero]
    have hU : jetKernelOneStepInputProduct a U z = 0 := by
      unfold jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [U, ite_eq_right hi', mul_zero]
    rw [hW, hU, zero_mul, zero_mul]

end TiltedIsing.Impl.Transfer
