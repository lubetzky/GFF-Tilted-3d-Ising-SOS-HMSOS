-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumLiftedRows
public import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import Mathlib.Tactic

/-! # Boundary gauge cancellation on a fully contracted planar word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- In the planar vacuum readout all occurrence phases cancel against
the row and column phases of the covariance. The paired flavours agree
on nonzero entries. The result is independent of the boundary character,
including at a quotient character with a singular retained mode
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_vacuumInput_cumulant_gauge_cancel
    {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ v, ‖θ v‖ = 1)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (heven : ∀ i, Even (a.words i).length)
    (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (hG : ∀ l m, infraredLabelFlavor l.1.1 ≠ infraredLabelFlavor m.1.1 → G l m = 0)
    (z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ))
    (hB : ∀ i : Fin q, (z (Fin.castAdd 0 (Fin.castAdd q i))).1.1.val % 2 = 0)
    (hW : ∀ j : Fin q, (z (Fin.castAdd 0 (Fin.natAdd q j))).1.1.val % 2 ≠ 0) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let W (i : Fin (r + 1)) (b : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ) :=
      V i b x * ∏ j, χ (b j) (x j)
    let G' (l m : JetLeg × (ℤ × ℤ)) :=
      τ (infraredLabelFlavor l.1.1) (l.2 - m.2) * G l m
    let cov := fun F => jetKernelOneStepCovariance F (fun i => z (Fin.castAdd 0 i))
    jetKernelOneStepInputProduct a W z * renormalizedVertexCumulant a (cov G') =
      jetKernelOneStepInputProduct a V z * renormalizedVertexCumulant a (cov G) := by
  intro τ χ W G' cov
  let b (i : Fin q) := z (Fin.castAdd 0 (Fin.castAdd q i))
  let w (j : Fin q) := z (Fin.castAdd 0 (Fin.natAdd q j))
  let phase (l : JetLeg × (ℤ × ℤ)) := τ (infraredLabelFlavor l.1.1) l.2
  let u (i : Fin q) := phase (b i)
  let v (j : Fin q) := (phase (w j))⁻¹
  have hphase (l : JetLeg × (ℤ × ℤ)) : phase l ≠ 0 := by
    have h : ‖phase l‖ = 1 := by
      change ‖finiteVolumeJetChargeCharacter (jetBlackLabel (infraredLabelFlavor l.1.1))
        (p (infraredLabelFlavor l.1.1)) l.2 * θ l.2‖ = 1
      rw [norm_mul, hθ, mul_one]
      exact Complex.norm_exp_I_mul_ofReal _
    exact fun hz => by simp [hz] at h
  have hc : cov G' = fun i j => u i * v j * cov G i j := by
    apply Matrix.ext
    intro i j
    change τ (infraredLabelFlavor (b i).1.1) ((b i).2 - (w j).2) * G (b i) (w j) = _
    by_cases h : infraredLabelFlavor (b i).1.1 = infraredLabelFlavor (w j).1.1
    · rw [AddChar.map_sub_eq_div, div_eq_mul_inv]
      change _ = phase (b i) * (phase (w j))⁻¹ * G (b i) (w j)
      simp only [phase, h]
    · change _ = _ * G (b i) (w j)
      rw [hG _ _ h, mul_zero, mul_zero]
  have hinput : jetKernelOneStepInputProduct a W z =
      jetKernelOneStepInputProduct a V z * ∏ j, χ (z j).1 (z j).2 := by
    unfold jetKernelOneStepInputProduct
    simp only [W, Finset.prod_mul_distrib]
    exact congrArg (_ * ·) (jetKernelOneStep_prod_occurrences a (fun j => χ (z j).1 (z j).2))
  have hprod : (∏ j, χ (z j).1 (z j).2) * ((∏ i, u i) * ∏ j, v j) = 1 := by
    rw [Fin.prod_univ_add, Fin.prod_univ_zero, mul_one, Fin.prod_univ_add]
    have hb (i : Fin q) : χ (b i).1 (b i).2 = (u i)⁻¹ := by
      dsimp only [χ]
      rw [ite_eq_left (hB i), AddChar.inv_apply']
    have hw (j : Fin q) : χ (w j).1 (w j).2 = (v j)⁻¹ := by
      dsimp only [χ]
      rw [ite_eq_right (hW j)]
      exact (inv_inv (phase (w j))).symm
    change ((∏ i, χ (b i).1 (b i).2) * ∏ j, χ (w j).1 (w j).2) *
      ((∏ i, u i) * ∏ j, v j) = 1
    simp_rw [hb, hw]
    have hu : (∏ i, (u i)⁻¹) * ∏ i, u i = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (hphase (b i))
    have hv : (∏ j, (v j)⁻¹) * ∏ j, v j = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => inv_mul_cancel₀ (inv_ne_zero (hphase (w j)))
    rw [mul_mul_mul_comm, hu, hv, mul_one]
  rw [hinput, hc, jetKernelOneStep_cumulant_row_column a heven,
    mul_assoc (jetKernelOneStepInputProduct a V z), ← mul_assoc (∏ j, χ (z j).1 (z j).2),
    hprod, one_mul]

/-- The lifted planar part of a fully contracted shell term can be
evaluated with the unphased shell covariance. This is the gauge change
for the normalized, colour-masked rows of the vacuum comparison. -/
theorem witnessLastMode_liftedVacuumRow_cumulant_eq_unphased
    {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ)
    (hθ : ∀ v, ‖θ v‖ = 1)
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → (ℝ × ℝ) → ℂ) (ρ s cGram : ℝ)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (heven : ∀ i, Even (degree i + 2))
    (b : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (V : Fin (r + 1) → JetKernel p)
    (z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ))
    (hB : ∀ i : Fin q, (z (Fin.castAdd 0 (Fin.castAdd q i))).1.1.val % 2 = 0)
    (hW : ∀ j : Fin q, (z (Fin.castAdd 0 (Fin.natAdd q j))).1.1.val % 2 ≠ 0) :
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
    let cov := fun F => jetKernelOneStepCovariance F (fun i => z (Fin.castAdd 0 i))
    jetKernelOneStepInputProduct a W z * renormalizedVertexCumulant a (cov G') =
      jetKernelOneStepInputProduct a U z * renormalizedVertexCumulant a (cov G) := by
  intro e W U τ G G' cov
  have hG (l m : JetLeg × (ℤ × ℤ))
      (h : infraredLabelFlavor l.1.1 ≠ infraredLabelFlavor m.1.1) : G l m = 0 := by
    simp only [G, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing,
      sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing,
      h, and_false, ite_false, mul_zero]
  let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
    (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
  have hr (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) :
      W i l x = U i l x * ∏ j, χ (l j) (x j) := by
    let phase (j : Fin (a.words i).length) := χ (l j) (x j)
    have hp := (e i).prod_comp phase
    unfold W witnessLastModeLiftedVacuumRow U
    change _ * (if jetKernelOneStepWordColorMask (b i) (l ∘ e i) then
          (V i).value (degree i + 2) (l ∘ e i) (x ∘ e i) * (∏ j, phase (e i j)) else 0) =
      _ * (if jetKernelOneStepWordColorMask (b i) (l ∘ e i) then
          (V i).value (degree i + 2) (l ∘ e i) (x ∘ e i) else 0) * ∏ j, phase j
    rw [hp]
    split <;> simp [mul_assoc]
  have hW' : W = fun i l x => U i l x * ∏ j, χ (l j) (x j) :=
    funext fun i => funext fun l => funext fun x => hr i l x
  rw [hW']
  exact witnessLastMode_vacuumInput_cumulant_gauge_cancel θ hθ a
    (fun i => (hlen i).symm ▸ heven i) U G hG z hB hW

end TiltedIsing.Impl.Transfer
