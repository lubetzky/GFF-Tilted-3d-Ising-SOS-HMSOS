-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumFiniteMarked
import Mathlib.Tactic

/-! # Complete-degree input mass for the scalar shell increment -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

/-- The absolute, factorial-normalized and jet-rescaled mass of a
localized raw endpoint in one degree. The sum is over all absolute
occurrence positions. -/
noncomputable def witnessEndpointAbsoluteDegreeMass (Q : SourceRGRawKernel) (κ s : ℝ) (n : ℕ) :
    ℝ≥0∞ :=
  (n.factorial : ℝ≥0∞)⁻¹ *
    ∑' z : Fin n → JetLeg × (ℤ × ℤ), ENNReal.ofReal
      (jetPositionWeight κ s (fun j => (z j).2) * s ^ jetWordOrder (fun j => (z j).1) *
        ‖Q n (fun j => (z j).1) (fun j => (z j).2)‖)

private theorem castWordWeight {n m : ℕ} (h : n = m) (κ s : ℝ)
    (z : Fin n → JetLeg × (ℤ × ℤ)) :
    jetPositionWeight κ s (fun j => (z (Fin.cast h.symm j)).2) =
        jetPositionWeight κ s (fun j => (z j).2) ∧
      jetWordOrder (fun j => (z (Fin.cast h.symm j)).1) = jetWordOrder (fun j => (z j).1) ∧
      ∀ Q : SourceRGRawKernel,
        Q m (fun j => (z (Fin.cast h.symm j)).1) (fun j => (z (Fin.cast h.symm j)).2) =
          Q n (fun j => (z j).1) (fun j => (z j).2) := by
  subst m
  exact ⟨rfl, rfl, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite absolute degree mass at the Gram reserve supplies all
marked input rows, so the scalar derivative can be bounded directly
by the endpoint's degree mass. The corresponding ordinary budget is
supplied by the zero-source kernel norm (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sourceOnlyIncrement_linearBound_of_degreeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (κ ρ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (V : JetKernel p) (Q : SourceRGRawKernel) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s)
    (hreserve : 4 * Real.sqrt cΓ ≤ ρ)
    (O q : ℝ) (hO : 0 ≤ O) (hq : 0 ≤ q)
    (hsmall : c₁ / cΓ * (O / 2) < 1)
    (hOrdinary : V.normAt κ ρ s ≤ ENNReal.ofReal O)
    (hMarked : (∑' k : ℕ, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (k + 2)) *
      witnessEndpointAbsoluteDegreeMass Q κ s (k + 2)) ≤ ENNReal.ofReal q) :
    ∃ b : ℂ, HasDerivAt
      (fun t : ℂ => sourceRGSourceOnlyIncrement g V.value (fun n a x => t * Q n a x)) b 0 ∧
      ‖b‖ ≤ q * (1 - c₁ / cΓ * (O / 2))⁻¹ := by
  let X (n : ℕ) := Fin n → JetLeg × (ℤ × ℤ)
  let raw (n : ℕ) (z : X n) := jetPositionWeight κ s (fun j => (z j).2) *
    s ^ jetWordOrder (fun j => (z j).1) * ‖Q n (fun j => (z j).1) (fun j => (z j).2)‖
  let F (n : ℕ) (b : Fin n → Bool) (z : X n) :=
    if jetKernelOneStepWordColorMask b (fun j => (z j).1) then raw n z else 0
  let mass (n : ℕ) (b : Fin n → Bool) := ∑' z : X n, ENNReal.ofReal (F n b z)
  let A (n : ℕ) := ∑' z : X n, ENNReal.ofReal (raw n z)
  have hr (n : ℕ) (z : X n) : 0 ≤ raw n z :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg S.scale_pos.le _)) (norm_nonneg _)
  have hF (n : ℕ) (b : Fin n → Bool) (z : X n) : 0 ≤ F n b z := by unfold F; split_ifs <;> simp [hr]
  have hFA (n : ℕ) (b : Fin n → Bool) : mass n b ≤ A n := by
    apply ENNReal.tsum_le_tsum
    intro z
    unfold F
    split_ifs
    · exact le_rfl
    · simp
  have hfinite (k : ℕ) : witnessEndpointAbsoluteDegreeMass Q κ s (k + 2) ≠ ⊤ := by
    intro htop
    let B (j : ℕ) := ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (j + 2)) *
      witnessEndpointAbsoluteDegreeMass Q κ s (j + 2)
    have hBk : B k ≤ ENNReal.ofReal q := (ENNReal.le_tsum k).trans hMarked
    have hp : 0 < 4 * Real.sqrt (cΓ * s) := by positivity [S.gram_pos, S.scale_pos]
    unfold B at hBk
    rw [htop, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hp _)))] at hBk
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hBk
  have hA (k : ℕ) : A (k + 2) ≠ ⊤ := by
    intro htop
    have h := hfinite k
    unfold witnessEndpointAbsoluteDegreeMass at h
    change ((k + 2).factorial : ℝ≥0∞)⁻¹ * A (k + 2) ≠ ⊤ at h
    rw [htop, ENNReal.mul_top (by simp)] at h
    exact h rfl
  have hpart (n : ℕ) : (∑ b : Fin n → Bool, mass n b) = A n := by
    have hcomm := ENNReal.tsum_comm (f := fun (b : Fin n → Bool) (z : X n) => ENNReal.ofReal (F n b z))
    simp only [tsum_fintype] at hcomm
    change (∑ b : Fin n → Bool, mass n b) = _
    rw [show (∑ b : Fin n → Bool, mass n b) = _ from hcomm]
    apply tsum_congr
    intro z
    simp only [F, jetKernelOneStepWordColorMask_iff, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
    simp
  have hfm (k : ℕ) (b : Fin (k + 2) → Bool) : mass (k + 2) b ≠ ⊤ :=
    ((hFA _ _).trans_lt (lt_top_iff_ne_top.mpr (hA k))).ne
  let marked (w : Σ k : ℕ, Fin (k + 2) → Bool) :=
    ((s ^ 2)⁻¹ * ((w.1 + 2).factorial : ℝ)⁻¹) * (mass (w.1 + 2) w.2).toReal
  have hs₂ : 0 < s ^ 2 := by positivity [S.scale_pos]
  have hm (w) : 0 ≤ marked w := by unfold marked; positivity
  let M := (s ^ 2)⁻¹ * q
  have hM : 0 ≤ M := mul_nonneg (inv_nonneg.mpr hs₂.le) hq
  have hbudget : (∑' w, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * marked w)) ≤
      ENNReal.ofReal M := by
    let G (k : ℕ) := ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (k + 2))
    have he (k : ℕ) (b : Fin (k + 2) → Bool) :
        ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (k + 2) * marked ⟨k,b⟩) =
        ENNReal.ofReal ((s ^ 2)⁻¹) *
          (G k * (((k + 2).factorial : ℝ≥0∞)⁻¹ * mass (k + 2) b)) := by
      dsimp only [marked, G]
      have hn : ENNReal.ofReal (((k + 2).factorial : ℝ)⁻¹) =
          ((k + 2).factorial : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), hn, ENNReal.ofReal_toReal (hfm k b)]
      ac_rfl
    have hcolor (k : ℕ) :
        (∑' b : Fin (k + 2) → Bool, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (k + 2) *
          marked ⟨k,b⟩)) = ENNReal.ofReal ((s ^ 2)⁻¹) *
          (G k * witnessEndpointAbsoluteDegreeMass Q κ s (k + 2)) := by
      simp only [he]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, tsum_fintype, hpart]
      rfl
    rw [ENNReal.tsum_sigma']
    simp only [hcolor]
    unfold M
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hMarked bot_le
  have hOrd : (∑' w : Σ k : ℕ, Fin (k + 2) → Bool, ENNReal.ofReal
      ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * ((s ^ 2)⁻¹ *
        (V.maskedDegreeNorm κ s w.1 (jetKernelOneStepWordColorMask w.2)).toReal))) ≤
      ENNReal.ofReal O :=
    (witnessEndpoint_vacuumOrdinaryBudget_le_norm hV hρ S.scale_pos S.gram_pos.le hreserve).trans hOrdinary
  obtain ⟨b,hb,hbq⟩ := witnessEndpoint_sourceOnlyIncrement_linearBound_of_finiteMarkedRows
    g κ ρ s c₁ cΓ S V Q hρ hV marked hm O M hO hM hsmall hOrd hbudget (by
      intro j d i
      let L := (d.family.words i).length
      let k := d.degree i
      let h : L = k + 2 := d.length i
      let E : X L ≃ X (k + 2) := Equiv.arrowCongr' (finCongr h) (Equiv.refl _)
      have hE (z : X L) (l : Fin (k + 2)) : E z l = z (Fin.cast h.symm l) := rfl
      let W (z : X L) := (s ^ 2)⁻¹ * jetPositionWeight κ s (fun l => (z l).2) *
        ‖(s : ℂ) ^ jetWordOrder (fun l => (z l).1) *
          sourceRGRawMaskedInput d.family d.mask (fun _ => Q) i
            (fun l => (z l).1) (fun l => (z l).2)‖
      have hmask (z : X L) : d.mask i (fun j => (z j).1) ↔
          jetKernelOneStepWordColorMask (d.color i) (fun j => (E z j).1) := by
        unfold SourceRGVacuumColorDatum.mask jetKernelOneStepWordColorMask
        constructor
        · intro hz l
          have hcast : Fin.cast (d.length i) (Fin.cast h.symm l) = l := Fin.ext rfl
          simpa only [hE, hcast] using hz (Fin.cast h.symm l)
        · intro hz l
          simpa only [hE, Fin.cast_cast, Fin.cast_eq_self] using hz (Fin.cast h l)
      have he (z : X L) : W z = (s ^ 2)⁻¹ * F (k + 2) (d.color i) (E z) := by
        rcases castWordWeight h κ s z with ⟨hw,horder,hval⟩
        by_cases hz : d.mask i (fun l => (z l).1)
        · have hz' := (hmask z).mp hz
          have hf : F (k + 2) (d.color i) (E z) = raw (k + 2) (E z) := ite_eq_left hz'
          have hraw : sourceRGRawMaskedInput d.family d.mask (fun _ => Q) i
              (fun l => (z l).1) (fun l => (z l).2) =
                Q L (fun l => (z l).1) (fun l => (z l).2) := ite_eq_left hz
          simp only [W, hraw, hf, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos S.scale_pos, raw, hE, hw, horder, hval]
          ring
        · have hf : F (k + 2) (d.color i) (E z) = 0 := ite_eq_right ((hmask z).not.mp hz)
          have hraw : sourceRGRawMaskedInput d.family d.mask (fun _ => Q) i
              (fun l => (z l).1) (fun l => (z l).2) = 0 := ite_eq_right hz
          simp only [W, hf, hraw, mul_zero, norm_zero]
      have hS : Summable (F (k + 2) (d.color i)) := by
        simpa only [ENNReal.toReal_ofReal (hF _ _ _)] using ENNReal.summable_toReal (hfm k (d.color i))
      have hM' : (mass (k + 2) (d.color i)).toReal = ∑' z, F (k + 2) (d.color i) z := by
        dsimp only [mass]
        rw [← ENNReal.ofReal_tsum_of_nonneg (hF _ _) hS,
          ENNReal.toReal_ofReal (tsum_nonneg (hF _ _))]
      have hsum : Summable W :=
        (E.summable_iff.mpr (hS.mul_left (s ^ 2)⁻¹)).congr (fun z => (he z).symm)
      refine ⟨hsum, ?_⟩
      change (∑' z, W z) ≤ ((k + 2).factorial : ℝ) * marked ⟨k,d.color i⟩
      simp only [he, marked, tsum_mul_left, E.tsum_eq, hM']
      have hf : ((k + 2).factorial : ℝ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp)
  refine ⟨b,hb,hbq.trans_eq ?_⟩
  unfold M
  rw [← mul_assoc, mul_inv_cancel₀ hs₂.ne', one_mul]

end TiltedIsing.Impl.Transfer
