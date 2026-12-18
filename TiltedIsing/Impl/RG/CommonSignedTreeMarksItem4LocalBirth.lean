-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed

/-! # The actual prescribed local directions in incoming field units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The two local replacements of the positive-shell pencil. The quartic
includes the variation of the square converting it into the old units. -/
@[expose] noncomputable def Item4Pencil.localInputVariation {D : KernelChart} {J : ℕ}
    {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (k : ℕ)
    (x v : Item4EndpointCoordinates D.p Q J) (i : Bool) : JetKernel D.p :=
  let a := x.pencil P.activity P.relativeActivity P.ratio
  let d := v.pencil P.activity P.relativeActivity P.ratio
  let u := P.history + a.history
  let ζ := 1 + (u (k + 1)).2
  let q := (u (k + 1)).1.2.2
  let w := d.history (k + 1)
  if i then jetLocalQuartic D.p (ζ ^ 2 * w.1.2.2 + 2 * ζ * q * w.2)
  else D.embed (k + 1) ⟨w.1.1, w.1.2.1, 0⟩

private theorem item4_embed_le_four (D : KernelChart) (k : ℕ) (c : JetLocalCoefficients)
    (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (D.embed k c).value n a x = 0 := by
  cases hD : D.loc <;> simp [KernelChart.embed, hD, JetKernel.localize, JetKernel.finSum,
    JetKernel.add, JetKernel.smul, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite,
    show n ≠ 2 by omega, show n ≠ 4 by omega, sineSlope_value_eq_zero_of_ne_two]

/-- Both local variations have at most four fields on every address. -/
theorem Item4Pencil.localInputVariation_value_eq_zero_of_lt_degree
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (k : ℕ) (x v : Item4EndpointCoordinates D.p Q J) (i : Bool)
    (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg) (z : Fin n → Pt) :
    (P.localInputVariation k x v i).value n a z = 0 := by
  cases i
  · exact item4_embed_le_four D (k + 1) _ n hn a z
  · simp [Item4Pencil.localInputVariation, jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]

/-- In a fixed observation shell the two prescribed local direction
kernels have a common joined bound. The norm of the embedded quadratic
direction may depend on the observation shell. -/
theorem Item4Pencil.item4_localInputVariation_joinedBound
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (k : ℕ) (hk : k < J) (κ b r : ℝ) (hb : 0 < b) (hP : 0 ≤ P.activity) :
    let E := Item4EndpointCoordinates D.p Q J
    let s := infraredScale D.shell (k + 1)
    let u (x : E) := P.history + (x.pencil P.activity P.relativeActivity P.ratio).history
    (∀ x ∈ ball (0 : E) r, ‖(u x (k + 1)).1‖ ≤ 1 ∧ ‖(u x (k + 1)).2‖ ≤ 1) →
    ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i : Bool,
        wickJoinedNormAt (P.localInputVariation k x v i) κ b s ≤ ENNReal.ofReal (C * P.activity) := by
  intro E s u hu
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Q' : JetKernelTreeNormParameters := ⟨κ, b, s, hb, hs⟩
  letI localNorm := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Q'
  letI localSpace := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Q'
  obtain ⟨L, hL⟩ := D.item4Embed_exists_clm Q' (k + 1) rfl
  let C := ‖L‖ + 8 * b ^ 4 + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx v hv i
  let ζ := 1 + (u x (k + 1)).2
  let q := (u x (k + 1)).1.2.2
  let w := (v.pencil P.activity P.relativeActivity P.ratio).history (k + 1)
  have hw : ‖w‖ ≤ P.activity := by
    have hn : ‖v.2.2.1.2 ⟨k, hk⟩‖ ≤ 1 :=
      (norm_le_pi_norm _ _).trans ((norm_snd_le v.2.2.1).trans
        ((norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans ((norm_snd_le v).trans hv))))
    dsimp only [w]
    rw [Item4Coordinates.history, dite_eq_left hk]
    change ‖(P.activity : ℂ) • v.2.2.1.2 ⟨k, hk⟩‖ ≤ P.activity
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hP]
    exact mul_le_of_le_one_right hP hn
  rcases i with _ | _
  · let l : JetFlowLocalVector := (w.1.1, w.1.2.1, 0)
    have hl : ‖l‖ ≤ P.activity := by
      change max ‖w.1.1‖ (max ‖w.1.2.1‖ ‖(0 : ℂ)‖) ≤ _
      exact max_le ((norm_fst_le w.1).trans ((norm_fst_le w).trans hw))
        (max_le ((norm_fst_le w.1.2).trans ((norm_snd_le w.1).trans ((norm_fst_le w).trans hw)))
          (by simpa only [norm_zero] using hP))
    have hn := L.le_opNorm l
    have hmass : (L l).val.normAt κ b s ≤ ENNReal.ofReal (‖L‖ * P.activity) := by
      apply (ENNReal.toReal_le_toReal (L l).property.ne ENNReal.ofReal_ne_top).mp
      rw [ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hP)]
      exact hn.trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
    change wickJoinedNormAt (D.embed (k + 1) (jetFlowLocalDecode l)) κ b s ≤ _
    refine (wickJoinedNormAt_le_normAt_of_degree_le_four _ _ _ _ hs.le (item4_embed_le_four D _ _)).trans ?_
    rw [← hL l]
    exact hmass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith [show 0 ≤ 8 * b ^ 4 by positivity]) hP))
  · have hz : ‖ζ‖ ≤ 2 := by
      have h := (norm_add_le (1 : ℂ) (u x (k + 1)).2)
      rw [norm_one] at h
      dsimp only [ζ]
      linarith only [h, (hu x hx).2]
    have hq : ‖q‖ ≤ 1 := (norm_snd_le _).trans ((norm_snd_le _).trans (hu x hx).1)
    have hQuartic : ‖w.1.2.2‖ ≤ P.activity :=
      (norm_snd_le _).trans ((norm_snd_le _).trans ((norm_fst_le w).trans hw))
    have hz' : ‖w.2‖ ≤ P.activity := (norm_snd_le w).trans hw
    have hCoeff : ‖ζ ^ 2 * w.1.2.2 + 2 * ζ * q * w.2‖ ≤ 8 * P.activity := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_pow, Complex.norm_ofNat]
      calc
        _ ≤ (2 : ℝ) ^ 2 * P.activity + 2 * 2 * 1 * P.activity := by gcongr
        _ = _ := by ring
    refine (wickJoinedNormAt_jetLocalQuartic_le D.p (ζ ^ 2 * w.1.2.2 + 2 * ζ * q * w.2) κ b s hs).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left hCoeff (by positivity)).trans ?_
    rw [show b ^ 4 * (8 * P.activity) = (8 * b ^ 4) * P.activity by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [norm_nonneg L]) hP

end TiltedIsing.Impl.RG.Packet3
