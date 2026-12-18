-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSignedOccurrenceSum

import Mathlib.Tactic

/-! # The signed marked coefficient indexed by complete labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

private theorem wickSineMarkedCompleteRow_fixedExternal_summable
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    {g dg : JetKernelOneStepPairingData p} {κ b s c₁ cΓ c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s c₁' cΓ') (hb : 0 < b)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (hdeg : ∀ i, 2 ≤ (a.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :
    Summable (fun u => wickSineMarkedCompleteRow a h g dg s o mask K
      (jetKernelOneStepOccurrences u α x.val)) := by
  let Z := {z : Fin (q + q + (n + 1)) → JetLeg × Pt //
    (z ((a.words root).get (pivot root))).2 = 0}
  let e (u : Fin (q + q) → JetLeg × Pt) : Z :=
    ⟨jetKernelOneStepOccurrences u α x.val, by
      rw [hpin]
      change (Fin.append u (fun j => (α j, x.val j)) (Fin.natAdd (q + q) (0 : Fin (n + 1)))).2 = 0
      rw [Fin.append_right]
      exact x.property⟩
  have he : Function.Injective e := by
    intro u v huv
    funext i
    have hh := congrArg (fun z : Z => z.val (Fin.castAdd (n + 1) i)) huv
    simpa only [e, jetKernelOneStepOccurrences, Fin.append_left] using hh
  exact (wickSineMarkedCompleteRow_summable_of_finiteAt a h S T o mask K S.kappa_nonneg hb
    hK hdeg root pivot).comp_injective (i := e) he

/-- At fixed retained labels and positions, the signed derivative equals the
complete-label sum of the original line and cofactor marks. Restoring the jet
units cancels the Gram normalization and retains precisely the inverse retained
jet factor. -/
theorem wickCovarianceMarkedRelative_sum_eq_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    {g dg : JetKernelOneStepPairingData p} {κ b s c₁ cΓ c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s c₁' cΓ') (hb : 0 < b)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (hdeg : ∀ i, 2 ≤ (a.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
    let c := (((2 * cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α
    let A := jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul 1)
    let G := jetKernelOneStepUnitPairing s (2 * cΓ) g.value
    let dG := jetKernelOneStepUnitPairing s (2 * cΓ) dg.value
    (c⁻¹ * jetKernelOneStepDatumNormalization a) *
      (∑' u : Fin (q + q) → JetLeg × Pt, jetWickCompleteSignedMarks a G dG A
        (jetKernelOneStepOccurrences u α x.val)) =
    (jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder α)⁻¹) *
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, ∑ o,
        ∑ l : Fin (q + q) → JetLeg,
          wickSineMarkedCompleteCoefficient a h g dg s o mask K (Fin.append l α) x := by
  intro c A G dG
  have hrel := wickCompleteSignedMarks_tsum_eq_sum_occurrences a g dg s (2 * cΓ) κ b c₁ cΓ c₁' cΓ'
    S T hb mask K hK hdeg root pivot hpin α x
  change (∑' u : Fin (q + q) → JetLeg × Pt, jetWickCompleteSignedMarks a G dG A
    (jetKernelOneStepOccurrences u α x.val)) =
    (((2 * cΓ * s : ℝ) : ℂ)⁻¹) ^ q *
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, ∑ o, ∑' u,
        wickSineMarkedCompleteRow a h g dg s o mask K (jetKernelOneStepOccurrences u α x.val) at hrel
  have hlabel (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) :=
    wickSineMarkedCompleteCoefficient_sum_eq_of_summable a h g dg s o mask K α x
      (wickSineMarkedCompleteRow_fixedExternal_summable a S T hb mask K hK hdeg root pivot hpin α x h o)
  rw [hrel]
  simp_rw [hlabel]
  let z : ℂ := ((2 * cΓ * s : ℝ) : ℂ)⁻¹ ^ q
  have hz : z ≠ 0 := pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (by positivity [S.gram_pos, S.scale_pos] : 2 * cΓ * s ≠ 0)))
  have hc : c⁻¹ * jetKernelOneStepDatumNormalization a * z =
      jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder α)⁻¹ := by
    change (z * (s : ℂ) ^ jetWordOrder α)⁻¹ * _ * z = _
    rw [mul_inv_rev]
    calc
      _ = z⁻¹ * z * (jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder α)⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hz, one_mul]
  rw [← mul_assoc, hc]

end TiltedIsing.Impl.RG.Packet3
