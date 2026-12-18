-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredUnpinned
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedColor
import Mathlib.Tactic

/-! # Centered color terms in the physical jet norm -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Jet transport for the complete signed cumulant. Moving the marked sites
preserves both contracted words' jet labels, so both cumulants have the
same row and column factors (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGCenteredVertexCumulant_rescaleJets
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (s : ℝ)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (u : ℤ × ℤ) (k : Fin n → ℂ) :
    sourceRGCenteredVertexCumulant (sourceRGRescaledPairing g s) a z i l u k =
      ((∏ f, ((s : ℂ) ^ (z (sourceBlackBlock q n f)).1.2.order)⁻¹) *
        ∏ f, ((s : ℂ) ^ (z (sourceWhiteBlock q n f)).1.2.order)⁻¹) *
        sourceRGCenteredVertexCumulant g a z i l u k := by
  let b := z ∘ sourceBlackBlock q n
  let w := z ∘ sourceWhiteBlock q n
  let bi := sourceRGOccurrenceInBlock (sourceBlackBlock q n) i
  let wi := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) l
  let b' := sourceShellHistoryMoveSite b bi u
  let w' := sourceShellHistoryMoveSite w wi u
  let V (P : JetKernelOneStepPairingData p) (B W : Fin q → JetLeg × (ℤ × ℤ)) :=
    renormalizedVertexCumulant a (fun f j => P.value (B f) (W j))
  let phase := Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z i l u k : ℂ))
  have hV (B W : Fin q → JetLeg × (ℤ × ℤ)) :
      V (sourceRGRescaledPairing g s) B W =
        ((∏ f, ((s : ℂ) ^ (B f).1.2.order)⁻¹) *
          ∏ f, ((s : ℂ) ^ (W f).1.2.order)⁻¹) * V g B W :=
    jetKernelOneStep_cumulant_row_column a heven (fun f j => g.value (B f) (W j)) _ _
  change phase * V (sourceRGRescaledPairing g s) b w - V (sourceRGRescaledPairing g s) b' w' =
    _ * (phase * V g b w - V g b' w')
  rw [hV b w, hV b' w']
  have hb (f : Fin q) : (b' f).1 = (b f).1 := sourceShellHistoryMoveSite_fst b bi u f
  have hw (f : Fin q) : (w' f).1 = (w f).1 := sourceShellHistoryMoveSite_fst w wi u f
  simp only [hb, hw]
  change phase * (_ * V g b w) - _ * V g b' w' = _ * (phase * V g b w - V g b' w')
  dsimp [b, w]
  ring

/-- Multiplying the rescaled centered cumulant by the rescaled complete
child product leaves the original signed product with precisely the
retained jet weight. The equality holds before summation or alternation
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredDatum_jetTransport
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {s : ℝ} (hs : 0 < s) {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (j : Fin r) → (Fin (a.words j).length → JetLeg) →
      (Fin (a.words j).length → ℤ × ℤ) → ℂ)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (u : ℤ × ℤ) (k : Fin n → ℂ) :
    sourceRGCenteredVertexCumulant (sourceRGRescaledPairing g s) a z i l u k *
        jetKernelOneStepInputProduct a (fun j α x => (s : ℂ) ^ jetWordOrder α * K j α x) z =
      (s : ℂ) ^ jetWordOrder (fun f => (z (sourceRetainedBlock q n f)).1) *
        (sourceRGCenteredVertexCumulant g a z i l u k * jetKernelOneStepInputProduct a K z) := by
  let weight (j : Fin (q + q + n)) := (s : ℂ) ^ (z j).1.2.order
  let B := ∏ j, weight (sourceBlackBlock q n j)
  let W := ∏ j, weight (sourceWhiteBlock q n j)
  have hsplit :
      (∏ j, (s : ℂ) ^ jetWordOrder (fun f => (z ((a.words j).get f)).1)) =
        B * W * (s : ℂ) ^ jetWordOrder (fun f => (z (sourceRetainedBlock q n f)).1) := by
    simp only [jetWordOrder, ← Finset.prod_pow_eq_pow_sum]
    rw [show (∏ j, ∏ f : Fin (a.words j).length, (s : ℂ) ^ (z ((a.words j).get f)).1.2.order) =
      ∏ j, weight j from jetKernelOneStep_prod_occurrences a weight]
    rw [Fin.prod_univ_add, Fin.prod_univ_add]
    rfl
  rw [sourceRGCenteredVertexCumulant_rescaleJets g s a heven]
  simp only [jetKernelOneStepInputProduct, Finset.prod_mul_distrib, hsplit, Finset.prod_inv_distrib]
  change (B⁻¹ * W⁻¹ * _) * ((B * W * _) * _) = _
  have hB : B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by exact_mod_cast hs.ne')
  have hW : W ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by exact_mod_cast hs.ne')
  field_simp

end TiltedIsing.Impl.RG
