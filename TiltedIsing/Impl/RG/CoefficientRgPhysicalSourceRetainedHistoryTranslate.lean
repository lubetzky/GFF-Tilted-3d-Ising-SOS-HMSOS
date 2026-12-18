-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredTranslation
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryOutput
import Mathlib.Tactic

/-! # Translation of a retained sampling term -/

public section

namespace TiltedIsing.Impl.RG

/-- The spatial weight and complex Wick sampling value before the endpoint
coefficients are inserted (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGRetainedHistorySample
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (K : (ℤ × ℤ) → ℂ) (κ s : ℝ)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (contracted : Fin (q + q + n)) (slot : Fin n) (source sample : ℤ × ℤ) : ℝ × ℂ :=
  let sites (i : Fin n) := (z (sourceRetainedBlock q n i)).2
  let moved := Function.update z contracted ((z contracted).1, source)
  let V : Matrix (Fin q) (Fin q) ℂ := fun b w =>
    g.value (moved (sourceBlackBlock q n b)) (moved (sourceWhiteBlock q n w))
  (jetPositionWeight κ s (Fin.cons source (Function.update sites slot sample)),
    (K (sites slot - sample) - K (source - sample)) *
      sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V)

/-- Reanchoring a sampling term translates the source, the output sites
and the sampling site together. The centered Wick value, the two kernel
arguments and the spatial weight all have the original values
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_sample_translate
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (g : JetKernelOneStepPairingData p)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (K : (ℤ × ℤ) → ℂ) (κ s : ℝ)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
    (contracted : Fin (q + q + n)) (slot : Fin n) (source sample shift : ℤ × ℤ) :
    let term z source sample :=
      sourceRGRetainedHistorySample g a h K κ s z contracted slot source sample
    term (configTranslate z shift) (source + shift) (sample + shift) = term z source sample := by
  classical
  intro term
  have hm :
      Function.update (configTranslate z shift) contracted ((z contracted).1, source + shift) =
        configTranslate (Function.update z contracted ((z contracted).1, source)) shift := by
    funext i
    by_cases hi : i = contracted <;> simp [configTranslate, hi]
  have hs (sites : Fin n → ℤ × ℤ) :
      Fin.cons (source + shift) (Function.update (fun i => sites i + shift) slot (sample + shift)) =
        fun i => (Fin.cons source (Function.update sites slot sample) : Fin (n + 1) → ℤ × ℤ) i + shift := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    by_cases hj : j = slot <;> simp [hj]
  have hv (moved : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
      (fun b w => g.value (configTranslate moved shift (sourceBlackBlock q n b))
          (configTranslate moved shift (sourceWhiteBlock q n w)) : Matrix (Fin q) (Fin q) ℂ) =
        fun b w => g.value (moved (sourceBlackBlock q n b)) (moved (sourceWhiteBlock q n w)) := by
    funext b w
    exact g.translate shift _ _
  have hweight (sites : Fin (n + 1) → ℤ × ℤ) :
      jetPositionWeight κ s (fun i => sites i + shift) = jetPositionWeight κ s sites := by
    rw [jetPositionWeight, jetPositionDiameter_translate]
    rfl
  dsimp only [term, sourceRGRetainedHistorySample]
  rw [show (configTranslate z shift contracted).1 = (z contracted).1 from rfl, hm, hv]
  change (jetPositionWeight κ s (Fin.cons (source + shift)
      (Function.update (fun i => (z (sourceRetainedBlock q n i)).2 + shift) slot (sample + shift))),
    (K (((z (sourceRetainedBlock q n slot)).2 + shift) - (sample + shift)) -
      K ((source + shift) - (sample + shift))) * _) = _
  rw [hs, hweight, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

end TiltedIsing.Impl.RG
