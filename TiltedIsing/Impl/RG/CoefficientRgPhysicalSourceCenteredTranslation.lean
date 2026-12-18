-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredDatumSpatial
import Mathlib.Tactic

/-! # Reanchoring the centered occurrence cumulant -/

public section

namespace TiltedIsing.Impl.RG

/-- Moving a contracted marked leg and translating the whole array
commute when its source is translated with the sites. -/
theorem sourceShellHistoryMoveSite_translate {q : ℕ}
    (a : Fin q → JetLeg × (ℤ × ℤ)) (i : Option (Fin q)) (u t : ℤ × ℤ) :
    sourceShellHistoryMoveSite (configTranslate a t) i (u + t) =
      configTranslate (sourceShellHistoryMoveSite a i u) t := by
  classical
  cases i with
  | none => rfl
  | some i =>
    funext j
    by_cases hj : j = i <;> simp [sourceShellHistoryMoveSite, configTranslate, hj]

/-- The retained phase in the centered subtraction uses the relative
positions of its marked legs. It is invariant under a common translation
of the occurrence sites and the source (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGMarkedRetainedAngle_translate {q n : ℕ}
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (u t : ℤ × ℤ) (k : Fin n → ℂ) :
    sourceRGMarkedRetainedAngle (configTranslate z t) i l (u + t) k =
      sourceRGMarkedRetainedAngle z i l u k := by
  have hsub (x y : ℤ × ℤ) :
      jetShellSite (x + t) - jetShellSite (y + t) = jetShellSite x - jetShellSite y := by
    apply Complex.ext <;> simp [jetShellSite, Int.cast_add]
  simp only [sourceRGMarkedRetainedAngle, configTranslate, hsub]

/-- The centered Gaussian occurrence cumulant at the marked pair, with
momenta for any retained marked legs. The marked coordinates enter the
subtracted term only through their replacement by the source site
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGCenteredVertexCumulant
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (u : ℤ × ℤ) (k : Fin n → ℂ) : ℂ :=
  let b := z ∘ sourceBlackBlock q n
  let w := z ∘ sourceWhiteBlock q n
  let bi := sourceRGOccurrenceInBlock (sourceBlackBlock q n) i
  let wi := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) l
  let b' := sourceShellHistoryMoveSite b bi u
  let w' := sourceShellHistoryMoveSite w wi u
  let V : Matrix (Fin q) (Fin q) ℂ := fun f j => g.value (b f) (w j)
  let V' : Matrix (Fin q) (Fin q) ℂ := fun f j => g.value (b' f) (w' j)
  Complex.exp (Complex.I * (sourceRGMarkedRetainedAngle z i l u k : ℂ)) *
    renormalizedVertexCumulant a V - renormalizedVertexCumulant a V'

/-- Translation leaves the complete centered Wick cumulant unchanged.
The two covariance arrays and the relative phase are separately
invariant, so this applies before summing or taking norms. -/
theorem sourceRGCenteredVertexCumulant_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i l : Fin (q + q + n))
    (u t : ℤ × ℤ) (k : Fin n → ℂ) :
    sourceRGCenteredVertexCumulant g a (configTranslate z t) i l (u + t) k =
      sourceRGCenteredVertexCumulant g a z i l u k := by
  let b := z ∘ sourceBlackBlock q n
  let w := z ∘ sourceWhiteBlock q n
  let bi := sourceRGOccurrenceInBlock (sourceBlackBlock q n) i
  let wi := sourceRGOccurrenceInBlock (sourceWhiteBlock q n) l
  have hb : configTranslate z t ∘ sourceBlackBlock q n = configTranslate b t := rfl
  have hw : configTranslate z t ∘ sourceWhiteBlock q n = configTranslate w t := rfl
  have hV (A D : Fin q → JetLeg × (ℤ × ℤ)) :
      (fun f j => g.value (configTranslate A t f) (configTranslate D t j)) =
        fun f j => g.value (A f) (D j) := by
    funext f j
    exact g.translate t (A f) (D j)
  unfold sourceRGCenteredVertexCumulant
  simp only [hb, hw, sourceRGMarkedRetainedAngle_translate,
    sourceShellHistoryMoveSite_translate, hV, b, w]

end TiltedIsing.Impl.RG
