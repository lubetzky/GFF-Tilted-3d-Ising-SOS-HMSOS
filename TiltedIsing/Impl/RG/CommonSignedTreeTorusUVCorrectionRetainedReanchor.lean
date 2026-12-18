-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedAssembly
public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialRunningBudget
import Mathlib.Tactic

/-! # Moving the root of a complete cutoff-correction history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- Read the rooted row directly on its complete occurrence configuration. -/
theorem correctionRootedHistoryMass_complete
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q + q + n))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (Fin m → Pt) → (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (κ s : ℝ) (pin : Fin n) (u : CorrectionRootedHistories a pin m) :
    let z := u.1.1.val
    let out := z ∘ sourceRetainedBlock q n
    let X := Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ out) ∪
      Set.range (rgIntegerDisplacement ∘ u.1.2)
    let C := jetKernelOneStepCovariance g (fun k => z (Fin.castAdd n k))
    correctionRootedHistoryMass a g K κ s pin u =
      (s ^ jetWordOrder (Prod.fst ∘ out) * Real.exp (κ * Real.sqrt (s * Metric.diam X)) /
        (n.factorial : ℝ)) *
      ‖jetKernelOneStepDatumNormalization a *
        (jetKernelOneStepInputProduct a (K u.1.2) z *
          renormalizedVertexBBFChannel a C u.2.1.val u.2.2.val)‖ := by
  intro z out X C
  let E := correctionCompleteWordEquiv q pin m
  have h := congrArg (fun w : CorrectionCompleteWord q pin m => w.1.val) (E.apply_symm_apply u.1)
  change Fin.append ((E.symm u.1).2) (E.symm u.1).1.1.val = z at h
  unfold correctionRootedHistoryMass correctionRetainedWordWeight correctionRetainedHistoryRow
  change _ * ‖jetKernelOneStepDatumNormalization a *
      (jetKernelOneStepInputProduct a (K u.1.2)
        (jetKernelOneStepOccurrences (E.symm u.1).2 (Prod.fst ∘ out) (Prod.snd ∘ out)) *
        renormalizedVertexBBFChannel a C u.2.1.val u.2.2.val)‖ = _
  exact congrArg (fun w => _ * ‖jetKernelOneStepDatumNormalization a *
    (jetKernelOneStepInputProduct a (K u.1.2) w *
      renormalizedVertexBBFChannel a C u.2.1.val u.2.2.val)‖) h

/-- The normalized relative mass of an individual correction history
is independent of which retained occurrence is fixed. The internal
word, retained word and source offsets all undergo the same translation. -/
theorem correctionRootedHistoryMass_reanchor
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q + q + n))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (Fin m → Pt) → (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (hg : ∀ t l b, g (l.1, l.2 + t) (b.1, b.2 + t) = g l b)
    (hK : ∀ t (marks : Fin m → Pt) i α x,
      ‖K (fun j => marks j + t) i α (fun j => x j + t)‖ = ‖K marks i α x‖)
    (κ s : ℝ) (pin pin' : Fin n) :
    let e : CorrectionRootedHistories a pin m ≃ CorrectionRootedHistories a pin' m :=
      Equiv.prodCongr (sourceRGReanchorFieldOffsets
        (sourceRetainedBlock q n pin) (sourceRetainedBlock q n pin')) (Equiv.refl _)
    ∀ u, correctionRootedHistoryMass a g K κ s pin' (e u) =
      correctionRootedHistoryMass a g K κ s pin u := by
  intro e u
  let t := -(u.1.1.val (sourceRetainedBlock q n pin')).2
  let shift (l : JetLeg × Pt) := (l.1, l.2 + t)
  have hWord (j) : (e u).1.1.val j = shift (u.1.1.val j) := rfl
  have hMarks (j) : (e u).1.2 j = u.1.2 j + t := rfl
  have hInt : jetKernelOneStepCovariance g (fun j => (e u).1.1.val (Fin.castAdd n j)) =
      jetKernelOneStepCovariance g (fun j => u.1.1.val (Fin.castAdd n j)) := by
    ext i j
    simp only [jetKernelOneStepCovariance, hWord]
    exact hg t _ _
  have hProd : ‖jetKernelOneStepInputProduct a (K (e u).1.2) (e u).1.1.val‖ =
      ‖jetKernelOneStepInputProduct a (K u.1.2) u.1.1.val‖ := by
    simp only [jetKernelOneStepInputProduct, norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp only [hWord, shift]
    exact hK t u.1.2 i _ _
  have hadd (x : Pt) : rgIntegerDisplacement (x + t) =
      rgIntegerDisplacement x + rgIntegerDisplacement t :=
    Prod.ext (Int.cast_add _ _) (Int.cast_add _ _)
  let X (v : Fin (q + q + n) → JetLeg × Pt) (marks : Fin m → Pt) :=
    Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ v ∘ sourceRetainedBlock q n) ∪
      Set.range (rgIntegerDisplacement ∘ marks)
  have hX : X (e u).1.1.val (e u).1.2 =
      (fun x => x + rgIntegerDisplacement t) '' X u.1.1.val u.1.2 := by
    simp only [X, Set.image_union, ← Set.range_comp]
    congr 1
    · apply congrArg Set.range
      funext j
      simpa only [Function.comp_apply, hWord, shift] using
        hadd (u.1.1.val (sourceRetainedBlock q n j)).2
    · apply congrArg Set.range
      funext j
      simpa only [Function.comp_apply, hMarks] using hadd (u.1.2 j)
  have hD := congrArg Metric.diam hX
  rw [(isometry_add_right _).diam_image] at hD
  simp only [correctionRootedHistoryMass_complete, norm_mul, hInt, hProd]
  change _ * Real.exp (κ * Real.sqrt (s * Metric.diam (X (e u).1.1.val (e u).1.2))) / _ * _ =
    _ * Real.exp (κ * Real.sqrt (s * Metric.diam (X u.1.1.val u.1.2))) / _ * _
  rw [hD]
  rfl

/-- A bound on the absolute histories at the original root thus pays
the alternating contraction rooted at any retained occurrence. -/
theorem correctionAlternatingContraction_relativeMass_le_of_oneRoot
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (Fin m → Pt) → (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (hg : ∀ t l b, g (l.1, l.2 + t) (b.1, b.2 + t) = g l b)
    (hK : ∀ t (marks : Fin m → Pt) i α x,
      ‖K (fun j => marks j + t) i α (fun j => x j + t)‖ = ‖K marks i α x‖)
    (κ : ℝ) {s : ℝ} (hs : 0 < s) (pin₀ pin : Fin n) :
    let mass := correctionRootedHistoryMass a g K κ s pin₀
    let row (z : CorrectionRetainedWord pin m) :=
      correctionRetainedWordWeight κ s z *
        ‖jetKernelOneStepAlternatingContraction a g (K z.2)
          (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖
    Summable mass →
    Summable row ∧ (∑' z, row z) ≤ ∑' u, mass u := by
  intro mass row hMass
  apply correctionAlternatingContraction_relativeMass_le_of_rootedHistories a heven g K κ hs pin
  intro j
  let e : CorrectionRootedHistories a j m ≃ CorrectionRootedHistories a pin₀ m :=
    Equiv.prodCongr (sourceRGReanchorFieldOffsets
      (sourceRetainedBlock q n j) (sourceRetainedBlock q n pin₀)) (Equiv.refl _)
  have he : correctionRootedHistoryMass a g K κ s j = mass ∘ e :=
    funext fun u => (correctionRootedHistoryMass_reanchor a g K hg hK κ s j pin₀ u).symm
  rw [he]
  exact ⟨e.summable_iff.mpr hMass, (e.tsum_eq mass).le⟩

end TiltedIsing.Impl.RG.Packet3

