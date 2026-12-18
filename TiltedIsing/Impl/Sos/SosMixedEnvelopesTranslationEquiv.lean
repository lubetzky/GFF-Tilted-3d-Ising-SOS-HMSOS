-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosDiagonalTranslationAction
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesTransport

import Mathlib.Tactic

/-! # Equivalences for diagonal translation of periodic SOS defects and histories

The action convention is `τ_K σ(c) = σ(c - (K,K,K))`. -/

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- Two defects over the same reference are equal when their configurations and quotient
supports agree; all remaining fields are certificates (Definition 3.13 [`def:two-step-history`]). -/
private theorem sosMixedAxisTorusDefect_eq_of_configuration_support_eq
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    {d e : AxisTorusDefect n Θ₁ Θ₂ i φ}
    (hconfiguration : d.configuration = e.configuration)
    (hsupport : d.support = e.support) : d = e := by
  cases d with
  | mk dc ds dp dt dl dconn =>
    cases e with
    | mk ec es ep et el econn =>
      cases hconfiguration
      cases hsupport
      rfl

/-- The inverse defect relabelling maps a translated defect directly back into the source
reference carrier. Its certificate fields are inherited from translation by `-K`; the Tetris
and support identities use the one-line inverse-shift lemmas (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosMixedTranslateAxisDefectBack {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (K : ℤ)
    (d : AxisTorusDefect n Θ₁ Θ₂ i
      (sosMixedLiftTranslateConfiguration K φ)) : AxisTorusDefect n Θ₁ Θ₂ i φ := by
  let e := sosMixedTranslateAxisDefect (-K) d
  refine ⟨e.configuration, e.support, e.periodicBubbleFree, ?_, ?_, e.connected⟩
  · calc
      tetris i e.configuration =
          sosMixedLiftTranslateConfiguration (-K)
            (sosMixedLiftTranslateConfiguration K φ) := e.tetrisImage
      _ = φ := sosMixedLiftTranslateConfiguration_inverse K φ
  · simpa only [sosMixedLiftTranslateConfiguration_inverse K φ] using e.supportLiftEq

/-- The defect action and its direct inverse are mutually inverse on the full structured defect
carrier, not merely on supports. -/
noncomputable def sosMixedTranslateAxisDefectEquiv {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (K : ℤ) :
    AxisTorusDefect n Θ₁ Θ₂ i φ ≃
      AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration K φ) where
  toFun := sosMixedTranslateAxisDefect K
  invFun := sosMixedTranslateAxisDefectBack K
  left_inv d := by
    apply sosMixedAxisTorusDefect_eq_of_configuration_support_eq
    · exact sosMixedLiftTranslateConfiguration_inverse K d.configuration
    · change sosMixedAxisSupportTranslate i (-K)
        (sosMixedAxisSupportTranslate i K d.support) = d.support
      exact sosMixedTranslateAxisDefect_support_inverse K d
  right_inv d := by
    apply sosMixedAxisTorusDefect_eq_of_configuration_support_eq
    · dsimp only [sosMixedTranslateAxisDefectBack, sosMixedTranslateAxisDefect]
      simpa [Int.neg_neg] using
        sosMixedLiftTranslateConfiguration_inverse (-K) d.configuration
    · dsimp only [sosMixedTranslateAxisDefectBack, sosMixedTranslateAxisDefect]
      have hs := sosMixedTranslateAxisDefect_support_inverse (-K) d
      change sosMixedAxisSupportTranslate i (-(-K))
        (sosMixedTranslateAxisDefect (-K) d).support = d.support at hs
      dsimp [sosMixedTranslateAxisDefect] at hs
      simpa [Int.neg_neg] using hs

/-- Translation of an unordered finite defect family, with the defect equivalence applied
memberwise. -/
noncomputable def sosMixedTranslateAxisDefectFamilyEquiv {n Θ₁ Θ₂ : ℕ+} {i : Fin 3}
    {φ : Cube → Bool} (K : ℤ) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ i φ) ≃
      Finset (AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration K φ)) :=
  Equiv.finsetCongr (sosMixedTranslateAxisDefectEquiv K)

@[simp] theorem sosMixedTranslateAxisDefectFamilyEquiv_apply {n Θ₁ Θ₂ : ℕ+}
    {i : Fin 3} {φ : Cube → Bool} (K : ℤ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) :
    sosMixedTranslateAxisDefectFamilyEquiv K D =
      sosMixedTranslateAxisDefectFamily K D := rfl

theorem sosMixedTranslateAxisDefectFamily_cast_commute {n Θ₁ Θ₂ : ℕ+}
    {i : Fin 3} {φ ψ : Cube → Bool} (K : ℤ) (e : φ = ψ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) :
    sosMixedTranslateAxisDefectFamily K
      (cast (congrArg Finset (congrArg (fun σ : Cube → Bool =>
        AxisTorusDefect n Θ₁ Θ₂ i σ) e)) D) =
    cast (congrArg Finset (congrArg (fun σ : Cube → Bool =>
      AxisTorusDefect n Θ₁ Θ₂ i σ)
      (congrArg (sosMixedLiftTranslateConfiguration K) e)))
      (sosMixedTranslateAxisDefectFamily K D) := by
  cases e
  rfl

/-- Transport a history to an equal reference surface, retaining its supplied monotonicity
certificate (Definition 3.13 [`def:two-step-history`]). -/
noncomputable def sosMixedHistoryTransportReference {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (e : ψ = φ) (H : twoStepHistory n Θ₁ Θ₂ ψ hψ) :
    twoStepHistory n Θ₁ Θ₂ φ hφ := by
  simpa only [e] using H

theorem sosMixedLiftTranslateReference_val {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) :
    (sosMixedLiftTranslateReference K φ).1 =
      sosMixedLiftTranslateConfiguration K φ.1 := by
  simp [sosMixedLiftTranslateReference]

/-- Reference transport preserves the intermediate configuration. -/
theorem sosMixedHistoryTransportReference_intermediate {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (e : ψ = φ) (H : twoStepHistory n Θ₁ Θ₂ ψ hψ) :
    (sosMixedHistoryTransportReference (hφ := hφ) (hψ := hψ) e H).intermediate =
      H.intermediate := by
  cases e
  rfl

/-- Reference transport also preserves the final configuration. -/
theorem sosMixedHistoryTransportReference_finalSurface {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (e : ψ = φ) (H : twoStepHistory n Θ₁ Θ₂ ψ hψ) :
    (sosMixedHistoryTransportReference (hφ := hφ) (hψ := hψ) e H).finalSurface =
      H.finalSurface := by
  cases e
  rfl

/-- Transport changes the outer defect carrier only by the induced reference cast. -/
theorem sosMixedHistoryTransportReference_outerDefects {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (e : ψ = φ) (hconfig : ψ.1 = φ.1)
    (H : twoStepHistory n Θ₁ Θ₂ ψ hψ) :
    (sosMixedHistoryTransportReference (hφ := hφ) (hψ := hψ) e H).outerDefects =
      cast (congrArg (fun σ : Cube → Bool =>
        Finset (AxisTorusDefect n Θ₁ Θ₂ 0 σ)) hconfig)
        H.outerDefects := by
  cases e
  rfl

theorem sosMixedHistoryTransportReference_innerDefects_heq {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (e : ψ = φ) (H : twoStepHistory n Θ₁ Θ₂ ψ hψ) :
    HEq (sosMixedHistoryTransportReference (hφ := hφ) (hψ := hψ) e H).innerDefects
      H.innerDefects := by
  cases e
  rfl

theorem sosMixedHistoryTransportReference_innerDefects_cast {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (e : ψ = φ) (H : twoStepHistory n Θ₁ Θ₂ ψ hψ) :
    cast (congrArg Finset (congrArg (fun σ : Cube → Bool =>
      AxisTorusDefect n Θ₁ Θ₂ 1 σ)
      (sosMixedHistoryTransportReference_intermediate e H)))
      (sosMixedHistoryTransportReference (hφ := hφ) (hψ := hψ) e H).innerDefects =
      H.innerDefects := by
  cases e
  rfl

universe u

private theorem sosMixedAxisTorusDefect_cast_configuration {n Θ₁ Θ₂ : ℕ+}
    {i : Fin 3} {φ ψ : Cube → Bool} (e : φ = ψ)
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (cast (congrArg (fun σ : Cube → Bool =>
      AxisTorusDefect n Θ₁ Θ₂ i σ) e) d).configuration = d.configuration := by
  cases e
  rfl

private theorem sosMixedAxisTorusDefect_cast_support {n Θ₁ Θ₂ : ℕ+}
    {i : Fin 3} {φ ψ : Cube → Bool} (e : φ = ψ)
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    (cast (congrArg (fun σ : Cube → Bool =>
      AxisTorusDefect n Θ₁ Θ₂ i σ) e) d).support = d.support := by
  cases e
  rfl

private theorem sosMixedFinsetCast_eq_finsetCongr {α β : Type u}
    (e : α = β) (s : Finset α) :
    cast (congrArg Finset e) s = Equiv.finsetCongr (Equiv.cast e) s := by
  cases e
  simp [Equiv.finsetCongr]

/-- The translated finite defect family returns to its original fiber after the canonical
configuration cast. -/
theorem sosMixedTranslateAxisDefectFamily_cast_roundtrip {n Θ₁ Θ₂ : ℕ+}
    {i : Fin 3} {φ : Cube → Bool} (K : ℤ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) :
    cast (congrArg Finset (congrArg (fun σ : Cube → Bool =>
      AxisTorusDefect n Θ₁ Θ₂ i σ)
      (sosMixedLiftTranslateConfiguration_inverse K φ)))
      (sosMixedTranslateAxisDefectFamily (-K)
        (sosMixedTranslateAxisDefectFamily K D)) = D := by
  classical
  let hconfig := sosMixedLiftTranslateConfiguration_inverse K φ
  let htype := congrArg (fun σ : Cube → Bool =>
    AxisTorusDefect n Θ₁ Θ₂ i σ) hconfig
  rw [sosMixedFinsetCast_eq_finsetCongr]
  let e₁ : AxisTorusDefect n Θ₁ Θ₂ i φ ≃
      AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration K φ) :=
    sosMixedTranslateAxisDefectEquiv (φ := φ) K
  let e₂ : AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration K φ) ≃
      AxisTorusDefect n Θ₁ Θ₂ i
        (sosMixedLiftTranslateConfiguration (-K)
          (sosMixedLiftTranslateConfiguration K φ)) :=
    sosMixedTranslateAxisDefectEquiv
      (φ := sosMixedLiftTranslateConfiguration K φ) (-K)
  have he : (e₁.trans e₂).trans (Equiv.cast htype) = Equiv.refl _ := by
    ext d
    apply sosMixedAxisTorusDefect_eq_of_configuration_support_eq
    · change (cast htype (sosMixedTranslateAxisDefect (-K)
        (sosMixedTranslateAxisDefect K d))).configuration = d.configuration
      rw [sosMixedAxisTorusDefect_cast_configuration hconfig]
      exact sosMixedLiftTranslateConfiguration_inverse K d.configuration
    · change (cast htype (sosMixedTranslateAxisDefect (-K)
        (sosMixedTranslateAxisDefect K d))).support = d.support
      rw [sosMixedAxisTorusDefect_cast_support hconfig]
      change sosMixedAxisSupportTranslate i (-K)
        (sosMixedAxisSupportTranslate i K d.support) = d.support
      exact sosMixedTranslateAxisDefect_support_inverse K d
  change Equiv.finsetCongr (Equiv.cast htype)
      (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ D)) = D
  calc
    Equiv.finsetCongr (Equiv.cast htype)
        (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ D)) =
      Equiv.finsetCongr ((e₁.trans e₂).trans (Equiv.cast htype)) D := by
        calc
          Equiv.finsetCongr (Equiv.cast htype)
              (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ D)) =
            Equiv.finsetCongr (Equiv.cast htype)
              (Equiv.finsetCongr (e₁.trans e₂) D) := by
                simp [Equiv.finsetCongr, Finset.map_map]
          _ = Equiv.finsetCongr ((e₁.trans e₂).trans (Equiv.cast htype)) D := by
                simp [Equiv.finsetCongr, Finset.map_map]
    _ = Equiv.finsetCongr (Equiv.refl _) D := by rw [he]
    _ = D := by simp [Equiv.finsetCongr]

/-- The reverse order of the defect-family round trip, used when translating a history back
from the translated reference. -/
theorem sosMixedTranslateAxisDefectFamily_cast_roundtrip_reverse {n Θ₁ Θ₂ : ℕ+}
    {i : Fin 3} {φ : Cube → Bool} (K : ℤ)
    (hconfig : sosMixedLiftTranslateConfiguration K
      (sosMixedLiftTranslateConfiguration (-K) φ) = φ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i φ)) :
    cast (congrArg Finset (congrArg (fun σ : Cube → Bool =>
      AxisTorusDefect n Θ₁ Θ₂ i σ) hconfig))
      (sosMixedTranslateAxisDefectFamily K
        (sosMixedTranslateAxisDefectFamily (-K) D)) = D := by
  classical
  let htype := congrArg (fun σ : Cube → Bool =>
    AxisTorusDefect n Θ₁ Θ₂ i σ) hconfig
  rw [sosMixedFinsetCast_eq_finsetCongr]
  let e₁ : AxisTorusDefect n Θ₁ Θ₂ i φ ≃
      AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration (-K) φ) :=
    sosMixedTranslateAxisDefectEquiv (φ := φ) (-K)
  let e₂ : AxisTorusDefect n Θ₁ Θ₂ i (sosMixedLiftTranslateConfiguration (-K) φ) ≃
      AxisTorusDefect n Θ₁ Θ₂ i
        (sosMixedLiftTranslateConfiguration K
          (sosMixedLiftTranslateConfiguration (-K) φ)) :=
    sosMixedTranslateAxisDefectEquiv
      (φ := sosMixedLiftTranslateConfiguration (-K) φ) K
  have he : (e₁.trans e₂).trans (Equiv.cast htype) = Equiv.refl _ := by
    ext d
    apply sosMixedAxisTorusDefect_eq_of_configuration_support_eq
    · change (cast htype (sosMixedTranslateAxisDefect K
        (sosMixedTranslateAxisDefect (-K) d))).configuration = d.configuration
      rw [sosMixedAxisTorusDefect_cast_configuration hconfig]
      change sosMixedLiftTranslateConfiguration K
        (sosMixedLiftTranslateConfiguration (-K) d.configuration) = d.configuration
      simpa [Int.neg_neg] using
        sosMixedLiftTranslateConfiguration_inverse (-K) d.configuration
    · change (cast htype (sosMixedTranslateAxisDefect K
        (sosMixedTranslateAxisDefect (-K) d))).support = d.support
      rw [sosMixedAxisTorusDefect_cast_support hconfig]
      change sosMixedAxisSupportTranslate i K
        (sosMixedAxisSupportTranslate i (-K) d.support) = d.support
      simpa [sosMixedTranslateAxisDefect, Int.neg_neg] using
        sosMixedTranslateAxisDefect_support_inverse (-K) d
  change Equiv.finsetCongr (Equiv.cast htype)
      (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ D)) = D
  calc
    Equiv.finsetCongr (Equiv.cast htype)
        (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ D)) =
      Equiv.finsetCongr ((e₁.trans e₂).trans (Equiv.cast htype)) D := by
        calc
          Equiv.finsetCongr (Equiv.cast htype)
              (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ D)) =
            Equiv.finsetCongr (Equiv.cast htype)
              (Equiv.finsetCongr (e₁.trans e₂) D) := by
                simp [Equiv.finsetCongr, Finset.map_map]
          _ = Equiv.finsetCongr ((e₁.trans e₂).trans (Equiv.cast htype)) D := by
                simp [Equiv.finsetCongr, Finset.map_map]
    _ = Equiv.finsetCongr (Equiv.refl _) D := by rw [he]
    _ = D := by simp [Equiv.finsetCongr]

/-- The inverse history map translates by `-K` and transports the dependent reference carrier
along the proved inverse identity. -/
noncomputable def sosMixedTranslateHistoryBack {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂
      (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ)) :
    twoStepHistory n Θ₁ Θ₂ φ hφ := by
  have href := sosMixedLiftTranslateReference_inverse K φ
  exact sosMixedHistoryTransportReference href (sosMixedTranslateHistory (-K) h)

theorem sosMixedTranslateHistoryBack_forward_intermediate {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosMixedTranslateHistoryBack K φ hφ (sosMixedTranslateHistory K h)).intermediate =
      h.intermediate := by
  let H := sosMixedTranslateHistory (-K) (sosMixedTranslateHistory K h)
  have href := sosMixedLiftTranslateReference_inverse K φ
  change (sosMixedHistoryTransportReference (hφ := hφ)
    (hψ := sosMixedLiftTranslate_monotone (-K)
      (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ)) href H).intermediate = h.intermediate
  rw [sosMixedHistoryTransportReference_intermediate href H]
  exact sosMixedLiftTranslateConfiguration_inverse K h.intermediate

theorem sosMixedTranslateHistoryBack_forward_finalSurface {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosMixedTranslateHistoryBack K φ hφ (sosMixedTranslateHistory K h)).finalSurface =
      h.finalSurface := by
  let H := sosMixedTranslateHistory (-K) (sosMixedTranslateHistory K h)
  have href := sosMixedLiftTranslateReference_inverse K φ
  change (sosMixedHistoryTransportReference (hφ := hφ)
    (hψ := sosMixedLiftTranslate_monotone (-K)
      (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ)) href H).finalSurface = h.finalSurface
  rw [sosMixedHistoryTransportReference_finalSurface href H]
  exact sosMixedLiftTranslateConfiguration_inverse K h.finalSurface

theorem sosMixedTranslateHistoryBack_forward_innerDefects {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    HEq (sosMixedTranslateHistoryBack K φ hφ (sosMixedTranslateHistory K h)).innerDefects
      h.innerDefects := by
  let H := sosMixedTranslateHistory (-K) (sosMixedTranslateHistory K h)
  have href := sosMixedLiftTranslateReference_inverse K φ
  have hψ := sosMixedLiftTranslate_monotone (-K)
    (sosMixedLiftTranslateReference K φ)
    (sosMixedLiftTranslate_monotone K φ hφ)
  have htransport := sosMixedHistoryTransportReference_innerDefects_heq
    (hφ := hφ) (hψ := hψ) href H
  have hconfig := sosMixedLiftTranslateConfiguration_inverse K h.intermediate
  have hround := sosMixedTranslateAxisDefectFamily_cast_roundtrip K h.innerDefects
  have hround' : h.innerDefects =
      cast (congrArg Finset (congrArg (fun σ : Cube → Bool =>
        AxisTorusDefect n Θ₁ Θ₂ 1 σ) hconfig))
        (sosMixedTranslateAxisDefectFamily (-K)
          (sosMixedTranslateAxisDefectFamily K h.innerDefects)) := hround.symm
  have hheq := eq_cast_iff_heq.mp hround'
  change HEq
    (sosMixedHistoryTransportReference (hφ := hφ)
      (hψ := hψ) href H).innerDefects
    h.innerDefects
  exact htransport.trans hheq.symm

theorem sosMixedTranslateHistoryBack_forward_outerDefects {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosMixedTranslateHistoryBack K φ hφ (sosMixedTranslateHistory K h)).outerDefects =
      h.outerDefects := by
  classical
  let href := sosMixedLiftTranslateReference_inverse K φ
  let hconfig := sosMixedLiftTranslateConfiguration_inverse K φ.1
  have hconfigSurface :
      (sosMixedLiftTranslateReference (-K)
        (sosMixedLiftTranslateReference K φ)).1 = φ.1 := congrArg Subtype.val href
  change sosMixedLiftTranslateConfiguration (-K)
      (sosMixedLiftTranslateConfiguration K φ.1) = φ.1 at hconfigSurface
  let htype := congrArg (fun σ : Cube → Bool =>
    AxisTorusDefect n Θ₁ Θ₂ 0 σ) hconfig
  change (sosMixedHistoryTransportReference (hφ := hφ)
    (hψ := sosMixedLiftTranslate_monotone (-K)
      (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ))
    href
    (sosMixedTranslateHistory (-K) (sosMixedTranslateHistory K h))).outerDefects = _
  rw [sosMixedHistoryTransportReference_outerDefects href hconfigSurface]
  dsimp only [sosMixedTranslateHistory]
  change cast (congrArg Finset htype)
      (sosMixedTranslateAxisDefectFamily (-K)
        (sosMixedTranslateAxisDefectFamily K h.outerDefects)) = h.outerDefects
  rw [sosMixedFinsetCast_eq_finsetCongr]
  let e₁ : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1 ≃
      AxisTorusDefect n Θ₁ Θ₂ 0 (sosMixedLiftTranslateConfiguration K φ.1) :=
    sosMixedTranslateAxisDefectEquiv (φ := φ.1) K
  let e₂ : AxisTorusDefect n Θ₁ Θ₂ 0 (sosMixedLiftTranslateConfiguration K φ.1) ≃
      AxisTorusDefect n Θ₁ Θ₂ 0
        (sosMixedLiftTranslateConfiguration (-K)
          (sosMixedLiftTranslateConfiguration K φ.1)) :=
    sosMixedTranslateAxisDefectEquiv
      (φ := sosMixedLiftTranslateConfiguration K φ.1) (-K)
  have he : (e₁.trans e₂).trans (Equiv.cast htype) = Equiv.refl _ := by
    ext d
    apply sosMixedAxisTorusDefect_eq_of_configuration_support_eq
    · change (cast htype (sosMixedTranslateAxisDefect (-K)
        (sosMixedTranslateAxisDefect K d))).configuration = d.configuration
      rw [sosMixedAxisTorusDefect_cast_configuration hconfig]
      exact sosMixedLiftTranslateConfiguration_inverse K d.configuration
    · change (cast htype (sosMixedTranslateAxisDefect (-K)
        (sosMixedTranslateAxisDefect K d))).support = d.support
      rw [sosMixedAxisTorusDefect_cast_support hconfig]
      change sosMixedAxisSupportTranslate 0 (-K)
        (sosMixedAxisSupportTranslate 0 K d.support) = d.support
      exact sosMixedTranslateAxisDefect_support_inverse K d
  change Equiv.finsetCongr (Equiv.cast htype)
      (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ h.outerDefects)) = h.outerDefects
  calc
    Equiv.finsetCongr (Equiv.cast htype)
        (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ h.outerDefects)) =
      Equiv.finsetCongr ((e₁.trans e₂).trans (Equiv.cast htype)) h.outerDefects := by
        calc
          Equiv.finsetCongr (Equiv.cast htype)
              (Equiv.finsetCongr e₂ (Equiv.finsetCongr e₁ h.outerDefects)) =
            Equiv.finsetCongr (Equiv.cast htype)
              (Equiv.finsetCongr (e₁.trans e₂) h.outerDefects) :=
                by simp [Equiv.finsetCongr, Finset.map_map]
          _ = Equiv.finsetCongr ((e₁.trans e₂).trans (Equiv.cast htype))
              h.outerDefects := by simp [Equiv.finsetCongr, Finset.map_map]
    _ = Equiv.finsetCongr (Equiv.refl _) h.outerDefects := by rw [he]
    _ = h.outerDefects := by simp [Equiv.finsetCongr]

theorem sosMixedTranslateHistoryBack_forward {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosMixedTranslateHistoryBack K φ hφ (sosMixedTranslateHistory K h) = h := by
  apply twoStepHistory_eq_of_data_eq
  · exact sosMixedTranslateHistoryBack_forward_outerDefects K φ hφ h
  · exact sosMixedTranslateHistoryBack_forward_intermediate K φ hφ h
  · exact sosMixedTranslateHistoryBack_forward_innerDefects K φ hφ h
  · exact sosMixedTranslateHistoryBack_forward_finalSurface K φ hφ h

theorem sosMixedTranslateHistory_referenceTransport_natural {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (K : ℤ) (e : ψ = φ) (H : twoStepHistory n Θ₁ Θ₂ ψ hψ) :
    HEq
      (sosMixedTranslateHistory K
        (sosMixedHistoryTransportReference (hφ := hφ) (hψ := hψ) e H))
      (sosMixedHistoryTransportReference
        (hφ := sosMixedLiftTranslate_monotone K φ hφ)
        (hψ := sosMixedLiftTranslate_monotone K ψ hψ)
        (congrArg (sosMixedLiftTranslateReference K) e)
        (sosMixedTranslateHistory K H)) := by
  cases e
  rfl

theorem sosMixedTranslateHistory_heq_of_amount_eq {n Θ₁ Θ₂ : ℕ+}
    {K L : ℤ} (e : K = L) {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (H : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    HEq (sosMixedTranslateHistory K H) (sosMixedTranslateHistory L H) := by
  cases e
  rfl

theorem sosMixedHistoryTransportReference_trans {n Θ₁ Θ₂ : ℕ+}
    {α β γ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hα : IsMonotoneSurface α.1} {hβ : IsMonotoneSurface β.1}
    {hγ : IsMonotoneSurface γ.1}
    (e₁ : α = β) (e₂ : β = γ) (H : twoStepHistory n Θ₁ Θ₂ α hα) :
    sosMixedHistoryTransportReference (hφ := hγ) (hψ := hβ) e₂
      (sosMixedHistoryTransportReference (hφ := hβ) (hψ := hα) e₁ H) =
    sosMixedHistoryTransportReference (hφ := hγ) (hψ := hα) (e₁.trans e₂) H := by
  cases e₁
  cases e₂
  rfl

theorem sosMixedTranslateHistory_transport_amount_eq {n Θ₁ Θ₂ : ℕ+}
    {K L : ℤ} (e : K = L)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (H : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosMixedHistoryTransportReference
      (hφ := sosMixedLiftTranslate_monotone L φ hφ)
      (hψ := sosMixedLiftTranslate_monotone K φ hφ)
      (congrArg (fun J : ℤ => sosMixedLiftTranslateReference J φ) e)
      (sosMixedTranslateHistory K H) = sosMixedTranslateHistory L H := by
  cases e
  rfl

/-! The forward history map, inverse relabelling, one-sided round trip, and naturality under
reference transport are separated so the dependent reference equalities remain explicit.
See the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]. -/

/-- Translation of histories is an equivalence between the source and translated-reference
history carriers (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosMixedTranslateHistoryEquiv {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    twoStepHistory n Θ₁ Θ₂ φ hφ ≃
      twoStepHistory n Θ₁ Θ₂ (sosMixedLiftTranslateReference K φ)
        (sosMixedLiftTranslate_monotone K φ hφ) where
  toFun := sosMixedTranslateHistory K
  invFun := sosMixedTranslateHistoryBack K φ hφ
  left_inv h := sosMixedTranslateHistoryBack_forward K φ hφ h
  right_inv h := by
    let ψ := sosMixedLiftTranslateReference K φ
    let hψ := sosMixedLiftTranslate_monotone K φ hφ
    let href := sosMixedLiftTranslateReference_inverse K φ
    let H := sosMixedTranslateHistory (-K) h
    let hψ₀ := sosMixedLiftTranslate_monotone (-K) ψ hψ
    have hnat := sosMixedTranslateHistory_referenceTransport_natural
      (hφ := hφ) (hψ := hψ₀) K href H
    have hneg : -(-K) = K := Int.neg_neg K
    let e₁ := congrArg (fun J : ℤ => sosMixedLiftTranslateReference J
      (sosMixedLiftTranslateReference (-K) ψ)) hneg
    let e₂ := congrArg (sosMixedLiftTranslateReference K) href
    have hamount := sosMixedTranslateHistory_transport_amount_eq hneg H
    have href' : sosMixedLiftTranslateReference (-(-K))
        (sosMixedLiftTranslateReference (-K) ψ) = ψ :=
      sosMixedLiftTranslateReference_inverse (-K) ψ
    have hrhs :
        sosMixedHistoryTransportReference (hφ := hψ) (hψ :=
          sosMixedLiftTranslate_monotone K
            (sosMixedLiftTranslateReference (-K) ψ) hψ₀)
          e₂ (sosMixedTranslateHistory K H) =
        sosMixedTranslateHistoryBack (-K) ψ hψ H := by
      dsimp [sosMixedTranslateHistoryBack]
      calc
        _ = sosMixedHistoryTransportReference (hφ := hψ)
            (hψ := sosMixedLiftTranslate_monotone K
              (sosMixedLiftTranslateReference (-K) ψ) hψ₀)
            e₂ (sosMixedHistoryTransportReference
              (hφ := sosMixedLiftTranslate_monotone K
                (sosMixedLiftTranslateReference (-K) ψ) hψ₀)
              (hψ := sosMixedLiftTranslate_monotone (-(-K))
                (sosMixedLiftTranslateReference (-K) ψ) hψ₀)
              e₁ (sosMixedTranslateHistory (-(-K)) H)) := by
                rw [← hamount]
        _ = sosMixedHistoryTransportReference (hφ := hψ) (hψ :=
            sosMixedLiftTranslate_monotone (-(-K))
              (sosMixedLiftTranslateReference (-K) ψ) hψ₀)
            (e₁.trans e₂) (sosMixedTranslateHistory (-(-K)) H) :=
              sosMixedHistoryTransportReference_trans e₁ e₂
                (sosMixedTranslateHistory (-(-K)) H)
        _ = sosMixedTranslateHistoryBack (-K) ψ hψ H := by
              dsimp [sosMixedTranslateHistoryBack]
    exact (eq_of_heq hnat).trans
      (hrhs.trans (sosMixedTranslateHistoryBack_forward (-K) ψ hψ h))

noncomputable def sosMixedTranslateHistoryOuterDefectEquiv {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Interface.HistoryOuterDefect h ≃
      Interface.HistoryOuterDefect (sosMixedTranslateHistory K h) := by
  let f (d : Interface.HistoryOuterDefect h) :
      Interface.HistoryOuterDefect (sosMixedTranslateHistory K h) := by
    refine ⟨sosMixedTranslateAxisDefect K d.1, ?_⟩
    change sosMixedTranslateAxisDefect K d.1 ∈
      sosMixedTranslateAxisDefectFamily K h.outerDefects
    exact Finset.mem_map.mpr ⟨d.1, d.2, rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    exact sosMixedTranslateAxisDefect_injective K (congrArg Subtype.val hab)
  · intro b
    have hb := b.property
    change b.1 ∈ sosMixedTranslateAxisDefectFamily K h.outerDefects at hb
    rcases Finset.mem_map.mp hb with ⟨a, ha, hab⟩
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

noncomputable def sosMixedTranslateHistoryInnerDefectEquiv {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Interface.HistoryInnerDefect h ≃
      Interface.HistoryInnerDefect (sosMixedTranslateHistory K h) := by
  let f (d : Interface.HistoryInnerDefect h) :
      Interface.HistoryInnerDefect (sosMixedTranslateHistory K h) := by
    refine ⟨sosMixedTranslateAxisDefect K d.1, ?_⟩
    change sosMixedTranslateAxisDefect K d.1 ∈
      sosMixedTranslateAxisDefectFamily K h.innerDefects
    exact Finset.mem_map.mpr ⟨d.1, d.2, rfl⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    exact sosMixedTranslateAxisDefect_injective K (congrArg Subtype.val hab)
  · intro b
    have hb := b.property
    change b.1 ∈ sosMixedTranslateAxisDefectFamily K h.innerDefects at hb
    rcases Finset.mem_map.mp hb with ⟨a, ha, hab⟩
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩

noncomputable def sosMixedTranslateHistoryDefectEquiv {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (K : ℤ) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Interface.HistoryDefect h ≃
      Interface.HistoryDefect (sosMixedTranslateHistory K h) :=
  Equiv.sumCongr (sosMixedTranslateHistoryOuterDefectEquiv K h)
    (sosMixedTranslateHistoryInnerDefectEquiv K h)

def sosMixedTranslateOrientedFaceEquiv (K : ℤ) :
    Interface.OrientedReferenceFace ≃ Interface.OrientedReferenceFace where
  toFun := sosMixedTranslateOrientedFace K
  invFun := sosMixedTranslateOrientedFace (-K)
  left_inv q := by
    rcases q with ⟨⟨c, i⟩, b⟩
    simp only [sosMixedTranslateOrientedFace]
    congr 1
    ext <;> simp [sosMixedLiftTranslation, Prod.add_def] <;> abel
  right_inv q := by
    rcases q with ⟨⟨c, i⟩, b⟩
    simp only [sosMixedTranslateOrientedFace]
    congr 1
    ext <;> simp [sosMixedLiftTranslation, Prod.add_def] <;> abel

/-- The physical two-square neighborhood commutes with a common plane translation.
The distance is the square `*` distance, so translating both endpoints leaves the
sup-distance unchanged (§2.2 [`sec:enumeration`]). -/
theorem sosMixedTranslateNbhd2 (i : Fin 3) (K : ℤ) (D : Set Square) :
    nbhd2 (sosMixedPlaneSupportTranslate i K D) =
      sosMixedPlaneSupportTranslate i K (nbhd2 D) := by
  classical
  let v := sosMixedAxisPlaneShift i K
  have hd (x y : Square) : sqStarDist (x + v) (y + v) = sqStarDist x y := by
    rw [sqStarDist_eq_supDist, sqStarDist_eq_supDist]
    simp [Prod.add_def, v]
  have hdist (x : Square) :
      sqStarDistToSet (x + v) (sosMixedPlaneSupportTranslate i K D) =
        sqStarDistToSet x D := by
    unfold sqStarDistToSet
    congr 1
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨z, hz, rfl⟩
      refine ⟨z, hz, ?_⟩
      change (sqStarDist x z : WithTop ℕ) = _
      exact congrArg (fun m : ℕ => (m : WithTop ℕ)) (hd x z).symm
    · rintro ⟨y, hy, hr⟩
      refine ⟨y + v, ⟨y, hy, rfl⟩, ?_⟩
      change (sqStarDist (x + v) (y + v) : WithTop ℕ) = _
      rw [hd x y]
      exact hr
  ext x
  change sqStarDistToSet x (sosMixedPlaneSupportTranslate i K D) ≤ 2 ↔
    x ∈ sosMixedPlaneSupportTranslate i K (nbhd2 D)
  rw [mem_sosMixedPlaneSupportTranslate_iff]
  have hcancel : (x - v) + v = x := by
    ext <;> simp [v, sosMixedAxisPlaneShift, Prod.add_def, Prod.sub_def,
      sub_eq_add_neg] <;> ring
  have hleft : sqStarDistToSet x (sosMixedPlaneSupportTranslate i K D) =
      sqStarDistToSet (x - v) D := by
    calc
      sqStarDistToSet x (sosMixedPlaneSupportTranslate i K D) =
          sqStarDistToSet ((x - v) + v) (sosMixedPlaneSupportTranslate i K D) :=
        congrArg (fun z => sqStarDistToSet z
          (sosMixedPlaneSupportTranslate i K D)) hcancel.symm
      _ = sqStarDistToSet (x - v) D := hdist (x - v)
  rw [hleft]
  rfl

/-- Reference-face footprints commute with the diagonal action when their physical column
window is translated with the support. -/
theorem sosMixedTranslateAxisReferenceFootprint (i : Fin 3) (K : ℤ)
    (σ : Cube → Bool) (N : Set Square) :
    sosMixedTranslateOrientedFace K ''
        (Interface.axisReferenceFootprint i σ N) =
      Interface.axisReferenceFootprint i
        (sosMixedLiftTranslateConfiguration K σ)
        (sosMixedPlaneSupportTranslate i K N) := by
  classical
  let τ := sosMixedTranslateOrientedFaceEquiv K
  let v := sosMixedAxisPlaneShift i K
  have hbase (c : Cube) :
      axisPlanePoint i (c + sosMixedLiftTranslation K) =
        axisPlanePoint i c + v := axisPlanePoint_add_diagonal i K c
  have hend (c : Cube) (j : Fin 3) :
      axisPlanePoint i (c + TiltedIsing.unitVec j + sosMixedLiftTranslation K) =
        axisPlanePoint i (c + TiltedIsing.unitVec j) + v :=
    axisPlanePoint_add_diagonal i K (c + TiltedIsing.unitVec j)
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases r with ⟨⟨c, j⟩, b⟩
    rcases hr with ⟨hface, hlow, hhigh⟩
    change axisPlanePoint i c ∈ N at hlow
    change axisPlanePoint i (c + TiltedIsing.unitVec j) ∈ N at hhigh
    refine ⟨?_, ?_, ?_⟩
    · rw [← sosMixedLiftTranslate_orientedReferenceFaces K σ]
      exact ⟨((c, j), b), hface, rfl⟩
    · change axisPlanePoint i (c + sosMixedLiftTranslation K) ∈
        sosMixedPlaneSupportTranslate i K N
      rw [hbase]
      change ∃ z, z ∈ N ∧ z + sosMixedAxisPlaneShift i K =
        axisPlanePoint i c + v
      exact ⟨axisPlanePoint i c, hlow, rfl⟩
    · change axisPlanePoint i
        (c + sosMixedLiftTranslation K + TiltedIsing.unitVec j) ∈
          sosMixedPlaneSupportTranslate i K N
      have hcoord : c + sosMixedLiftTranslation K + TiltedIsing.unitVec j =
          c + TiltedIsing.unitVec j + sosMixedLiftTranslation K := by abel
      rw [hcoord, hend]
      change ∃ z, z ∈ N ∧ z + sosMixedAxisPlaneShift i K =
        axisPlanePoint i (c + TiltedIsing.unitVec j) + v
      exact ⟨axisPlanePoint i (c + TiltedIsing.unitVec j), hhigh, rfl⟩
  · intro hq
    rcases q with ⟨⟨c, j⟩, b⟩
    change ((c, j), b) ∈
        Interface.orientedReferenceFaces (sosMixedLiftTranslateConfiguration K σ) ∧
      axisPlanePoint i c ∈ sosMixedPlaneSupportTranslate i K N ∧
      axisPlanePoint i (c + TiltedIsing.unitVec j) ∈
        sosMixedPlaneSupportTranslate i K N at hq
    let r : Interface.OrientedReferenceFace :=
      sosMixedTranslateOrientedFace (-K) ((c, j), b)
    have hround : sosMixedTranslateOrientedFace K r = ((c, j), b) :=
      τ.right_inv ((c, j), b)
    have hfaces := sosMixedLiftTranslate_orientedReferenceFaces K σ
    have hface : r ∈ Interface.orientedReferenceFaces σ := by
      have hm : ((c, j), b) ∈
          sosMixedTranslateOrientedFace K '' Interface.orientedReferenceFaces σ := by
        rw [hfaces]
        exact hq.1
      rcases hm with ⟨s, hs, heq⟩
      have hsr : s = r := τ.injective (heq.trans hround.symm)
      exact hsr ▸ hs
    have hshift : sosMixedAxisPlaneShift i (-K) = -v := by
      ext <;> simp [sosMixedAxisPlaneShift, v]
    have hbase' : axisPlanePoint i (c + sosMixedLiftTranslation (-K)) =
        axisPlanePoint i c - v := by
      rw [axisPlanePoint_add_diagonal, hshift]
      simp [sub_eq_add_neg]
    have hend' : axisPlanePoint i
        (c + TiltedIsing.unitVec j + sosMixedLiftTranslation (-K)) =
          axisPlanePoint i (c + TiltedIsing.unitVec j) - v := by
      rw [axisPlanePoint_add_diagonal, hshift]
      simp [sub_eq_add_neg]
    have hlow : axisPlanePoint i (r.1.1) ∈ N := by
      dsimp [r, sosMixedTranslateOrientedFace]
      rw [hbase']
      exact (mem_sosMixedPlaneSupportTranslate_iff i K N _).1 hq.2.1
    have hhigh : axisPlanePoint i
        (r.1.1 + TiltedIsing.unitVec r.1.2) ∈ N := by
      dsimp [r, sosMixedTranslateOrientedFace]
      have hcoord : c + sosMixedLiftTranslation (-K) + TiltedIsing.unitVec j =
          c + TiltedIsing.unitVec j + sosMixedLiftTranslation (-K) := by abel
      rw [hcoord]
      rw [hend']
      exact (mem_sosMixedPlaneSupportTranslate_iff i K N _).1 hq.2.2
    exact ⟨r, ⟨hface, hlow, hhigh⟩, hround⟩

/-- Outer assigned footprints are translated exactly by the face equivalence. -/
theorem sosMixedTranslateHistoryOuterFootprint_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (a : Interface.HistoryOuterDefect h) :
    sosMixedTranslateOrientedFace K '' Interface.historyOuterFootprint h a =
      Interface.historyOuterFootprint (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryOuterDefectEquiv K h a) := by
  change sosMixedTranslateOrientedFace K ''
      Interface.axisReferenceFootprint 0 φ.1
        (nbhd2 (axisSupportLift 0 a.1.support)) =
    Interface.axisReferenceFootprint 0 (sosMixedLiftTranslateConfiguration K φ.1)
      (nbhd2 (axisSupportLift 0
        (sosMixedAxisSupportTranslate 0 K a.1.support)))
  rw [sosMixedTranslateAxisReferenceFootprint, axisSupportLift_translate,
    sosMixedTranslateNbhd2]

/-- Inner assigned footprints are translated exactly by the face equivalence. -/
theorem sosMixedTranslateHistoryInnerFootprint_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : Interface.HistoryInnerDefect h) :
    sosMixedTranslateOrientedFace K '' Interface.historyInnerFootprint h g =
      Interface.historyInnerFootprint (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryInnerDefectEquiv K h g) := by
  change sosMixedTranslateOrientedFace K ''
      Interface.axisReferenceFootprint 1 h.intermediate
        (nbhd2 (axisSupportLift 1 g.1.support)) =
    Interface.axisReferenceFootprint 1
      (sosMixedLiftTranslateConfiguration K h.intermediate)
      (nbhd2 (axisSupportLift 1
        (sosMixedAxisSupportTranslate 1 K g.1.support)))
  rw [sosMixedTranslateAxisReferenceFootprint, axisSupportLift_translate,
    sosMixedTranslateNbhd2]

/-- Added oriented faces of a defect move with the defect and the reference. -/
theorem sosMixedTranslateAxisDefectAddedFaces
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (K : ℤ) (d : AxisTorusDefect n Θ₁ Θ₂ i φ) :
    sosMixedTranslateOrientedFace K '' Interface.axisDefectAddedFaces d =
      Interface.axisDefectAddedFaces (sosMixedTranslateAxisDefect K d) := by
  change sosMixedTranslateOrientedFaceEquiv K ''
      Interface.axisDefectAddedFaces d =
    Interface.axisDefectAddedFaces (sosMixedTranslateAxisDefect K d)
  rw [Interface.axisDefectAddedFaces,
    Set.image_sdiff (sosMixedTranslateOrientedFaceEquiv K).injective]
  change (sosMixedTranslateOrientedFace K ''
      Interface.orientedReferenceFaces d.configuration) \
      (sosMixedTranslateOrientedFace K '' Interface.orientedReferenceFaces φ) =
    Interface.orientedReferenceFaces (sosMixedLiftTranslateConfiguration K d.configuration) \
      Interface.orientedReferenceFaces (sosMixedLiftTranslateConfiguration K φ)
  rw [sosMixedLiftTranslate_orientedReferenceFaces K d.configuration,
    sosMixedLiftTranslate_orientedReferenceFaces K φ]

/-- A quotient stack slot is exactly the projection of a square in the radius-two neighborhood
of the lifted support. The nonempty support condition is part of the actual history data. -/
private theorem sosStackCoverSlots_mem_iff_nbhd2
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ i φ) (hne : d.support.Nonempty)
    (q : AxisSquareTorus n Θ₁ Θ₂ i) :
    q ∈ axisDefectStackCoverSlots d ↔
      ∃ x ∈ nbhd2 (axisSupportLift i d.support),
        (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) = q := by
  classical
  constructor
  · intro hq
    unfold axisDefectStackCoverSlots at hq
    simp only [Finset.mem_biUnion, Finset.mem_image] at hq
    obtain ⟨v, hv, x, hx, hquot⟩ := hq
    have hv' : v ∈ d.support := by simpa using hv
    have hrep : (QuotientAddGroup.mk (sosStackCoverAxisRepresentative v) :
        AxisSquareTorus n Θ₁ Θ₂ i) = v :=
      Classical.choose_spec (Quotient.exists_rep v)
    have hrepLift : sosStackCoverAxisRepresentative v ∈
        axisSupportLift i d.support := by
      change (QuotientAddGroup.mk (sosStackCoverAxisRepresentative v) :
        AxisSquareTorus n Θ₁ Θ₂ i) ∈ d.support
      rw [hrep]
      exact hv'
    have hxblock := Finset.mem_Icc.mp (by simpa [footprintSquareBlock] using hx)
    simp only [Prod.le_def] at hxblock
    have hcoord₁ : -2 ≤ x.1 - (sosStackCoverAxisRepresentative v).1 := by omega
    have hcoord₂ : x.1 - (sosStackCoverAxisRepresentative v).1 ≤ 2 := by omega
    have hcoord₃ : -2 ≤ x.2 - (sosStackCoverAxisRepresentative v).2 := by omega
    have hcoord₄ : x.2 - (sosStackCoverAxisRepresentative v).2 ≤ 2 := by omega
    have hnat₁ : Int.natAbs (x.1 - (sosStackCoverAxisRepresentative v).1) ≤ 2 := by
      have hsquare : (x.1 - (sosStackCoverAxisRepresentative v).1) ^ 2 ≤ 4 := by
        nlinarith [hcoord₁, hcoord₂]
      have hsquare' : (x.1 - (sosStackCoverAxisRepresentative v).1) ^ 2 ≤
          (2 : ℤ) ^ 2 := by simpa using hsquare
      simpa using (Int.natAbs_le_iff_sq_le).2 hsquare'
    have hnat₂ : Int.natAbs (x.2 - (sosStackCoverAxisRepresentative v).2) ≤ 2 := by
      have hsquare : (x.2 - (sosStackCoverAxisRepresentative v).2) ^ 2 ≤ 4 := by
        nlinarith [hcoord₃, hcoord₄]
      have hsquare' : (x.2 - (sosStackCoverAxisRepresentative v).2) ^ 2 ≤
          (2 : ℤ) ^ 2 := by simpa using hsquare
      simpa using (Int.natAbs_le_iff_sq_le).2 hsquare'
    have hdist : sqStarDist x (sosStackCoverAxisRepresentative v) ≤ 2 := by
      rw [sqStarDist_eq_supDist]
      exact max_le hnat₁ hnat₂
    have hxnbhd : x ∈ nbhd2 (axisSupportLift i d.support) :=
      Interface.mem_nbhd2_of_sqStarDist_le hrepLift hdist
    exact ⟨x, hxnbhd, hquot⟩
  · rintro ⟨x, hx, rfl⟩
    exact axisDefectStackCoverSlot_mem_of_nbhd2 d hne x hx

/-- The quotient slot family moves by the projected diagonal translation, regardless of the
chosen representatives used to present its radius-two blocks. -/
theorem sosMixedTranslateAxisDefectStackCoverSlots
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {φ : Cube → Bool}
    (K : ℤ) (d : AxisTorusDefect n Θ₁ Θ₂ i φ) (hne : d.support.Nonempty) :
    axisDefectStackCoverSlots (sosMixedTranslateAxisDefect K d) =
      (axisDefectStackCoverSlots d).image (sosMixedAxisQuotientTranslate i K) := by
  classical
  let τ : AxisSquareTorus n Θ₁ Θ₂ i ≃ AxisSquareTorus n Θ₁ Θ₂ i :=
    sosMixedAxisQuotientTranslate_equiv i K
  have hne' : (sosMixedTranslateAxisDefect K d).support.Nonempty := by
    rcases hne with ⟨q, hq⟩
    refine ⟨sosMixedAxisQuotientTranslate i K q, ?_⟩
    change sosMixedAxisQuotientTranslate i K q ∈
      sosMixedAxisSupportTranslate i K d.support
    exact ⟨q, hq, rfl⟩
  have hwindow : nbhd2 (axisSupportLift i
      (sosMixedTranslateAxisDefect K d).support) =
      sosMixedPlaneSupportTranslate i K
        (nbhd2 (axisSupportLift i d.support)) := by
    change nbhd2 (axisSupportLift i
        (sosMixedAxisSupportTranslate i K d.support)) = _
    rw [axisSupportLift_translate, sosMixedTranslateNbhd2]
  ext q
  constructor
  · intro hq
    obtain ⟨x, hx, hqx⟩ :=
      (sosStackCoverSlots_mem_iff_nbhd2 (sosMixedTranslateAxisDefect K d) hne' q).mp hq
    rw [hwindow] at hx
    have hy : x - sosMixedAxisPlaneShift i K ∈
        nbhd2 (axisSupportLift i d.support) :=
      (mem_sosMixedPlaneSupportTranslate_iff i K _ x).mp hx
    let y := x - sosMixedAxisPlaneShift i K
    have hxy : y + sosMixedAxisPlaneShift i K = x := by
      dsimp [y]
      ext <;> simp [Prod.add_def, Prod.sub_def, sub_eq_add_neg]
    have hyquot : (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ i) ∈
        axisDefectStackCoverSlots d := by
      apply (sosStackCoverSlots_mem_iff_nbhd2 d hne _).2
      exact ⟨y, hy, rfl⟩
    have hqtranslate : q = sosMixedAxisQuotientTranslate i K
        (QuotientAddGroup.mk y) := by
      calc
        q = (QuotientAddGroup.mk x : AxisSquareTorus n Θ₁ Θ₂ i) := hqx.symm
        _ = QuotientAddGroup.mk (y + sosMixedAxisPlaneShift i K) :=
          congrArg QuotientAddGroup.mk hxy.symm
        _ = (QuotientAddGroup.mk y : AxisSquareTorus n Θ₁ Θ₂ i) +
            QuotientAddGroup.mk (sosMixedAxisPlaneShift i K) :=
          by rw [QuotientAddGroup.mk_add]
        _ = sosMixedAxisQuotientTranslate i K (QuotientAddGroup.mk y) := rfl
    exact Finset.mem_image.mpr ⟨QuotientAddGroup.mk y, hyquot, hqtranslate.symm⟩
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, hqr⟩
    obtain ⟨x, hx, hrx⟩ := (sosStackCoverSlots_mem_iff_nbhd2 d hne r).mp hr
    have htarget : x + sosMixedAxisPlaneShift i K ∈
        nbhd2 (axisSupportLift i (sosMixedTranslateAxisDefect K d).support) := by
      rw [hwindow]
      exact ⟨x, hx, rfl⟩
    apply (sosStackCoverSlots_mem_iff_nbhd2
      (sosMixedTranslateAxisDefect K d) hne' q).2
    refine ⟨x + sosMixedAxisPlaneShift i K, htarget, ?_⟩
    calc
      (QuotientAddGroup.mk (x + sosMixedAxisPlaneShift i K) :
          AxisSquareTorus n Θ₁ Θ₂ i) =
        sosMixedAxisQuotientTranslate i K (QuotientAddGroup.mk x) := by
          simp [sosMixedAxisQuotientTranslate, QuotientAddGroup.mk_add]
      _ = sosMixedAxisQuotientTranslate i K r := congrArg
        (sosMixedAxisQuotientTranslate i K) hrx
      _ = q := hqr

/-- The carrier relation commutes with diagonal translation, including faces created by
outer defects and the unchanged intermediate/reference faces. -/
theorem sosMixedTranslateHistoryFaceCarrier_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (q : Interface.OrientedReferenceFace) :
    sosMixedTranslateOrientedFace K '' Interface.historyFaceCarrier h q =
      Interface.historyFaceCarrier (sosMixedTranslateHistory K h)
        (sosMixedTranslateOrientedFace K q) := by
  classical
  let τ := sosMixedTranslateOrientedFaceEquiv K
  let h' := sosMixedTranslateHistory K h
  let eo := sosMixedTranslateHistoryOuterDefectEquiv K h
  have hfaces (σ : Cube → Bool) :
      sosMixedTranslateOrientedFace K '' Interface.orientedReferenceFaces σ =
        Interface.orientedReferenceFaces (sosMixedLiftTranslateConfiguration K σ) :=
    sosMixedLiftTranslate_orientedReferenceFaces K σ
  have hfaceMem (σ : Cube → Bool) (x : Interface.OrientedReferenceFace) :
      sosMixedTranslateOrientedFace K x ∈
          Interface.orientedReferenceFaces (sosMixedLiftTranslateConfiguration K σ) ↔
        x ∈ Interface.orientedReferenceFaces σ := by
    constructor
    · intro hx
      have him : sosMixedTranslateOrientedFace K x ∈
          sosMixedTranslateOrientedFace K '' Interface.orientedReferenceFaces σ := by
        rw [hfaces σ]
        exact hx
      rcases him with ⟨y, hy, heq⟩
      have hyx : y = x := τ.injective heq
      exact hyx ▸ hy
    · intro hx
      rw [← hfaces σ]
      exact ⟨x, hx, rfl⟩
  have hadd (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1) :
      sosMixedTranslateOrientedFace K '' Interface.axisDefectAddedFaces d =
        Interface.axisDefectAddedFaces (sosMixedTranslateAxisDefect K d) :=
    sosMixedTranslateAxisDefectAddedFaces K d
  have haddMem (d : AxisTorusDefect n Θ₁ Θ₂ 0 φ.1)
      (x : Interface.OrientedReferenceFace) :
      sosMixedTranslateOrientedFace K x ∈
          Interface.axisDefectAddedFaces (sosMixedTranslateAxisDefect K d) ↔
        x ∈ Interface.axisDefectAddedFaces d := by
    constructor
    · intro hx
      have him : sosMixedTranslateOrientedFace K x ∈
          sosMixedTranslateOrientedFace K '' Interface.axisDefectAddedFaces d := by
        rw [hadd d]
        exact hx
      rcases him with ⟨y, hy, heq⟩
      exact (τ.injective heq).symm ▸ hy
    · intro hx
      rw [← hadd d]
      exact ⟨x, hx, rfl⟩
  have houter (a : Interface.HistoryOuterDefect h) :
      sosMixedTranslateOrientedFace K '' Interface.historyOuterFootprint h a =
        Interface.historyOuterFootprint h' (eo a) :=
    sosMixedTranslateHistoryOuterFootprint_eq K h a
  have houterMem (a : Interface.HistoryOuterDefect h)
      (x : Interface.OrientedReferenceFace) :
      sosMixedTranslateOrientedFace K x ∈ Interface.historyOuterFootprint h' (eo a) ↔
        x ∈ Interface.historyOuterFootprint h a := by
    constructor
    · intro hx
      have him : sosMixedTranslateOrientedFace K x ∈
          sosMixedTranslateOrientedFace K '' Interface.historyOuterFootprint h a := by
        rw [houter a]
        exact hx
      rcases him with ⟨y, hy, heq⟩
      exact (τ.injective heq).symm ▸ hy
    · intro hx
      rw [← houter a]
      exact ⟨x, hx, rfl⟩
  ext r
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs with hs | hs
    · rcases hs with ⟨hsq, hcommon⟩
      subst s
      refine Or.inl ⟨rfl, ?_⟩
      exact ⟨(hfaceMem h.intermediate q).2 hcommon.1,
        (hfaceMem φ.1 q).2 hcommon.2⟩
    · rcases hs with ⟨a, hadded, hcarrier⟩
      refine Or.inr ⟨eo a, (haddMem a q).2 hadded, ?_⟩
      rw [← houter a]
      exact ⟨s, hcarrier, rfl⟩
  · intro hr
    rcases hr with hr | hr
    · rcases hr with ⟨hrq, hcommon⟩
      have hrq' : r = sosMixedTranslateOrientedFace K q := hrq
      subst r
      refine ⟨q, Or.inl ⟨rfl, ?_⟩, rfl⟩
      exact ⟨(hfaceMem h.intermediate q).1 hcommon.1,
        (hfaceMem φ.1 q).1 hcommon.2⟩
    · rcases hr with ⟨a', hadded, hcarrier⟩
      let a := eo.symm a'
      have hea : eo a = a' := eo.apply_symm_apply a'
      let s := τ.symm r
      have hsr : sosMixedTranslateOrientedFace K s = r := τ.apply_symm_apply r
      refine ⟨s, Or.inr ⟨a, ?_, ?_⟩, hsr⟩
      · rw [← hea] at hadded
        exact (haddMem a q).1 hadded
      · rw [← hea] at hcarrier
        exact (houterMem a s).1 (by simpa [hsr] using hcarrier)

/-- Carried inner footprints are translated as a union of the translated carriers of their
translated intermediate faces. -/
theorem sosMixedTranslateHistoryCarriedFootprint_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (g : Interface.HistoryInnerDefect h) :
    sosMixedTranslateOrientedFace K '' Interface.historyCarriedFootprint h g =
      Interface.historyCarriedFootprint (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryInnerDefectEquiv K h g) := by
  classical
  let τ := sosMixedTranslateOrientedFaceEquiv K
  let eg := sosMixedTranslateHistoryInnerDefectEquiv K h
  have hinner := sosMixedTranslateHistoryInnerFootprint_eq K h g
  have hcarrier (q : Interface.OrientedReferenceFace) :=
    sosMixedTranslateHistoryFaceCarrier_eq K h q
  have hinnerMem (q : Interface.OrientedReferenceFace) :
      sosMixedTranslateOrientedFace K q ∈
          Interface.historyInnerFootprint (sosMixedTranslateHistory K h) (eg g) ↔
        q ∈ Interface.historyInnerFootprint h g := by
    constructor
    · intro hq
      have him : sosMixedTranslateOrientedFace K q ∈
          sosMixedTranslateOrientedFace K '' Interface.historyInnerFootprint h g := by
        rw [hinner]
        exact hq
      rcases him with ⟨q', hq', heq⟩
      exact (τ.injective heq).symm ▸ hq'
    · intro hq
      rw [← hinner]
      exact ⟨q, hq, rfl⟩
  have hcarrierMem (q r : Interface.OrientedReferenceFace) :
      sosMixedTranslateOrientedFace K r ∈
          Interface.historyFaceCarrier (sosMixedTranslateHistory K h)
            (sosMixedTranslateOrientedFace K q) ↔
        r ∈ Interface.historyFaceCarrier h q := by
    constructor
    · intro hr
      have him : sosMixedTranslateOrientedFace K r ∈
          sosMixedTranslateOrientedFace K '' Interface.historyFaceCarrier h q := by
        rw [hcarrier q]
        exact hr
      rcases him with ⟨r', hr', heq⟩
      exact (τ.injective heq).symm ▸ hr'
    · intro hr
      rw [← hcarrier q]
      exact ⟨r, hr, rfl⟩
  unfold Interface.historyCarriedFootprint
  ext r
  constructor
  · intro hr
    rcases hr with ⟨s, hs, rfl⟩
    obtain ⟨q, hq, hsCarrier⟩ := Set.mem_iUnion₂.mp hs
    apply Set.mem_iUnion₂.mpr
    refine ⟨sosMixedTranslateOrientedFace K q, (hinnerMem q).2 hq, ?_⟩
    exact (hcarrierMem q s).2 hsCarrier
  · intro hr
    obtain ⟨q', hq', hrCarrier⟩ := Set.mem_iUnion₂.mp hr
    let q := τ.symm q'
    let s := τ.symm r
    have hqround : sosMixedTranslateOrientedFace K q = q' := τ.apply_symm_apply q'
    have hsround : sosMixedTranslateOrientedFace K s = r := τ.apply_symm_apply r
    have hq : q ∈ Interface.historyInnerFootprint h g := by
      apply (hinnerMem q).1
      simpa [hqround] using hq'
    have hsCarrier : s ∈ Interface.historyFaceCarrier h q := by
      apply (hcarrierMem q s).1
      simpa [hqround, hsround] using hrCarrier
    refine ⟨s, ?_, hsround⟩
    exact Set.mem_iUnion₂.mpr ⟨q, hq, hsCarrier⟩

/-- The assigned footprint of every outer or inner defect moves under the same face
equivalence, so the base history overlap graph has a canonical isomorphism. -/
theorem sosMixedTranslateHistoryAssignedFootprint_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (d : Interface.HistoryDefect h) :
    sosMixedTranslateOrientedFace K '' Interface.historyAssignedFootprint h d =
      Interface.historyAssignedFootprint (sosMixedTranslateHistory K h)
        (sosMixedTranslateHistoryDefectEquiv K h d) := by
  cases d with
  | inl a => exact sosMixedTranslateHistoryOuterFootprint_eq K h a
  | inr g => exact sosMixedTranslateHistoryCarriedFootprint_eq K h g

/-- The translated history overlap graph is an isomorphism whenever each assigned footprint
translates as a set. This reduces graph covariance to the direct covariance of the outer and
carried inner footprint definitions (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosMixedTranslateHistoryOverlapGraphIso_of_footprint_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hfoot : ∀ d : Interface.HistoryDefect h,
      sosMixedTranslateOrientedFaceEquiv K ''
          Interface.historyAssignedFootprint h d =
        Interface.historyAssignedFootprint (sosMixedTranslateHistory K h)
          (sosMixedTranslateHistoryDefectEquiv K h d)) :
    Interface.historyOverlapGraph h ≃g
      Interface.historyOverlapGraph (sosMixedTranslateHistory K h) := by
  let e := sosMixedTranslateHistoryDefectEquiv K h
  let τ := sosMixedTranslateOrientedFaceEquiv K
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro d d'
  change (e d ≠ e d' ∧
      (Interface.historyAssignedFootprint (sosMixedTranslateHistory K h) (e d) ∩
        Interface.historyAssignedFootprint (sosMixedTranslateHistory K h) (e d')).Nonempty) ↔
    (d ≠ d' ∧
      (Interface.historyAssignedFootprint h d ∩
        Interface.historyAssignedFootprint h d').Nonempty)
  have hintersection :
      (Interface.historyAssignedFootprint h d ∩
        Interface.historyAssignedFootprint h d').Nonempty ↔
      (Interface.historyAssignedFootprint (sosMixedTranslateHistory K h) (e d) ∩
        Interface.historyAssignedFootprint (sosMixedTranslateHistory K h) (e d')).Nonempty := by
    constructor
    · rintro ⟨q, hq, hq'⟩
      refine ⟨τ q, ?_, ?_⟩
      · rw [← hfoot d]
        exact ⟨q, hq, rfl⟩
      · rw [← hfoot d']
        exact ⟨q, hq', rfl⟩
    · rintro ⟨q, hq, hq'⟩
      rw [← hfoot d] at hq
      rw [← hfoot d'] at hq'
      simp only [Set.mem_image] at hq hq'
      rcases hq with ⟨r, hr, hrq⟩
      rcases hq' with ⟨r', hr', hr'q⟩
      have hrr' : r = r' := τ.injective (hrq.trans hr'q.symm)
      subst r'
      exact ⟨r, hr, hr'⟩
  rw [e.injective.ne_iff, hintersection]

noncomputable def sosMixedTranslateHistoryComponentEquiv_of_footprint_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hfoot : ∀ d : Interface.HistoryDefect h,
      sosMixedTranslateOrientedFaceEquiv K ''
          Interface.historyAssignedFootprint h d =
        Interface.historyAssignedFootprint (sosMixedTranslateHistory K h)
          (sosMixedTranslateHistoryDefectEquiv K h d)) :
    (Interface.historyOverlapGraph h).ConnectedComponent ≃
      (Interface.historyOverlapGraph (sosMixedTranslateHistory K h)).ConnectedComponent :=
  (sosMixedTranslateHistoryOverlapGraphIso_of_footprint_eq K h hfoot).connectedComponentEquiv

/-- Canonical overlap-graph isomorphism induced by diagonal translation of a history. -/
noncomputable def sosMixedTranslateHistoryOverlapGraphIso
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Interface.historyOverlapGraph h ≃g
      Interface.historyOverlapGraph (sosMixedTranslateHistory K h) :=
  sosMixedTranslateHistoryOverlapGraphIso_of_footprint_eq K h
    (sosMixedTranslateHistoryAssignedFootprint_eq K h)

/-- Components of the base history overlap graph reindex along the canonical graph
isomorphism from diagonal translation. -/
noncomputable def sosMixedTranslateHistoryComponentEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (K : ℤ)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (Interface.historyOverlapGraph h).ConnectedComponent ≃
      (Interface.historyOverlapGraph (sosMixedTranslateHistory K h)).ConnectedComponent :=
  (sosMixedTranslateHistoryOverlapGraphIso K h).connectedComponentEquiv

/-- Diagonal relabelling reindexes the unrestricted two-step-history partition sum. The
restricted enlarged coefficients still require preservation of the `Q(C)` component tests
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedTranslateHistory_partitionSum_eq {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      ENNReal.ofReal (Real.exp (-β * h.excess))) =
    (∑' h : twoStepHistory n Θ₁ Θ₂ (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ),
      ENNReal.ofReal (Real.exp (-β * h.excess))) := by
  let e := sosMixedTranslateHistoryEquiv K φ hφ
  let w (h : twoStepHistory n Θ₁ Θ₂
      (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ)) :=
    ENNReal.ofReal (Real.exp (-β * h.excess))
  calc
    _ = ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, w (e h) := by
      apply tsum_congr
      intro h
      change ENNReal.ofReal (Real.exp (-β * h.excess)) =
        ENNReal.ofReal (Real.exp (-β *
          (sosMixedTranslateHistory K h).excess))
      rw [sosMixedTranslateHistory_excess]
    _ = ∑' h : twoStepHistory n Θ₁ Θ₂ (sosMixedLiftTranslateReference K φ)
          (sosMixedLiftTranslate_monotone K φ hφ), w h := Equiv.tsum_eq e w

/-- Once the connected-component and thin tests are shown invariant, the full, thin, and fat
history sums all reindex through the translation equivalence. This isolates the `Equiv.tsum_eq`
step from the geometric covariance proof (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
-/
theorem sosMixedTranslateEnlargedCoefficients_eq_of_tests_eq
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (K : ℤ) (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hincluded : ∀ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      sosEnlargedSummandIncluded S (sosMixedTranslateHistory K h) P ↔
        sosEnlargedSummandIncluded S h P)
    (hthin : ∀ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      sosEnlargedSummandIsThin β (sosMixedTranslateHistory K h) P ↔
        sosEnlargedSummandIsThin β h P) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := sosMixedLiftTranslateReference K φ)
        (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := sosMixedLiftTranslateReference K φ)
        (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := sosMixedLiftTranslateReference K φ)
        (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P := by
  classical
  let e := sosMixedTranslateHistoryEquiv K φ hφ
  have hweight (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
      sosEnlargedCoefficientWeight β (e h) = sosEnlargedCoefficientWeight β h := by
    change ENNReal.ofReal (Real.exp (-β * (e h).excess)) =
      ENNReal.ofReal (Real.exp (-β * h.excess))
    change ENNReal.ofReal (Real.exp (-β *
      (sosMixedTranslateHistory K h).excess)) = _
    rw [sosMixedTranslateHistory_excess]
  have hfull :
      sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
        sosEnlargedCoefficients (φ := sosMixedLiftTranslateReference K φ)
          (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P := by
    unfold sosEnlargedCoefficients
    calc
      _ = ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          if SosEnlargedGraphConnected (sosEnlargedOverlapGraph S (e h)) ∧
              sosEnlargedHistoryUnion S (e h) = (P : Set (PeriodicTile n Θ₁ Θ₂)) then
            ENNReal.ofReal (Real.exp (-β * (e h).excess)) else 0 := by
            apply tsum_congr
            intro h
            have htest :
                (SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
                  sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂))) =
                (SosEnlargedGraphConnected (sosEnlargedOverlapGraph S (e h)) ∧
                  sosEnlargedHistoryUnion S (e h) =
                    (P : Set (PeriodicTile n Θ₁ Θ₂))) := by
              have hi := hincluded h
              change (SosEnlargedGraphConnected
                  (sosEnlargedOverlapGraph S (e h)) ∧
                    sosEnlargedHistoryUnion S (e h) =
                      (P : Set (PeriodicTile n Θ₁ Θ₂))) ↔
                (SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
                  sosEnlargedHistoryUnion S h =
                    (P : Set (PeriodicTile n Θ₁ Θ₂))) at hi
              exact propext hi.symm
            simp only [htest]
            have hexc : (e h).excess = h.excess := by
              change (sosMixedTranslateHistory K h).excess = h.excess
              exact sosMixedTranslateHistory_excess K h
            rw [hexc]
      _ = ∑' h : twoStepHistory n Θ₁ Θ₂
            (sosMixedLiftTranslateReference K φ)
            (sosMixedLiftTranslate_monotone K φ hφ),
          if SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
              sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂)) then
            ENNReal.ofReal (Real.exp (-β * h.excess)) else 0 := Equiv.tsum_eq e
              (fun h => if SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
                sosEnlargedHistoryUnion S h = (P : Set (PeriodicTile n Θ₁ Θ₂)) then
                ENNReal.ofReal (Real.exp (-β * h.excess)) else 0)
  have hthinCoeff :
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
        sosEnlargedThinCoefficient (φ := sosMixedLiftTranslateReference K φ)
          (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P := by
    unfold sosEnlargedThinCoefficient
    calc
      _ = ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          if sosEnlargedSummandIncluded S (e h) P ∧
              sosEnlargedSummandIsThin β (e h) P then
            sosEnlargedCoefficientWeight β (e h) else 0 := by
            apply tsum_congr
            intro h
            change (if sosEnlargedSummandIncluded S h P ∧
                sosEnlargedSummandIsThin β h P then
              sosEnlargedCoefficientWeight β h else 0) = _
            have htest :
                (sosEnlargedSummandIncluded S h P ∧
                  sosEnlargedSummandIsThin β h P) =
                (sosEnlargedSummandIncluded S (e h) P ∧
                  sosEnlargedSummandIsThin β (e h) P) := by
              apply propext
              constructor
              · rintro ⟨hi, ht⟩
                exact ⟨(hincluded h).2 hi, (hthin h).2 ht⟩
              · rintro ⟨hi, ht⟩
                exact ⟨(hincluded h).1 hi, (hthin h).1 ht⟩
            simp [htest, ← hweight h]
      _ = ∑' h : twoStepHistory n Θ₁ Θ₂
            (sosMixedLiftTranslateReference K φ)
            (sosMixedLiftTranslate_monotone K φ hφ),
          if sosEnlargedSummandIncluded S h P ∧
              sosEnlargedSummandIsThin β h P then
            sosEnlargedCoefficientWeight β h else 0 := Equiv.tsum_eq e
              (fun h => if sosEnlargedSummandIncluded S h P ∧
                sosEnlargedSummandIsThin β h P then
                sosEnlargedCoefficientWeight β h else 0)
  have hfatCoeff :
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
        sosEnlargedFatCoefficient (φ := sosMixedLiftTranslateReference K φ)
          (hφ := sosMixedLiftTranslate_monotone K φ hφ) S P := by
    unfold sosEnlargedFatCoefficient
    calc
      _ = ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          if sosEnlargedSummandIncluded S (e h) P ∧
              ¬ sosEnlargedSummandIsThin β (e h) P then
            sosEnlargedCoefficientWeight β (e h) else 0 := by
            apply tsum_congr
            intro h
            change (if sosEnlargedSummandIncluded S h P ∧
                ¬ sosEnlargedSummandIsThin β h P then
              sosEnlargedCoefficientWeight β h else 0) = _
            have htest :
                (sosEnlargedSummandIncluded S h P ∧
                  ¬ sosEnlargedSummandIsThin β h P) =
                (sosEnlargedSummandIncluded S (e h) P ∧
                  ¬ sosEnlargedSummandIsThin β (e h) P) := by
              apply propext
              constructor
              · rintro ⟨hi, ht⟩
                refine ⟨(hincluded h).2 hi, ?_⟩
                intro ht'
                exact ht ((hthin h).1 ht')
              · rintro ⟨hi, ht⟩
                refine ⟨(hincluded h).1 hi, ?_⟩
                intro ht'
                exact ht ((hthin h).2 ht')
            simp [htest, ← hweight h]
      _ = ∑' h : twoStepHistory n Θ₁ Θ₂
            (sosMixedLiftTranslateReference K φ)
            (sosMixedLiftTranslate_monotone K φ hφ),
          if sosEnlargedSummandIncluded S h P ∧
              ¬ sosEnlargedSummandIsThin β h P then
            sosEnlargedCoefficientWeight β h else 0 := Equiv.tsum_eq e
              (fun h => if sosEnlargedSummandIncluded S h P ∧
                ¬ sosEnlargedSummandIsThin β h P then
                sosEnlargedCoefficientWeight β h else 0)
  exact ⟨hfull, hthinCoeff, hfatCoeff⟩

end
end TiltedIsing.Impl.Sos

end
