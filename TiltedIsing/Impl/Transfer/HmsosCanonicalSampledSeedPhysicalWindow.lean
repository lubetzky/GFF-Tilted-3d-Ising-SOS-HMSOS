-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedProjectionPhase
import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseProduct

/-! # One exterior enumeration for the physical and matched ultraviolet rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The enumeration of a retained support used in the matched history
bound. Its degree is the external degree of the BBF history. -/
@[expose] noncomputable def hmsosSampledUVRetainedSupportEnumeration
    {d n : ℕ} (U : Finset (Fin (2 * d))) (hU : U.card = n) : Fin n ≃ U :=
  (finCongr ((Fintype.card_coe U).trans hU).symm).trans (Fintype.equivFin U).symm

/-- The two presentations of the exterior degree give the same
enumeration. Thus casting an assignment by the degree equality
preserves its positions in the physical support. -/
theorem hmsosSampledUVRetainedSupportEnumeration_finCongr
    {d n m : ℕ} (U : Finset (Fin (2 * d))) (hU : U.card = n) (hnm : n = m) :
    (finCongr hnm).trans (hmsosSampledUVRetainedSupportEnumeration U (hU.trans hnm)) =
      hmsosSampledUVRetainedSupportEnumeration U hU := by
  subst m
  rfl

/-- Enumerate an arbitrary retained exterior support with the enumeration
used by the matched mass estimate. The absolute output lifts have a common
physical window construction, with exactly the window labels of the support.
Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVRetainedSupport_windowLabels
    (T : RGTorusShape) (sites : ℕ ≃ HexCoord)
    (U : Finset (Fin (2 * torusFirstStepSiteCount T))) {n : ℕ} (hU : U.card = n) :
    let Γ := rgPeriodLattice T.basis
    let out := torusFirstStepImageSiteEquiv T
    let enum := hmsosSampledUVRetainedSupportEnumeration U hU
    let o (j : Fin n) : HexVertex :=
      (infraredTorusImageEquiv Γ ((out (enum j).val).1, 0), (out (enum j).val).2)
    let word (δ : Fin n → Γ) (j : Fin n) :=
      torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2)
    let X δ := Finset.univ.image (word δ)
    let window δ := firstTreeSupportWindowSize sites (X δ)
    (∀ j, quotientHex Γ (o j) = out (enum j).val) ∧
    Function.Injective (quotientHex Γ ∘ o) ∧
    Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o) = U ∧
    ∃ gen : (δ : Fin n → Γ) → Fin n → Fin (2 * window δ),
      (∀ δ, Function.Injective (gen δ)) ∧
      (∀ δ j, firstTreeWindowOutput sites (window δ) (gen δ j) = word δ j) ∧
      ∀ δ, Finset.univ.image (gen δ) = firstTreeWindowLabels sites (window δ) (X δ) := by
  intro Γ out enum o word X window
  have hq (j : Fin n) : quotientHex Γ (o j) = out (enum j).val := by
    change ((infraredTorusImageEquiv Γ ((out (enum j).val).1, 0) : HexCoord ⧸ Γ),
      (out (enum j).val).2) = _
    rw [infraredTorusImageEquiv_quotient]
  have hinj : Function.Injective (quotientHex Γ ∘ o) := by
    intro j k hjk
    rw [Function.comp_apply, Function.comp_apply, hq, hq] at hjk
    exact enum.injective (Subtype.ext (out.injective hjk))
  have himage : Finset.univ.image (out.symm ∘ quotientHex Γ ∘ o) = U := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hq,
      Equiv.symm_apply_apply]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (enum i).property,
      fun hj => ⟨enum.symm ⟨j, hj⟩, congrArg Subtype.val (enum.apply_symm_apply ⟨j, hj⟩)⟩⟩
  refine ⟨hq, hinj, himage, ?_⟩
  have hwordInj (δ : Fin n → Γ) : Function.Injective (word δ) := by
    intro j k hjk
    have hv := firstTreePlanarOccurrence_injective hjk
    change ((o j).1 + (δ j).val, !(o j).2) = ((o k).1 + (δ k).val, !(o k).2) at hv
    apply hinj
    apply Prod.ext
    · have h := congrArg (fun x : HexVertex => (x.1 : HexCoord ⧸ Γ)) hv
      have hδ (i : Fin n) : ((δ i).val : HexCoord ⧸ Γ) = 0 :=
        QuotientAddGroup.eq_iff_sub_mem.mpr (by simpa only [sub_zero] using (δ i).property)
      change ((o j).1 : HexCoord ⧸ Γ) = ((o k).1 : HexCoord ⧸ Γ)
      simpa only [QuotientAddGroup.mk_add, hδ, add_zero] using h
    · exact Bool.not_injective (congrArg Prod.snd hv)
  have hphysical (δ : Fin n → Γ) : FirstTreePhysicalSupport (X δ) := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    cases hj : (o j).2 <;>
      simp [word, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence, hj]
  choose gen hgen hloc hlabels using fun δ =>
    firstTreeWindowLabels_exist sites (word δ) (hwordInj δ) (hphysical δ)
  exact ⟨gen, hgen, hloc, hlabels⟩

end TiltedIsing.Impl.Transfer

end
