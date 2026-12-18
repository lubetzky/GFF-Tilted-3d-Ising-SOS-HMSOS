-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTwoChainSlots
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCoefficient
import Mathlib.Tactic

/-! # Evaluate the native masked children of the two-link chain -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem maskedChild_apply_three {q t : ℕ}
    {a : GaussianOccurrenceFamily (Fin 3) (q+q+t)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S)
    (mask : (i : Fin 3) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : SourceWord → Raw) (ext : Fin t → JetLeg × Pt) (i : Fin 3)
    {m : ℕ} (hm : (a.words i).length = m) (Y : Fin m → JetLeg × Pt)
    (hY : physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i = Y ∘ Fin.cast hm)
    (hmask : mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i)) :
    let W := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i
    sourceRGRawMaskedInput a mask (fun j => U (subword [] v.1 j)) i
      (Prod.fst ∘ W) (Prod.snd ∘ W) = U [] m (Prod.fst ∘ Y) (Prod.snd ∘ Y) := by
  intro W
  have hw : W = Y ∘ Fin.cast hm := hY
  rw [sourceRGRawMaskedInput, ite_eq_left hmask, hw]
  subst m
  rfl

private theorem correctionSign_sq (s : ℤˣ) : ((s : ℤ) : ℂ)^2 = 1 := by
  rcases Int.units_eq_one_or s with h | h <;> norm_num [h]

/-- Each placed row has the same positive mixed coefficient. The three
within-child signs, including the two compensator signs, cancel in
the native masked weight. -/
theorem physicalT3_whiteTwoCompensatorWeight_of_words
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    {q t : ℕ} {a : GaussianOccurrenceFamily (Fin 3) (q+q+t)}
    {S : Finset (Fin (q+q) → JetLeg × Pt)}
    (v : PhysicalT3ProductionVertex a [] S)
    (mask : (i : Fin 3) → (Fin (a.words i).length → JetLeg) → Prop)
    (k : WhiteTwoCompensatorOrder) (full : Fin 8 → JetLeg × Pt) (ext : Fin t → JetLeg × Pt)
    (hlen : ∀ i, (a.words i).length = whiteTwoCompensatorDegree k.1 k.2.1 i + 2)
    (hword : ∀ i j, physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i j =
      full (whiteTwoCompensatorOrderedSlots k ⟨i, Fin.cast (hlen i) j⟩))
    (hm : ∀ i, mask i (Prod.fst ∘ physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v i))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (hfactor : physicalT3PlaneVertexFactor g v =
      ((k.2.2.1.sign : ℂ) * (k.2.2.2.1.sign : ℂ) * (k.2.2.2.2.sign : ℂ)) *
      (g (full 0) (full 2) * g (full 1) (full 3)) / 576)
    (K : Finset FieldOccurrence → ℂ) (J : JetKernel p) (test u z : ℂ) :
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let P₀ : Fin 4 → JetLeg × Pt := full ∘ whiteTwoCompensatorBase ∘ Fin.castAdd 4
    let Q₁ : Fin 2 → JetLeg × Pt := full ∘ whiteTwoCompensatorBase ∘ Fin.natAdd 4 ∘ Fin.castAdd 2
    let Q₂ : Fin 2 → JetLeg × Pt := full ∘ whiteTwoCompensatorBase ∘ Fin.natAdd 4 ∘ Fin.natAdd 2
    let U : SourceWord → Raw := fun _ m b x =>
      (if m = 4 then u * P m b x else 0) + (if m = 2 then z * J.value m b x else 0)
    let X := g (full 0) (full 2) * g (full 1) (full 3) *
      P 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀) *
      J.value 2 (Prod.fst ∘ Q₁) (Prod.snd ∘ Q₁) *
      J.value 2 (Prod.fst ∘ Q₂) (Prod.snd ∘ Q₂) * test
    test * physicalT3ProductionVertexWeight mask g U (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
      u * z^2 * (X/576) := by
  intro P P₀ Q₁ Q₂ U X
  let role := whiteTwoCompensatorChildRole k.1 k.2.1
  let Y := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
  let child (i : Fin 3) := sourceRGRawMaskedInput a mask (fun j => U (subword [] v.1 j)) i
    (Prod.fst ∘ Y i) (Prod.snd ∘ Y i)
  have h₀ : (a.words (role.symm 0)).length = 4 := by
    rw [hlen, whiteTwoCompensatorDegree]
    change (if role (role.symm 0) = 0 then 2 else 0) + 2 = 4
    rw [role.apply_symm_apply]
    decide
  have h₁ : (a.words (role.symm 1)).length = 2 := by
    rw [hlen, whiteTwoCompensatorDegree]
    change (if role (role.symm 1) = 0 then 2 else 0) + 2 = 2
    rw [role.apply_symm_apply]
    decide
  have h₂ : (a.words (role.symm 2)).length = 2 := by
    rw [hlen, whiteTwoCompensatorDegree]
    change (if role (role.symm 2) = 0 then 2 else 0) + 2 = 2
    rw [role.apply_symm_apply]
    decide
  have H₀ : Y (role.symm 0) = P₀ ∘ k.2.2.1 ∘ Fin.cast h₀ := by
    funext j
    refine (hword _ j).trans (congrArg full ?_)
    exact whiteTwoCompensatorOrderedSlots_quartic k _ (role.apply_symm_apply 0) _
  have H₁ : Y (role.symm 1) = Q₁ ∘ k.2.2.2.1 ∘ Fin.cast h₁ := by
    funext j
    refine (hword _ j).trans (congrArg full ?_)
    exact whiteTwoCompensatorOrderedSlots_first k _ (role.apply_symm_apply 1) _
  have H₂ : Y (role.symm 2) = Q₂ ∘ k.2.2.2.2 ∘ Fin.cast h₂ := by
    funext j
    refine (hword _ j).trans (congrArg full ?_)
    exact whiteTwoCompensatorOrderedSlots_second k _ (role.apply_symm_apply 2) _
  have C₀ : child (role.symm 0) = u * ((k.2.2.1.sign : ℂ) * P 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀)) := by
    dsimp only [child]
    rw [maskedChild_apply_three v mask U ext _ h₀ (P₀ ∘ k.2.2.1) H₀ (hm _)]
    have H := physicalT3_planeOuterPrimitive_perm K p 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀) k.2.2.1
    simp only [U, ite_true, show (4 : ℕ) ≠ 2 by decide, ite_false, add_zero]
    simpa only [Function.comp_assoc] using congrArg (fun x : ℂ => u * x) H
  have C₁ : child (role.symm 1) = z * ((k.2.2.2.1.sign : ℂ) * J.value 2 (Prod.fst ∘ Q₁) (Prod.snd ∘ Q₁)) := by
    dsimp only [child]
    rw [maskedChild_apply_three v mask U ext _ h₁ (Q₁ ∘ k.2.2.2.1) H₁ (hm _)]
    have H := J.antisymmetric 2 (Prod.fst ∘ Q₁) (Prod.snd ∘ Q₁) k.2.2.2.1
    simp only [U, ite_true, show (2 : ℕ) ≠ 4 by decide, ite_false, zero_add]
    simpa only [Function.comp_assoc] using congrArg (fun x : ℂ => z * x) H
  have C₂ : child (role.symm 2) = z * ((k.2.2.2.2.sign : ℂ) * J.value 2 (Prod.fst ∘ Q₂) (Prod.snd ∘ Q₂)) := by
    dsimp only [child]
    rw [maskedChild_apply_three v mask U ext _ h₂ (Q₂ ∘ k.2.2.2.2) H₂ (hm _)]
    have H := J.antisymmetric 2 (Prod.fst ∘ Q₂) (Prod.snd ∘ Q₂) k.2.2.2.2
    simp only [U, ite_true, show (2 : ℕ) ≠ 4 by decide, ite_false, zero_add]
    simpa only [Function.comp_assoc] using congrArg (fun x : ℂ => z * x) H
  have hraw : physicalT3ProductionVertexWeight mask g U (Prod.fst ∘ ext) (Prod.snd ∘ ext) v =
      physicalT3PlaneVertexFactor g v * (∏ i, child i) := by
    unfold physicalT3ProductionVertexWeight physicalT3PlaneVertexFactor jetKernelOneStepInputProduct
    change _ * (_ * ((∏ i, child i) * _)) = _ * (∏ i, child i)
    ring
  rw [hraw, hfactor, ← Equiv.prod_comp role.symm child, Fin.prod_univ_three]
  change _ * (_ * (child (role.symm 0) * child (role.symm 1) * child (role.symm 2))) = _
  rw [C₀, C₁, C₂]
  let sign : ℂ := (k.2.2.1.sign : ℂ) * (k.2.2.2.1.sign : ℂ) * (k.2.2.2.2.sign : ℂ)
  have hsign : sign^2 = 1 := by
    simp only [sign, mul_pow, correctionSign_sq, mul_one]
  calc
    _ = u * z^2 * (X/576) * sign^2 := by dsimp only [X, sign]; ring
    _ = _ := by rw [hsign, mul_one]

end TiltedIsing.Impl.RG.Packet3
