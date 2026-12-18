-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLabels
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionOrbit
import Mathlib.Tactic

/-! # Binary correction orbits with relabelled receiving slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- The two child orders and independent permutations after relabelling. -/
@[expose] def relabeledCorrectionOrbitPerm (ρ : Equiv.Perm (Fin 6)) (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) : Equiv.Perm (Fin 6) :=
  ρ * correctionOrbitPerm flip σ τ

/-- An ordered family of labelled quartic and compensator slots. -/
@[expose] def relabeledCorrectionOrbitOrder (ρ : Equiv.Perm (Fin 6)) (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    (Σ i : Fin 2, Fin (correctionOrbitDegree flip i + 2)) ≃ Fin 6 :=
  (correctionOrbitOrder flip σ τ).trans ρ

private theorem relabeledCorrectionOrbitOrder_concat (ρ : Equiv.Perm (Fin 6)) (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    List.ofFn (relabeledCorrectionOrbitPerm ρ flip σ τ) =
      List.ofFn (fun j : Fin (correctionOrbitDegree flip 0 + 2) =>
        relabeledCorrectionOrbitOrder ρ flip σ τ ⟨0,j⟩) ++
      List.ofFn (fun j : Fin (correctionOrbitDegree flip 1 + 2) =>
        relabeledCorrectionOrbitOrder ρ flip σ τ ⟨1,j⟩) := by
  change List.ofFn (ρ ∘ correctionOrbitPerm flip σ τ) = _
  rw [← List.map_ofFn, correctionOrbitOrder_concat, List.map_append]
  simp only [List.map_ofFn, relabeledCorrectionOrbitOrder, Equiv.trans_apply]
  rfl

private theorem relabeledCorrectionOrbitPerm_sign (ρ : Equiv.Perm (Fin 6)) (hρ : ρ.sign = 1) (flip : Bool) (σ : Equiv.Perm (Fin 4))
    (τ : Equiv.Perm (Fin 2)) :
    (relabeledCorrectionOrbitPerm ρ flip σ τ).sign = -1 * (σ.sign * τ.sign) := by
  simp [relabeledCorrectionOrbitPerm, hρ, correctionOrbitPerm_sign]

/-- The native colour datum for the relabelled ordered children. -/
@[expose] noncomputable def relabeledCorrectionOrbitDatum (ρ : Equiv.Perm (Fin 6)) (full : Fin 6 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (k : CorrectionOrbitIndex) :=
  physicalT3BinaryQuarticCorrectionDatum (correctionOrbitDegree k.1)
    (correctionOrbitDegree_even k.1) (relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2)
    (Prod.fst ∘ full) hB hW

/-- An insertion on the physical branch containing the relabelled orbit.
The two contracted labels have different child owners, and the original
receiving test stays attached to the four surviving labels. -/
theorem physicalT3_relabeledCorrectionOrbit_sum_of_mem
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (ρ : Equiv.Perm (Fin 6)) (hρ : ρ.sign = 1)
    (hjoin : ∀ k : CorrectionOrbitIndex,
      ((relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2).symm 0).1 ≠
        ((relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2).symm 1).1)
    (F : PhysicalT3PlaneShellCutoff) (full : Fin 6 → JetLeg × Pt)
    (hB : (full 0).1.1.val % 2 = 0) (hW : (full 1).1.1.val % 2 ≠ 0)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : Finset FieldOccurrence → ℂ) (J : JetKernel p) (test u z : ℂ) :
    let D := relabeledCorrectionOrbitDatum ρ full hB hW
    let d := fun k => (D k).val
    let P₀ : Fin 4 → JetLeg × Pt := full ∘ ρ ∘ correctionOrbitBase ∘ Fin.castAdd 2
    let Q₀ : Fin 2 → JetLeg × Pt := full ∘ ρ ∘ correctionOrbitBase ∘ Fin.natAdd 4
    let P := coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel K p)
    let X := g (full 0) (full 1) * P 4 (Prod.fst ∘ P₀) (Prod.snd ∘ P₀) *
      J.value 2 (Prod.fst ∘ Q₀) (Prod.snd ∘ Q₀) * test
    (∀ k : CorrectionOrbitIndex,
      (⟨0,d k⟩ : Σ j : ℕ, JetKernelOneStepColorDatum (j+2)) ∈ F.branch) →
    (∀ k, correctionOrbitInternal full (D k).property.1 ∈ F.internal (d k).pairs) →
    ∃ e : CorrectionOrbitIndex ↪ BinaryBranchAddress F,
      (∀ k, (e k).1.val = d k ∧
        binaryBranchLabels F (e k) = List.ofFn (relabeledCorrectionOrbitPerm ρ k.1 k.2.1 k.2.2) ∧
        binaryBranchWeight F full g K J test u z (e k) = u * z * (-X/96)) ∧
      (∑ k, binaryBranchWeight F full g K J test u z (e k)) = -(u * z * X) := by
  intro D d P₀ Q₀ P X hb hz
  have H (k : CorrectionOrbitIndex) :
      ∃ b : BinaryBranchAddress F, b.1.val = d k ∧
        binaryBranchLabels F b = List.ofFn (relabeledCorrectionOrbitPerm ρ k.1 k.2.1 k.2.2) ∧
        binaryBranchWeight F full g K J test u z b = u * z * (-X/96) := by
    obtain ⟨v, hv, hw, hl, hs⟩ := physicalT3_binaryCorrectionAddress_labels_of_order
      (correctionOrbitDegree k.1) (correctionOrbitDegree_even k.1)
      (relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2) full hB hW (hjoin k)
      (relabeledCorrectionOrbitPerm ρ k.1 k.2.1 k.2.2)
      (relabeledCorrectionOrbitOrder_concat ρ k.1 k.2.1 k.2.2) F (hz k)
    refine ⟨⟨⟨d k, hb k, (D k).property.2⟩, v⟩, rfl, ?_, ?_⟩
    · exact (binaryBranchLabels_mk F (d k) (hb k) (D k).property.1 (D k).property.2 v).trans hl
    · let ext := correctionOrbitExternal full (D k).property.2
      let Y := physicalT3PlaneChildWord (Prod.fst ∘ ext) (Prod.snd ∘ ext) v
      let i₄ := correctionQuarticChild k.1
      let i₂ := correctionQuadraticChild k.1
      have hi : i₄ ≠ i₂ := by
        dsimp [i₄, i₂]
        cases k.1 <;> decide
      have h₄ : (((d k).family).words i₄).length = 4 :=
        ((d k).length i₄).trans (correctionOrbitQuartic_length k.1)
      have h₂ : (((d k).family).words i₂).length = 2 :=
        ((d k).length i₂).trans (correctionOrbitQuadratic_length k.1)
      have hm (i : Fin 2) : (d k).mask i (Prod.fst ∘ Y i) := by
        have hh := physicalT3_binaryQuarticCorrectionDatum_mask (correctionOrbitDegree k.1)
          (correctionOrbitDegree_even k.1) (relabeledCorrectionOrbitOrder ρ k.1 k.2.1 k.2.2)
          (Prod.fst ∘ full) hB hW i
        have hY := congrArg (fun f => Prod.fst ∘ f) (funext (hw i))
        exact hY.symm ▸ hh
      have hp : Y i₄ = P₀ ∘ k.2.1 ∘ Fin.cast h₄ := by
        funext j
        change _ = full (ρ (correctionOrbitBase (Fin.castAdd 2 (k.2.1 (Fin.cast h₄ j)))))
        refine (hw i₄ j).trans ?_
        exact congrArg (fun l : Fin 6 => full (ρ l))
          (correctionOrbitOrder_quartic k.1 k.2.1 k.2.2 (Fin.cast h₄ j))
      have hq : Y i₂ = Q₀ ∘ k.2.2 ∘ Fin.cast h₂ := by
        funext j
        change _ = full (ρ (correctionOrbitBase (Fin.natAdd 4 (k.2.2 (Fin.cast h₂ j)))))
        refine (hw i₂ j).trans ?_
        exact congrArg (fun l : Fin 6 => full (ρ l))
          (correctionOrbitOrder_quadratic k.1 k.2.1 k.2.2 (Fin.cast h₂ j))
      have hsign : (v.2.1.sign : ℂ) * (d k).family.wickSign =
          -((k.2.1.sign : ℂ) * (k.2.2.sign : ℂ)) := by
        refine hs.trans ?_
        rw [relabeledCorrectionOrbitPerm_sign ρ hρ]
        simp [Units.val_mul, Int.cast_mul]
      have h := physicalT3_binaryQuarticCorrectionWeight_of_orderedChildren
        (D k).property.1 (D k).property.2 v (d k).mask g (Prod.fst ∘ ext) (Prod.snd ∘ ext)
        i₄ i₂ hi h₄ h₂ hm P₀ Q₀ k.2.1 k.2.2 hp hq hsign K J test u z
      rw [hv] at h
      exact h
  choose f hf' using H
  refine ⟨⟨f, ?_⟩, hf', ?_⟩
  · intro l r he
    have hw := congrArg (binaryBranchLabels F) he
    rw [(hf' l).2.1, (hf' r).2.1] at hw
    apply correctionOrbitPerm_injective
    apply Equiv.ext
    intro i
    exact ρ.injective (congrFun (List.ofFn_injective hw) i)
  · change (∑ k, binaryBranchWeight F full g K J test u z (f k)) = _
    simp_rw [fun k => (hf' k).2.2]
    simp [CorrectionOrbitIndex, Fintype.card_perm, Nat.factorial] <;> ring

end TiltedIsing.Impl.RG.Packet3
