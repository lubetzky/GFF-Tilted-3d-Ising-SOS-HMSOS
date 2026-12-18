-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksCovarianceLabelSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPretrim

import Mathlib.Tactic

/-! # Exterior reassembly of the distinguished covariance rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

private def appendLabelsEquiv (m n : ℕ) :
    ((Fin m → JetLeg) × (Fin n → JetLeg)) ≃ (Fin (m + n) → JetLeg) where
  toFun t := Fin.append t.1 t.2
  invFun t := (fun i => t (Fin.castAdd n i), fun i => t (Fin.natAdd m i))
  left_inv _ := Prod.ext (funext fun i => Fin.append_left _ _ i) (funext fun i => Fin.append_right _ _ i)
  right_inv _ := Fin.append_castAdd_natAdd

private theorem sum_appendLabels {m n : ℕ} (α : Fin n → JetLeg)
    (F : (Fin (m + n) → JetLeg) → ℂ) :
    (∑ a : Fin (m + n) → JetLeg, if α = a ∘ Fin.natAdd m then F a else 0) =
      ∑ a : Fin m → JetLeg, F (Fin.append a α) := by
  rw [← Equiv.sum_comp (appendLabelsEquiv m n), Fintype.sum_prod_type]
  have he (a : Fin m → JetLeg) (l : Fin n → JetLeg) :
      appendLabelsEquiv m n (a, l) ∘ Fin.natAdd m = l := funext fun i => Fin.append_right _ _ i
  simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

private noncomputable def markedRootOrderedValue {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ : ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (w : WickMarkedRootIndex a)
    (α : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt) : ℂ :=
  let J := w.2.1 ∘ Fin.natAdd (q + q)
  if α = J then
    (ζ⁻¹ ^ ((n + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder α)⁻¹) *
      wickSineMarkedCompleteCoefficient a w.1 g dg s w.2.2 mask K w.2.1
        ⟨fun i => x i - x 0, sub_self _⟩ *
      renormalizedLatticeCharacter (jetWordMomentum p α) (x 0)
  else 0

private theorem wickMarkedRoot_value_of_supported {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ : ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (w : WickMarkedRootIndex a)
    (α : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    (hα : ∀ π : Equiv.Perm (Fin (n + 1)),
      2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (α (π i)).1)) :
    (wickMarkedRoot g dg s ζ a mask K w).value (n + 1) α x =
      jetKernelOneStepAlternating (markedRootOrderedValue a g dg s ζ mask K w) α x := by
  let J := w.2.1 ∘ Fin.natAdd (q + q)
  let c := ζ⁻¹ ^ ((n + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder J)⁻¹
  let F := wickSineMarkedCompleteCoefficient a w.1 g dg s w.2.2 mask K w.2.1
  let f (m : ℕ) : (Fin (m + 1) → JetLeg) → RGAnchoredPositionTuple m → ℂ :=
    if h : m = n then h.symm ▸ (fun l y => if l = J then c * F y else 0) else fun _ _ => 0
  change (jetAntisymmetrize (jetRestoreRelative p f)) (n + 1) α x = _
  unfold jetAntisymmetrize jetKernelOneStepAlternating
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  apply congrArg ((Equiv.Perm.sign π : ℂ) * ·)
  simp only [jetRestoreRelative, Function.comp_apply, ite_eq_left (hα π), markedRootOrderedValue,
    f, dite_eq_left rfl]
  let l := α ∘ π
  let y : RGAnchoredPositionTuple n := ⟨fun i => x (π i) - x (π 0), sub_self _⟩
  let χ := renormalizedLatticeCharacter (jetWordMomentum p l) (x (π 0))
  change (if l = J then c * F y else 0) * χ =
    if l = J then (ζ⁻¹ ^ ((n + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder l)⁻¹) * F y * χ else 0
  by_cases hJ : l = J
  · simp only [hJ, ite_true, c]
  · simp only [ite_eq_right hJ, zero_mul]

private theorem sum_markedLabels {H : Type} [Fintype H] {O : H → Type}
    [∀ h, Fintype (O h)] {m n : ℕ} (l : Fin n → JetLeg)
    (F : (h : H) → O h → (Fin (m + n) → JetLeg) → ℂ) :
    (∑ w : (h : H) × (Fin (m + n) → JetLeg) × O h,
      if l = w.2.1 ∘ Fin.natAdd m then F w.1 w.2.2 w.2.1 else 0) =
      ∑ h, ∑ o, ∑ b : Fin m → JetLeg, F h o (Fin.append b l) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  exact sum_appendLabels l (F h o)

private theorem sum_oneStepAlternating {I : Type} [Fintype I] {n : ℕ}
    (F : I → (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    (∑ i, jetKernelOneStepAlternating (F i) α x) =
      jetKernelOneStepAlternating (fun l y => ∑ i, F i l y) α x := by
  unfold jetKernelOneStepAlternating
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl (fun π _ => (Finset.mul_sum ..).symm)

/-- Sum the original complete-label marked kernels after the exact exterior
permutation average. The phase and retained jet units are restored before
averaging, separately at each permuted anchor. -/
theorem wickMarkedRoot_sum_eq_alternating_relative
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ : ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (α : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    (hα : ∀ π : Equiv.Perm (Fin (n + 1)),
      2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (α (π i)).1)) :
    (∑' w : WickMarkedRootIndex a, (wickMarkedRoot g dg s ζ a mask K w).value (n + 1) α x) =
      jetKernelOneStepAlternating (fun l y =>
        (ζ⁻¹ ^ ((n + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹ *
          jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder l)⁻¹) *
          (∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, ∑ o,
            ∑ b : Fin (q + q) → JetLeg,
              wickSineMarkedCompleteCoefficient a h g dg s o mask K (Fin.append b l)
                ⟨fun i => y i - y 0, sub_self _⟩) *
          renormalizedLatticeCharacter (jetWordMomentum p l) (y 0)) α x := by
  have hraw (l : Fin (n + 1) → JetLeg) (y : Fin (n + 1) → Pt) :
      (∑ w : WickMarkedRootIndex a, markedRootOrderedValue a g dg s ζ mask K w l y) =
        (ζ⁻¹ ^ ((n + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹ *
          jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder l)⁻¹) *
          (∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, ∑ o,
            ∑ b : Fin (q + q) → JetLeg,
              wickSineMarkedCompleteCoefficient a h g dg s o mask K (Fin.append b l)
                ⟨fun i => y i - y 0, sub_self _⟩) *
          renormalizedLatticeCharacter (jetWordMomentum p l) (y 0) := by
    let c := ζ⁻¹ ^ ((n + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * ((s : ℂ) ^ jetWordOrder l)⁻¹
    let χ := renormalizedLatticeCharacter (jetWordMomentum p l) (y 0)
    let F (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
        (b : Fin (q + q + (n + 1)) → JetLeg) :=
      wickSineMarkedCompleteCoefficient a h g dg s o mask K b ⟨fun i => y i - y 0, sub_self _⟩
    have hf (w : WickMarkedRootIndex a) : markedRootOrderedValue a g dg s ζ mask K w l y =
        if l = w.2.1 ∘ Fin.natAdd (q + q) then c * F w.1 w.2.2 w.2.1 * χ else 0 := rfl
    simp only [hf, Finset.mul_sum, Finset.sum_mul]
    exact sum_markedLabels l (fun h o b => c * F h o b * χ)
  rw [tsum_fintype]
  have hvalue (w : WickMarkedRootIndex a) := wickMarkedRoot_value_of_supported a g dg s ζ mask K w α x hα
  simp_rw [hvalue]
  rw [sum_oneStepAlternating]
  simp only [hraw]

/-- At a selected nonconstant external degree, the original marked roots
sum to the physical signed Wick differential. The factor for the
outgoing field units is independent of the exterior permutation. -/
theorem wickMarkedRoot_sum_eq_physicalMarks_of_finiteAt
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    {g dg : JetKernelOneStepPairingData p} {κ b s c₁ cΓ c₁' cΓ' : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (T : JetKernelTreeShellControl dg κ s c₁' cΓ') (hb : 0 < b) (ζ : ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ b s)
    (hdeg : ∀ i, 2 ≤ (a.words i).length)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
    (α : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → Pt)
    (hα : ∀ π : Equiv.Perm (Fin (n + 1)),
      2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (α (π i)).1)) :
    (∑' w : WickMarkedRootIndex a, (wickMarkedRoot g dg s ζ a mask K w).value (n + 1) α x) =
      jetKernelOneStepAlternating (fun l y =>
        let c := (((2 * cΓ * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder l
        let A := jetKernelOneStepMaskedInput a mask (fun i => ((K i).rescaleJets s).smul 1)
        let G := jetKernelOneStepUnitPairing s (2 * cΓ) g.value
        let dG := jetKernelOneStepUnitPairing s (2 * cΓ) dg.value
        (ζ⁻¹ ^ ((n + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹) *
          (renormalizedLatticeCharacter (jetWordMomentum p l) (y 0) *
          ((c⁻¹ * jetKernelOneStepDatumNormalization a) *
            ∑' u : Fin (q + q) → JetLeg × Pt, jetWickCompleteSignedMarks a G dG A
              (jetKernelOneStepOccurrences u l (fun i => y i - y 0))))) α x := by
  rw [wickMarkedRoot_sum_eq_alternating_relative a g dg s ζ mask K α x hα]
  congr 1
  funext l y
  let z : RGAnchoredPositionTuple n := ⟨fun i => y i - y 0, sub_self _⟩
  have hh := wickCovarianceMarkedRelative_sum_eq_of_finiteAt a S T hb mask K hK hdeg root pivot hpin l z
  dsimp only at hh ⊢
  rw [show z.val = (fun i => y i - y 0) from rfl] at hh
  rw [hh]
  ring

end TiltedIsing.Impl.RG.Packet3
