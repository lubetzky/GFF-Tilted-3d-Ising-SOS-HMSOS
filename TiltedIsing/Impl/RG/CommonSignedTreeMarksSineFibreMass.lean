-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineLabelMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineOccurrenceFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineOccurrenceMass

import TiltedIsing.Impl.RG.CommonSignedTreeMarksWickJetTransport
import Mathlib.Tactic

/-! # Bounding the actual complete-label marked sine fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The signed fibre uses the original child mask and the rescaled
pairing on the actual displaced sites. The mark is fixed while summing
over all simultaneous sine displacements of the children. -/
@[expose] noncomputable def wickSineJetMarkedFibre
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (s : ℝ)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (x : {x : Fin (r + 1) → Pt // x root = 0})
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)) : ℂ :=
  let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
  let C₁ (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let C₂ (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
  ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
    let z := ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val
    jetKernelOneStepInputProduct d M z * wickHistoryMarkedOccurrence d h
      (fun i j => jetKernelOneStepJetPairing s g.value (z (C₁ i)) (z (C₂ j)))
      (fun i j => jetKernelOneStepJetPairing s dg.value (z (C₁ i)) (z (C₂ j))) o

/-- The centered positive mass bounds the actual marked fibres, with
moduli taken after grouping signed displacements at each distinguished
occurrence and before summing over the occurrences. -/
theorem wickSineJetMarkedFibre_mass_le_centered
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} {s : ℝ} (hs : 0 < s)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (x : {x : Fin (r + 1) → Pt // x root = 0})
    (α : Fin (q + q + (n + 1)) → JetLeg) (N : ℕ)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient)
    (htags : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let u : WickCenteredCoordinates d root (wickSinePivot L pivot) := ((fun i => (y i).val), x)
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt)
      d root (wickSinePivot L pivot)).symm u).val
    (fun j => (z j).1) = α →
    (∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ N) *
      ‖wickSineJetMarkedFibre s d h g dg mask K L root pivot y x o‖ₑ) ≤
      wickSineLabelledCenteredMarkMass s d h g dg mask K L root pivot α N u := by
  intro u z hα
  let C₁ (i : Fin q) := Fin.castAdd (n + 1) (Fin.castAdd q i)
  let C₂ (j : Fin q) := Fin.castAdd (n + 1) (Fin.natAdd q j)
  let α₁ := α ∘ C₁
  let α₂ := α ∘ C₂
  let order := jetWordOrder α₁ + jetWordOrder α₂
  let factor : ℂ := ((s : ℂ) ^ order)⁻¹
  let mask' := wickCompleteLabelMask d mask α
  let M := jetKernelOneStepMaskedInput d mask' (fun i => (K i).rescaleJets s)
  let Q i := wickSineCenteredInput s mask' K (L i) (pivot i) (y i).val
  let l i k := (z ((d.words i).get k)).1
  let A i := (L i).elim (M i (l i) (fun k => (z ((d.words i).get k)).2))
    (fun leaf => if mask' i (l i) then leaf.amplitude else 0)
  let E (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    sineWickCovariance G (wickSineAxis L (C₁ i)) (wickSineAxis L (C₂ j)) (z (C₁ i)) (z (C₂ j))
  have ht i leaf (hi : L i = some leaf) :
      (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero := by
    simp_rw [congrFun hα]
    exact htags i leaf hi
  have hF o : wickSineJetMarkedFibre s d h g dg mask K L root pivot y x o =
      factor * ((∏ i, A i) * wickHistoryMarkedOccurrence d h (E g.value) (E dg.value) o) := by
    rw [← wickHistoryMarkedOccurrence_sum_spatialSineFibre d s h mask' K L g.value dg.value
      o root pivot y x hK ht]
    unfold wickSineJetMarkedFibre
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    let v := ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val
    have hv : (fun j => (v j).1) = α := by
      dsimp only [v]
      rw [wickSineSpatialSupportEquiv_symm_sites L root pivot y b x]
      exact hα
    have hu : jetWordOrder (fun i => (v (C₁ i)).1) +
        jetWordOrder (fun j => (v (C₂ j)).1) = order := by
      simp_rw [congrFun hv]
      rfl
    have he := wickHistoryMarkedOccurrence_jetPairing_of_labels d h g.value dg.value s
      (fun i => v (C₁ i)) (fun j => v (C₂ j)) o
    dsimp only at he
    rw [hu] at he
    change _ * wickHistoryMarkedOccurrence d h
      (fun i j => jetKernelOneStepJetPairing s g.value (v (C₁ i)) (v (C₂ j)))
      (fun i j => jetKernelOneStepJetPairing s dg.value (v (C₁ i)) (v (C₂ j))) o =
      factor * (jetKernelOneStepInputProduct d M v * _)
    rw [he, wickCompleteLabelMask_inputProduct_of_labels d mask α (fun i => (K i).rescaleJets s) v hv]
    dsimp only [factor]
    ac_rfl
  have hA i : ‖A i‖ = ‖Q i‖ :=
    wickSineCenteredInput_norm_eq_of_spatial s mask' K L root pivot y x i (ht i)
  have hf : ‖factor‖ₑ = ENNReal.ofReal (s ^ order)⁻¹ := by
    rw [← ofReal_norm, show ‖factor‖ = (s ^ order)⁻¹ by
      dsimp only [factor]; rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]]
  have hp : ‖∏ i, A i‖ₑ = ENNReal.ofReal (∏ i, ‖Q i‖) := by
    rw [← ofReal_norm, norm_prod]
    simp_rw [hA]
  have hterms o : ENNReal.ofReal ((4 / 5 : ℝ) ^ N) *
      ‖wickSineJetMarkedFibre s d h g dg mask K L root pivot y x o‖ₑ =
      (ENNReal.ofReal (s ^ order)⁻¹ * ENNReal.ofReal (∏ i, ‖Q i‖)) *
        (ENNReal.ofReal ((4 / 5 : ℝ) ^ N) * ‖wickHistoryMarkedOccurrence d h (E g.value) (E dg.value) o‖ₑ) := by
    rw [hF, enorm_mul, enorm_mul, hf, hp]
    ac_rfl
  simp_rw [hterms]
  rw [← Finset.mul_sum]
  have hdom := wickHistoryMarkedOccurrence_mass_le d h (E g.value) (E dg.value) N
  refine (mul_le_mul_right hdom _).trans_eq ?_
  have hEz (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
      E G = fun i j =>
        sineWickCovariance G (wickSineAxis L (C₁ i)) (wickSineAxis L (C₂ j))
          (α₁ i, (z (C₁ i)).2) (α₂ j, (z (C₂ j)).2) := by
    ext i j
    exact congrArg₂ (sineWickCovariance G _ _) (Prod.ext (congrFun hα _) rfl)
      (Prod.ext (congrFun hα _) rfl)
  rw [hEz g.value, hEz dg.value, mul_assoc]
  rfl

end TiltedIsing.Impl.RG.Packet3
