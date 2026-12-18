-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory

/-! # Signed receiving factors on the original jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge
open scoped Classical Matrix

/-- Extract the ordered receiving factors of one signed row before
Fourier emission. The permutation acts on the emitting occurrence
indices, while each queried section slot keeps both its jet and its
position. Coincident occurrences still have distinct indices. -/
theorem uvFieldSection_word_eq_signed_receivingFactors
    {V : Finset Pt} {m n : ℕ} (ix : Fin m ≃ JetLeg × V)
    (word : Fin n → JetLeg × V) (v : Fin n → GeneratorSpace m) (factor : ℂ) :
    let L := LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix)
    uvFieldSectionCoefficientTest word
      (ExteriorAlgebra.map L (factor • ExteriorAlgebra.ιMulti ℂ n v)) =
      ∑ σ : Equiv.Perm (Fin n), (factor * (σ.sign : ℂ)) *
        ∏ j, v (σ j) (uvResidualSectionSlot ix (word j)) := by
  intro L
  rw [map_smul, map_smul, ExteriorAlgebra.map_apply_ιMulti,
    uvFieldSectionCoefficientTest, ExteriorAlgebra.liftAlternating_apply_ιMulti, dite_eq_left rfl]
  change factor * (Matrix.of fun i j => v i (uvResidualSectionSlot ix (word j))).det = _
  rw [Matrix.det_apply', Finset.mul_sum]
  simp only [Matrix.of_apply, mul_assoc]

private theorem uvFieldSection_wordVector_coordinate
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (u : JetLeg × V) (j : Fin m) (c : Fin 2) :
    physicalTorusOuterWordVector (j,c) (uvResidualSectionSlot ix u) =
      if (c = 0 ↔ u.1.1.val % 2 ≠ 0) ∧ j = ix.symm u then 1 else 0 := by
  let b (i : Fin m) : Fin (2*m) := i.castLE (by omega)
  let w (i : Fin m) : Fin (2*m) := ⟨m+i.val, by omega⟩
  have hb (i j : Fin m) : b i = b j ↔ i = j := by simp [b]
  have hw (i j : Fin m) : w i = w j ↔ i = j := by simp [w, Fin.ext_iff]
  have hbw (i j : Fin m) : b i ≠ w j := by
    intro h
    have hv := congrArg Fin.val h
    change i.val = m+j.val at hv
    omega
  have hwb (i j : Fin m) : w i ≠ b j := (hbw j i).symm
  by_cases hc : c = 0
  · rw [physicalTorusOuterWordVector, ite_eq_left hc, uvResidualSectionSlot]
    by_cases hu : u.1.1.val % 2 = 0
    · rw [ite_eq_left hu]
      change (Pi.single (w j) 1 : GeneratorSpace m) (b (ix.symm u)) = _
      simp [hbw, hc, hu]
    · rw [ite_eq_right hu]
      change (Pi.single (w j) 1 : GeneratorSpace m) (w (ix.symm u)) = _
      simp [Pi.single_apply, hw, hc, hu, eq_comm]
  · rw [physicalTorusOuterWordVector, ite_eq_right hc, uvResidualSectionSlot]
    by_cases hu : u.1.1.val % 2 = 0
    · rw [ite_eq_left hu]
      change (Pi.single (b j) 1 : GeneratorSpace m) (b (ix.symm u)) = _
      simp [Pi.single_apply, hb, hc, hu, eq_comm]
    · rw [ite_eq_right hu]
      change (Pi.single (b j) 1 : GeneratorSpace m) (w (ix.symm u)) = _
      simp [hwb, hc, hu]

private theorem uvFieldSection_colourMap_coordinate
    {V : Finset Pt} {n m : ℕ} (ix : Fin m ≃ JetLeg × V) (u : JetLeg × V)
    (B W : Fin n → Fin m → ℂ) (RB RW : Fin m → Fin m → ℂ)
    (p : Fin n × Fin 2) :
    firstStepGaussianLinearGeneratorMap RB RW
      (firstStepGaussianLinearGeneratorMap B W (physicalTorusOuterWordVector p))
      (uvResidualSectionSlot ix u) =
      if (p.2 = 0 ↔ u.1.1.val % 2 ≠ 0) then
        if p.2 = 0 then ∑ j, W p.1 j * RW j (ix.symm u)
        else ∑ j, B p.1 j * RB j (ix.symm u)
      else 0 := by
  by_cases hc : p.2 = 0
  · rw [physicalTorusOuterWordVector, ite_eq_left hc, firstStepGaussianLinearGeneratorMap_white]
    simp only [map_sum, map_smul, firstStepGaussianLinearGeneratorMap_white, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have h (j : Fin m) := uvFieldSection_wordVector_coordinate ix u j 0
    simp only [physicalTorusOuterWordVector, ite_true, true_iff] at h
    simp_rw [h]
    by_cases hu : u.1.1.val % 2 = 0 <;>
      simp [hc, hu]
  · rw [physicalTorusOuterWordVector, ite_eq_right hc, firstStepGaussianLinearGeneratorMap_black]
    simp only [map_sum, map_smul, firstStepGaussianLinearGeneratorMap_black, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have h (j : Fin m) := uvFieldSection_wordVector_coordinate ix u j 1
    have h₁ : (1 : Fin 2) ≠ 0 := by decide
    simp only [physicalTorusOuterWordVector, h₁, ite_false, false_iff, not_not] at h
    simp_rw [h]
    by_cases hu : u.1.1.val % 2 = 0 <;>
      simp [hc, hu]

/-- Apply the section test to an original native emitting word after
section absorption. Each factor retains the queried derivative-labelled
section index and reads the appropriate row of the absorbed map.
The exterior permutation is the only sign added to the history's
original signed multiplier. -/
theorem uvFieldSection_absorbedOuterWord_eq_receivingFactors
    {V : Finset Pt} {n m d : ℕ} (ix : Fin m ≃ JetLeg × V)
    (p : Fin d → Fin n × Fin 2) (word : Fin d → JetLeg × V)
    (B W : Fin n → Fin m → ℂ) (C J : Matrix (Fin m) (Fin m) ℂ) (factor : ℂ) :
    let RB := (1 + C * J.transpose)⁻¹
    let RW := (1 + J.transpose * C).transpose⁻¹
    let v j := firstStepGaussianLinearGeneratorMap RB RW
      (firstStepGaussianLinearGeneratorMap B W (physicalTorusOuterWordVector (p j)))
    let L := LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix)
    let receive (a : Fin n × Fin 2) (u : JetLeg × V) :=
      if (a.2 = 0 ↔ u.1.1.val % 2 ≠ 0) then
        if a.2 = 0 then ∑ j, W a.1 j * RW j (ix.symm u)
        else ∑ j, B a.1 j * RB j (ix.symm u)
      else 0
    uvFieldSectionCoefficientTest word
      (ExteriorAlgebra.map L (factor • ExteriorAlgebra.ιMulti ℂ d v)) =
      ∑ σ : Equiv.Perm (Fin d), (factor * (σ.sign : ℂ)) *
        ∏ j, receive (p (σ j)) (word j) := by
  intro RB RW v L receive
  rw [uvFieldSection_word_eq_signed_receivingFactors]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  exact uvFieldSection_colourMap_coordinate ix _ B W (fun i j => RB i j) (fun i j => RW i j) _

end TiltedIsing.Impl.RG.Packet3
