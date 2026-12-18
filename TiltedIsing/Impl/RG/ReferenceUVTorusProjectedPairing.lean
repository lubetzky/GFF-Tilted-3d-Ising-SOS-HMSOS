-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredWedgePairing
import Mathlib.Tactic

/-! # Moving the coefficient projection onto complex tests -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Scalar multiplication of a complex measure by a real number commutes with pairing. -/
theorem referenceUV_pair_real_smul_vectorMeasure {X : Type*} [MeasurableSpace X]
    (W : VectorMeasure X ℂ) (T : X → ℂ) (a : ℝ) :
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; (a : ℂ) • W]) =
      (a : ℂ) * ∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; W] := by
  have he : (a : ℂ) • W = a • W := by
    ext s hs
    simp only [smul_apply, smul_eq_mul, Complex.real_smul]
  rw [he, VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]

/-- Pull each signed permutation pushforward back to the test. The argument
permutes chirality labels and the pin together with the coordinates. -/
theorem referenceUV_symmetrizeCoefficient_pair_complex {f q : ℕ}
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j, IsFiniteMeasure (W χ α j).variation)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ y, ‖T y‖ ≤ K) :
    (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_symmetrizeCoefficient W χ α j]) =
      ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          let e := p.sumCongr t
          (p.sign : ℂ) * ∫ᵛ y, T (y ∘ e) ∂[ContinuousLinearMap.mul ℝ ℂ;
            W (χ ∘ t.symm) (α ∘ p.symm) (e j)] := by
  classical
  let F (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q))
      (y : (Fin f ⊕ Fin q) → ℝ × ℝ) := y ∘ p.sumCongr t
  let V (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j)
  let A (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    (p.sign : ℂ) • (V p t).map (F p t)
  have hA (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : (A p t).Integrable T := by
    have : IsFiniteMeasure (V p t).variation := hW _ _ _
    have : IsFiniteMeasure (A p t).variation := by unfold A; infer_instance
    exact Integrable.of_bound hT.aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  change (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ;
    ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ • ∑ p, ∑ t, A p t]) = _
  rw [show ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ =
    (((f.factorial : ℝ) * (q.factorial : ℝ))⁻¹ : ℝ) by
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast], referenceUV_pair_real_smul_vectorMeasure]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
  apply congrArg (fun z : ℂ => ((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * z)
  rw [VectorMeasure.integral_finsetSum_vectorMeasure
    (fun p _ => VectorMeasure.Integrable.finsetSum_vectorMeasure (fun t _ => hA p t))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun t _ => hA p t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have : IsFiniteMeasure (V p t).variation := hW _ _ _
  have hF : Measurable (F p t) :=
    Measurable.of_eval fun i => measurable_pi_apply (p.sumCongr t i)
  have hi : (V p t).Integrable (T ∘ F p t) :=
    Integrable.of_bound (hT.comp hF).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun y => hK (F p t y))
  change (∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; (p.sign : ℂ) • (V p t).map (F p t)]) = _
  rw [show (p.sign : ℂ) = (((p.sign : ℤ) : ℝ) : ℂ) by norm_cast,
    referenceUV_pair_real_smul_vectorMeasure, VectorMeasure.integral_map hF hT.aestronglyMeasurable hi]

/-- A fermion permutation contributes its exterior sign and a source
permutation relabels the source tests. -/
theorem referenceUV_exteriorCoefficientTest_permute {f q d : ℕ}
    (u : Finset (Fin (2*d))) (α : Fin f → Bool × Bool)
    (Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d) (φ : Fin q → ℝ × ℝ → ℂ)
    (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q))
    (y : (Fin f ⊕ Fin q) → ℝ × ℝ) :
    referenceUV_exteriorCoefficientTest u α Q φ (y ∘ p.sumCongr t) =
      (p.sign : ℂ) *
        referenceUV_exteriorCoefficientTest u (α ∘ p.symm) Q (φ ∘ t.symm) y := by
  have hs : (∏ i, φ i (y (.inr (t i)))) = ∏ i, (φ ∘ t.symm) i (y (.inr i)) :=
    Fintype.prod_equiv t _ _ (fun i => by simp)
  let z : Fin f → GeneratorSpace d := fun i => Q ((α ∘ p.symm) i) (y (.inl i))
  have he : (fun i => Q (α i) ((y ∘ p.sumCongr t) (.inl i))) = z ∘ p := by
    funext i
    simp [z]
  let A := ((monomialBasis d).coord u).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ f)
  change (∏ i, φ i (y (.inr (t i)))) * A
    (fun i => Q (α i) ((y ∘ p.sumCongr t) (.inl i))) = (p.sign : ℂ) *
      ((∏ i, (φ ∘ t.symm) i (y (.inr i))) * A z)
  rw [he, A.map_perm, hs]
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
  ring

/-- Summing exterior pairings over words cancels the two fermion signs.
Only the average over the source relabelings remains. -/
theorem referenceUV_symmetrizeCoefficient_pair_exterior {f q d : ℕ}
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j, IsFiniteMeasure (W χ α j).variation)
    (hanchor : ∀ χ α i j, W χ α i = W χ α j)
    (χ : Fin q → Bool) (j : Fin f ⊕ Fin q)
    (u : Finset (Fin (2*d))) (Q : Bool × Bool → ℝ × ℝ → GeneratorSpace d)
    (φ : Fin q → ℝ × ℝ → ℂ)
    (hT : ∀ α : Fin f → Bool × Bool, Measurable (referenceUV_exteriorCoefficientTest u α Q φ))
    (hB : ∀ α : Fin f → Bool × Bool,
      ∃ K : ℝ, ∀ y, ‖referenceUV_exteriorCoefficientTest u α Q φ y‖ ≤ K) :
    (∑ α, ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q φ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_symmetrizeCoefficient W χ α j]) =
    (q.factorial : ℂ)⁻¹ * ∑ t : Equiv.Perm (Fin q), ∑ α,
      ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; W (χ ∘ t.symm) α ((Equiv.refl _).sumCongr t j)] := by
  classical
  have hpull (α : Fin f → Bool × Bool) :=
    referenceUV_symmetrizeCoefficient_pair_complex W hW χ α j
      (referenceUV_exteriorCoefficientTest u α Q φ) (hT α) (Classical.choose (hB α))
      (Classical.choose_spec (hB α))
  let A (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) (α : Fin f → Bool × Bool) :=
    ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) y
      ∂[ContinuousLinearMap.mul ℝ ℂ; W (χ ∘ t.symm) α (p.sumCongr t j)]
  have hsign (p : Equiv.Perm (Fin f)) : (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
  have hterm (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q))
      (α : Fin f → Bool × Bool) :
      (p.sign : ℂ) * (∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q φ
        (y ∘ p.sumCongr t) ∂[ContinuousLinearMap.mul ℝ ℂ;
          W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j)]) = A p t (α ∘ p.symm) := by
    simp_rw [referenceUV_exteriorCoefficientTest_permute]
    have hcast : (p.sign : ℂ) = (((p.sign : ℤ) : ℝ) : ℂ) := by norm_cast
    have hi := VectorMeasure.integral_fun_smul (W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j))
      (ContinuousLinearMap.mul ℝ ℂ) ((p.sign : ℤ) : ℝ)
      (referenceUV_exteriorCoefficientTest u (α ∘ p.symm) Q (φ ∘ t.symm))
    simp only [Complex.real_smul, ← hcast] at hi
    rw [hi, ← mul_assoc, hsign, one_mul]
  simp_rw [hpull, hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hperm (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      (∑ α, A p t (α ∘ p.symm)) = ∑ α, A p t α :=
    Fintype.sum_equiv (Equiv.arrowCongr p (Equiv.refl (Bool × Bool))) _ _ (fun _ => rfl)
  simp_rw [show ∀ p : Equiv.Perm (Fin f), (∑ α, ∑ t : Equiv.Perm (Fin q),
    A p t (α ∘ p.symm)) = ∑ t : Equiv.Perm (Fin q), ∑ α, A p t α from fun p => by
      rw [Finset.sum_comm]; simp_rw [hperm]]
  have hpin (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) (α : Fin f → Bool × Bool) :
      A p t α = A 1 t α := by
    unfold A
    rw [hanchor (χ ∘ t.symm) α (p.sumCongr t j) ((1 : Equiv.Perm (Fin f)).sumCongr t j)]
  simp_rw [hpin]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (f.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero f
  simp only [Equiv.Perm.one_def, A]
  field_simp

/-- The coefficient projection makes the pushed-forward family
equivariant under source permutations and alternating under fermion
permutations, with the pin transported to the new coordinate. -/
theorem referenceUV_symmetrizeCoefficient_map_permute {f q : ℕ}
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
    referenceUV_symmetrizeCoefficient W (χ ∘ t) (α ∘ p) ((p.sumCongr t).symm j) =
      (p.sign : ℂ) • (referenceUV_symmetrizeCoefficient W χ α j).map
        (fun y => y ∘ p.sumCongr t) := by
  classical
  let F := fun (a : Equiv.Perm (Fin f)) (b : Equiv.Perm (Fin q))
    (y : (Fin f ⊕ Fin q) → ℝ × ℝ) => y ∘ a.sumCongr b
  have hF (a : Equiv.Perm (Fin f)) (b : Equiv.Perm (Fin q)) : Measurable (F a b) :=
    Measurable.of_eval fun i => measurable_pi_apply (a.sumCongr b i)
  unfold referenceUV_symmetrizeCoefficient
  rw [VectorMeasure.map_smul, smul_comm]
  congr 1
  change _ = (p.sign : ℂ) • VectorMeasure.mapGm (F p t) _
  simp only [map_sum, VectorMeasure.mapGm_apply, VectorMeasure.map_smul, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight p).symm
  intro a'
  apply Fintype.sum_equiv (Equiv.mulRight t).symm
  intro b'
  obtain ⟨a, rfl⟩ := (Equiv.mulRight p).surjective a'
  obtain ⟨b, rfl⟩ := (Equiv.mulRight t).surjective b'
  simp only [Equiv.symm_apply_apply]
  change (Equiv.Perm.sign (a * p) : ℂ) •
    (W ((χ ∘ t) ∘ (b * t).symm) ((α ∘ p) ∘ (a * p).symm)
        ((a * p).sumCongr (b * t) ((p.sumCongr t).symm j))).map (F (a * p) (b * t)) =
    (p.sign : ℂ) • (a.sign : ℂ) •
      ((W (χ ∘ b.symm) (α ∘ a.symm) (a.sumCongr b j)).map (F a b)).map (F p t)
  have hχ : (χ ∘ t) ∘ (b * t).symm = χ ∘ b.symm := by
    funext i
    simp [Equiv.Perm.mul_def]
  have hα : (α ∘ p) ∘ (a * p).symm = α ∘ a.symm := by
    funext i
    simp [Equiv.Perm.mul_def]
  have hc : (a * p).sumCongr (b * t) =
      (p.sumCongr t).trans (a.sumCongr b) := by
    ext i
    cases i <;> rfl
  have hj : ((a * p).sumCongr (b * t)) ((p.sumCongr t).symm j) = a.sumCongr b j := by
    rw [hc, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [hχ, hα, hj, smul_smul, Equiv.Perm.sign_mul]
  push_cast
  rw [mul_comm (a.sign : ℂ)]
  congr 1
  ext S hS
  rw [VectorMeasure.map_apply _ (hF _ _) hS, VectorMeasure.map_apply _ (hF _ _) hS,
    VectorMeasure.map_apply _ (hF _ _) (hF p t hS)]
  congr 1
  ext x
  change F (a * p) (b * t) x ∈ S ↔ F p t (F a b x) ∈ S
  rw [show F (a * p) (b * t) x = F p t (F a b x) from by funext i; exact congrArg x (Equiv.congr_fun hc i)]

/-- The signed permutation average of finite measures has finite variation. -/
theorem referenceUV_symmetrizeCoefficient_finiteVariation {f q : ℕ}
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j, IsFiniteMeasure (W χ α j).variation)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_symmetrizeCoefficient W χ α j).variation := by
  unfold referenceUV_symmetrizeCoefficient
  let A (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    (p.sign : ℂ) • (W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j)).map (fun x => x ∘ p.sumCongr t)
  have hA (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) : IsFiniteMeasure (A p t).variation := by
    let V := W (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j)
    let F := fun (x : (Fin f ⊕ Fin q) → ℝ × ℝ) => x ∘ p.sumCongr t
    letI : IsFiniteMeasure V.variation := hW _ _ _
    letI : IsFiniteMeasure (V.map F).variation := inferInstance
    change IsFiniteMeasure (((p.sign : ℂ) • V.map F).variation)
    infer_instance
  have hsum (I : Type) (s : Finset I)
      (a : I → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
      (ha : ∀ i ∈ s, IsFiniteMeasure (a i).variation) :
      IsFiniteMeasure (∑ i ∈ s, a i).variation := by
    have : IsFiniteMeasure (∑ i ∈ s, (a i).variation) := by
      constructor
      rw [Measure.finsetSum_apply]
      exact ENNReal.sum_lt_top.mpr fun i hi => (ha i hi).measure_univ_lt_top
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s a)
  let B (p : Equiv.Perm (Fin f)) := ∑ t, A p t
  have hB (p : Equiv.Perm (Fin f)) : IsFiniteMeasure (B p).variation :=
    hsum _ Finset.univ (A p) fun t _ => hA p t
  letI : IsFiniteMeasure (∑ p, B p).variation := hsum _ Finset.univ B fun p _ => hB p
  change IsFiniteMeasure
    ((((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ • ∑ p, B p).variation)
  infer_instance

/-- Permutation averaging preserves independence of the pin. -/
theorem referenceUV_symmetrizeCoefficient_anchor_eq {f q : ℕ}
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j k, W χ α j = W χ α k)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j k : Fin f ⊕ Fin q) :
    referenceUV_symmetrizeCoefficient W χ α j = referenceUV_symmetrizeCoefficient W χ α k := by
  unfold referenceUV_symmetrizeCoefficient
  congr 1
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  rw [hW (χ ∘ t.symm) (α ∘ p.symm) (p.sumCongr t j) (p.sumCongr t k)]

end TiltedIsing.Impl.RG
