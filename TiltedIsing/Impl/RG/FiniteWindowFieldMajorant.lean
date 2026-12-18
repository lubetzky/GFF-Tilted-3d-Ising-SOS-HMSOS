-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
public import TiltedIsing.Impl.RG.FiniteWindowHistory
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Tactic

/-! # Field readout of the finite-window coefficient measure

The finite Fourier fields are bounded coordinatewise in their Grassmann generators. The exterior
word estimate then bounds a selected coefficient by the field-coordinate mass, after which the two
spatial integrals and the vector-measure pairing contribute only fixed window factors (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Weak51.FiniteWindow
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private noncomputable def packet9SeedBasis (n : ℕ) :
    Module.Basis (Finset (Fin n)) ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin n))

private theorem packet9SeedBasisWordCoordNorm {n t : ℕ}
    (f : Fin t → Fin n) (U : Finset (Fin n)) :
    ‖(packet9SeedBasis n).coord U
      (ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin n)) ∘ f))‖ ≤
      if U = Finset.univ.image f then 1 else 0 := by
  classical
  by_cases hinj : Function.Injective f
  · have hcard : (Finset.univ.image f).card = t := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let σ : Equiv.Perm (Fin t) :=
      (Finset.orderIsoOfFin (Finset.univ.image f) hcard).toEquiv.trans
        ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective f hinj).symm)
    have hword : ExteriorAlgebra.ιMulti ℂ t
        (((Pi.basisFun ℂ (Fin n)) ∘ f) ∘ σ) =
          packet9SeedBasis n (Finset.univ.image f) := by
      rw [packet9SeedBasis, ExteriorAlgebra.basis_apply_ofCard
        (Pi.basisFun ℂ (Fin n)) hcard, ExteriorAlgebra.ιMulti_family,
        Function.comp_assoc]
      apply congrArg (fun v : Fin t → (Fin n → ℂ) => ExteriorAlgebra.ιMulti ℂ t v)
      funext i
      apply congrArg ((Pi.basisFun ℂ (Fin n)) : Fin n → (Fin n → ℂ))
      simp [σ, Equiv.apply_ofInjective_symm]
      try rfl
    rw [AlternatingMap.map_perm] at hword
    have hword' : (σ.sign : ℂ) • ExteriorAlgebra.ιMulti ℂ t
        ((Pi.basisFun ℂ (Fin n)) ∘ f) = packet9SeedBasis n (Finset.univ.image f) := by
      simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using hword
    have hcoord := congrArg (fun z => ‖(packet9SeedBasis n).coord U z‖) hword'
    simp only [map_smul, norm_smul, TiltedIsing.Impl.RG.firstTree_unitSign_norm,
      one_mul] at hcoord
    rw [hcoord]
    by_cases hU : U = Finset.univ.image f
    · subst U
      simp
    · simp [hU, Ne.symm hU]
  · have hzero : ExteriorAlgebra.ιMulti ℂ t
        ((Pi.basisFun ℂ (Fin n)) ∘ f) = 0 :=
      ExteriorAlgebra.ιMulti_eq_zero_of_not_inj (fun h => hinj (Function.Injective.of_comp h))
    rw [hzero, map_zero, norm_zero]
    split_ifs <;> positivity

private theorem packet9SeedBasisWordCoordBound {n t : ℕ}
    (e : Fin t → (Fin n → ℂ)) (U : Finset (Fin n)) :
    ‖(packet9SeedBasis n).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ ≤
      ∑ f : Fin t → Fin n, (∏ i, ‖e i (f i)‖) *
        (if U = Finset.univ.image f then 1 else 0) := by
  classical
  have he : ∀ i, e i = ∑ k : Fin n, e i k • (Pi.basisFun ℂ (Fin n)) k := by
    intro i
    exact ((Pi.basisFun ℂ (Fin n)).sum_repr (e i)).symm
  have hexpand : ExteriorAlgebra.ιMulti ℂ t e =
      ∑ f : Fin t → Fin n, (∏ i, e i (f i)) •
        ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin n)) ∘ f) := by
    have hfun : e = fun i => ∑ k : Fin n, e i k • (Pi.basisFun ℂ (Fin n)) k := by
      funext i
      exact he i
    conv_lhs => rw [hfun]
    change (ExteriorAlgebra.ιMulti ℂ t).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro f hf
    exact (ExteriorAlgebra.ιMulti ℂ t).toMultilinearMap.map_smul_univ
      (fun i => e i (f i)) (fun i => (Pi.basisFun ℂ (Fin n)) (f i))
  rw [hexpand, map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro f hf
  simp only [map_smul, norm_smul, norm_prod]
  exact mul_le_mul_of_nonneg_left (packet9SeedBasisWordCoordNorm f U)
    (Finset.prod_nonneg (fun i hi => norm_nonneg _))

private theorem packet9SeedBasisWordProductBound {n t : ℕ}
    (e : Fin t → (Fin n → ℂ)) (U : Finset (Fin n)) :
    ‖(packet9SeedBasis n).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ ≤
      ∏ i, ∑ j : Fin n, ‖e i j‖ := by
  calc
    _ ≤ ∑ f : Fin t → Fin n, (∏ i, ‖e i (f i)‖) *
        (if U = Finset.univ.image f then 1 else 0) :=
      packet9SeedBasisWordCoordBound e U
    _ ≤ ∑ f : Fin t → Fin n, ∏ i, ‖e i (f i)‖ := by
      apply Finset.sum_le_sum
      intro f hf
      by_cases h : U = Finset.univ.image f
      · simp [h]
      · simp [h]
        positivity
    _ = ∏ i, ∑ j : Fin n, ‖e i j‖ := by
      rw [Fintype.prod_sum]

private theorem packet9SeedBasisWordCoord_expansion {n t : ℕ}
    (e : Fin t → Fin n → ℂ) (U : Finset (Fin n)) :
    (packet9SeedBasis n).coord U (ExteriorAlgebra.ιMulti ℂ t e) =
      ∑ f : Fin t → Fin n, (∏ i, e i (f i)) *
        (packet9SeedBasis n).coord U
          (ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin n)) ∘ f)) := by
  classical
  have he : ∀ i, e i = ∑ k : Fin n, e i k • (Pi.basisFun ℂ (Fin n)) k := by
    intro i
    exact ((Pi.basisFun ℂ (Fin n)).sum_repr (e i)).symm
  have hexpand : ExteriorAlgebra.ιMulti ℂ t e =
      ∑ f : Fin t → Fin n, (∏ i, e i (f i)) •
        ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin n)) ∘ f) := by
    have hfun : e = fun i => ∑ k : Fin n, e i k • (Pi.basisFun ℂ (Fin n)) k := by
      funext i
      exact he i
    conv_lhs => rw [hfun]
    change (ExteriorAlgebra.ιMulti ℂ t).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro f hf
    exact (ExteriorAlgebra.ιMulti ℂ t).toMultilinearMap.map_smul_univ
      (fun i => e i (f i)) (fun i => (Pi.basisFun ℂ (Fin n)) (f i))
  rw [hexpand, map_sum]
  apply Finset.sum_congr rfl
  intro f hf
  simp only [map_smul, smul_eq_mul]

private noncomputable def packet9NativeFieldVector (c B : ℝ) (a : Bool × Bool)
    (x : ℝ × ℝ) : Fin (4 * irDim c B) → ℂ :=
  ((B : ℂ)⁻¹ ^ 2) • ∑ n ∈ (irModes c B).attach,
    Complex.exp ((if a.2 then -Complex.I else Complex.I) *
      (dot (adaptedMode B n.1) x : ℂ)) •
      Pi.single (TwoBlock.phiIdx (irEquiv c B (n, if a.1 then (1 : ℤˣ) else -1)) (!a.2)) 1

private theorem packet9NativeField_eq_generator (c B : ℝ) (a : Bool × Bool)
    (x : ℝ × ℝ) :
    field c B a x = ExteriorAlgebra.ι ℂ (packet9NativeFieldVector c B a x) := by
  classical
  rw [field, packet9NativeFieldVector, map_smul, map_sum, ← Finset.sum_attach]
  apply congrArg
  apply Finset.sum_congr rfl
  intro n hn
  simp [GMT20Parameters.phiMode, TwoBlock.phi, TwoBlock.gen]

private theorem packet9NativeFieldProduct_coordinate_continuous (w : Window) (B : ℝ)
    (f : ℕ) (β : Fin f → Bool × Bool)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) :
    Continuous (fun p : (ℝ × ℝ) × Pos f 0 =>
      (basis (irDim (packet7InitialRadius w.D) B)).repr
        ((List.ofFn fun i => field (packet7InitialRadius w.D) B (β i)
          (p.2 (.inl i) + p.1)).prod) S) := by
  classical
  let n : ℕ := 4 * irDim (packet7InitialRadius w.D) B
  let e : (ℝ × ℝ) × Pos f 0 → Fin f → Fin n → ℂ := fun p i =>
    packet9NativeFieldVector (packet7InitialRadius w.D) B (β i)
      (p.2 (.inl i) + p.1)
  have he (i : Fin f) : Continuous (fun p => e p i) := by
    dsimp [e]
    unfold packet9NativeFieldVector
    fun_prop [dot]
  have heCoord (i : Fin f) (j : Fin n) : Continuous (fun p => e p i j) :=
    (continuous_apply j).comp (he i)
  have hword (p : (ℝ × ℝ) × Pos f 0) :
      (List.ofFn fun i => field (packet7InitialRadius w.D) B (β i)
        (p.2 (.inl i) + p.1)).prod = ExteriorAlgebra.ιMulti ℂ f (e p) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    have hfun : (fun i => field (packet7InitialRadius w.D) B (β i)
        (p.2 (.inl i) + p.1)) = fun i => ExteriorAlgebra.ι ℂ (e p i) := by
      funext i
      exact packet9NativeField_eq_generator _ _ _ _
    exact congrArg (fun g => (List.ofFn g).prod) hfun
  have hcoord (p : (ℝ × ℝ) × Pos f 0) :
      (basis (irDim (packet7InitialRadius w.D) B)).repr
        ((List.ofFn fun i => field (packet7InitialRadius w.D) B (β i)
          (p.2 (.inl i) + p.1)).prod) S =
        ∑ g : Fin f → Fin n, (∏ i, e p i (g i)) *
          (packet9SeedBasis n).coord S
            (ExteriorAlgebra.ιMulti ℂ f ((Pi.basisFun ℂ (Fin n)) ∘ g)) := by
    rw [hword p]
    change (packet9SeedBasis n).coord S (ExteriorAlgebra.ιMulti ℂ f (e p)) = _
    exact packet9SeedBasisWordCoord_expansion (e p) S
  rw [show (fun p : (ℝ × ℝ) × Pos f 0 =>
      (basis (irDim (packet7InitialRadius w.D) B)).repr
        ((List.ofFn fun i => field (packet7InitialRadius w.D) B (β i)
          (p.2 (.inl i) + p.1)).prod) S) =
      fun p => ∑ g : Fin f → Fin n, (∏ i, e p i (g i)) *
        (packet9SeedBasis n).coord S
          (ExteriorAlgebra.ιMulti ℂ f ((Pi.basisFun ℂ (Fin n)) ∘ g)) from by
        funext p
        exact hcoord p]
  apply continuous_finsetSum
  intro g hg
  apply Continuous.mul
  · apply continuous_finsetProd
    intro i hi
    exact heCoord i (g i)
  · exact continuous_const

private theorem packet9NativeFieldVector_coordinate_bound (c B : ℝ)
    (a : Bool × Bool) (x : ℝ × ℝ) (j : Fin (4 * irDim c B)) :
    ‖packet9NativeFieldVector c B a x j‖ ≤
      ((irModes c B).card : ℝ) * ‖(B : ℂ)⁻¹ ^ 2‖ := by
  classical
  let phase (n : {n : ℤ × ℤ // n ∈ irModes c B}) :=
    Complex.exp ((if a.2 then -Complex.I else Complex.I) *
      (dot (adaptedMode B n.1) x : ℂ))
  let singleVec (n : {n : ℤ × ℤ // n ∈ irModes c B}) : Fin (4 * irDim c B) → ℂ :=
    Pi.single (TwoBlock.phiIdx
      (irEquiv c B (n, if a.1 then (1 : ℤˣ) else -1)) (!a.2)) (1 : ℂ)
  have hphase (n : {n : ℤ × ℤ // n ∈ irModes c B}) : ‖phase n‖ = 1 := by
    rw [Complex.norm_exp]
    cases a.2 <;> simp [Complex.mul_re]
  have hterm (n : {n : ℤ × ℤ // n ∈ irModes c B}) :
      ‖phase n * singleVec n j‖ ≤ 1 := by
    rw [norm_mul, hphase n]
    by_cases h : j = TwoBlock.phiIdx
        (irEquiv c B (n, if a.1 then (1 : ℤˣ) else -1)) (!a.2)
    · simp [singleVec, Pi.single_apply, h]
    · simp [singleVec, Pi.single_apply, h]
  have hsum : ‖(∑ n ∈ (irModes c B).attach, phase n • singleVec n) j‖ ≤
      ((irModes c B).card : ℝ) := by
    calc
      _ = ‖∑ n ∈ (irModes c B).attach, phase n * singleVec n j‖ := by
        simp [Pi.smul_apply, smul_eq_mul]
      _ ≤ ∑ n ∈ (irModes c B).attach, ‖phase n * singleVec n j‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ (irModes c B).attach, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        exact hterm n
      _ = ((irModes c B).card : ℝ) := by simp [Finset.sum_const]
  unfold packet9NativeFieldVector
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [norm_mul]
  calc
    ‖(B : ℂ)⁻¹ ^ 2‖ *
        ‖(∑ n ∈ (irModes c B).attach, phase n • singleVec n) j‖ ≤
      ‖(B : ℂ)⁻¹ ^ 2‖ * ((irModes c B).card : ℝ) := by
        exact mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = _ := by ring

private theorem packet9NativeFieldVector_l1_bound (c B : ℝ)
    (a : Bool × Bool) (x : ℝ × ℝ) :
    ∑ j : Fin (4 * irDim c B), ‖packet9NativeFieldVector c B a x j‖ ≤
      (4 * irDim c B : ℝ) * ((irModes c B).card : ℝ) * ‖(B : ℂ)⁻¹ ^ 2‖ := by
  calc
    _ ≤ ∑ _j : Fin (4 * irDim c B),
        ((irModes c B).card : ℝ) * ‖(B : ℂ)⁻¹ ^ 2‖ := by
      apply Finset.sum_le_sum
      intro j hj
      exact packet9NativeFieldVector_coordinate_bound c B a x j
    _ = (4 * irDim c B : ℝ) * ((irModes c B).card : ℝ) *
        ‖(B : ℂ)⁻¹ ^ 2‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem packet9NativeFieldProduct_coordinate_bound (w : Window) (B : ℝ)
    (f : ℕ) (β : Fin f → Bool × Bool) (y z : ℝ) (x : Pos f 0)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) :
    ‖(basis (irDim (packet7InitialRadius w.D) B)).repr
        ((List.ofFn fun i => field (packet7InitialRadius w.D) B (β i)
          (x (.inl i) + (y,z))).prod) S‖ ≤
      ((4 * irDim (packet7InitialRadius w.D) B : ℝ) *
        ((irModes (packet7InitialRadius w.D) B).card : ℝ) *
        ‖(B : ℂ)⁻¹ ^ 2‖)^f := by
  classical
  let c := packet7InitialRadius w.D
  let e : Fin f → (Fin (4 * irDim c B) → ℂ) := fun i =>
    packet9NativeFieldVector c B (β i) (x (.inl i) + (y,z))
  have hword : (List.ofFn fun i => field c B (β i) (x (.inl i) + (y,z))).prod =
      ExteriorAlgebra.ιMulti ℂ f e := by
    rw [ExteriorAlgebra.ιMulti_apply]
    have hfun : (fun i => field c B (β i) (x (.inl i) + (y,z))) =
        (fun i => ExteriorAlgebra.ι ℂ (e i)) := by
      funext i
      exact packet9NativeField_eq_generator c B (β i) (x (.inl i) + (y,z))
    exact congrArg (fun g => (List.ofFn g).prod) hfun
  have hcoord : ‖(packet9SeedBasis (4 * irDim c B)).coord S
        (ExteriorAlgebra.ιMulti ℂ f e)‖ ≤
      ∏ i, ∑ j : Fin (4 * irDim c B), ‖e i j‖ :=
    packet9SeedBasisWordProductBound e S
  change ‖(packet9SeedBasis (4 * irDim c B)).coord S _‖ ≤ _
  calc
    _ = ‖(packet9SeedBasis (4 * irDim c B)).coord S
        (ExteriorAlgebra.ιMulti ℂ f e)‖ := by rw [hword]
    _ ≤ ∏ i, ∑ j : Fin (4 * irDim c B), ‖e i j‖ := hcoord
    _ ≤ ∏ _i : Fin f,
        ((4 * irDim c B : ℝ) * ((irModes c B).card : ℝ) * ‖(B : ℂ)⁻¹ ^ 2‖) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact Finset.sum_nonneg (fun j hj => norm_nonneg _)
      · intro i hi
        simpa [e, c] using packet9NativeFieldVector_l1_bound c B (β i)
          (x (.inl i) + (y,z))
    _ = _ := by simp [c]

/-- The finite Fourier field readout is bounded by the lifted coefficient-measure variation,
uniformly in the coefficient order. The bound depends on the auxiliary period and the tested
Grassmann monomial (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeWindowSeedCoeff_norm_le_of_lift_variation
    (w : Window) (B : ℝ)
    (S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B))) :
    ∃ T : ℝ≥0, ∀ r (m : ℝ≥0),
      (∀ (β : Fin S.card → Bool × Bool) (o : Slots S.card 0),
        ((lift w r (Fin.elim0 : Fin 0 → Bool) β o).plane).variation Set.univ ≤ (m : ℝ≥0∞)) →
      ‖seedCoeff w B r S‖ ≤ T * m := by
  classical
  let c := packet7InitialRadius w.D
  let I := Set.Ioc (-(B / 2)) (B / 2)
  let V : ℝ := volume.real I
  let Cfield : ℝ :=
    ((4 * irDim c B : ℝ) * ((irModes c B).card : ℝ) * ‖(B : ℂ)⁻¹ ^ 2‖)^S.card
  let Tval : ℝ := (4 : ℝ)^S.card * Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * V ^ 2
  have hCfield : 0 ≤ Cfield := by
    dsimp [Cfield]
    positivity
  have hTval : 0 ≤ Tval := by
    dsimp [Tval]
    positivity
  refine ⟨⟨Tval, hTval⟩, ?_⟩
  intro r m hplane
  change ‖seedCoeff w B r S‖ ≤ Tval * (m : ℝ)
  by_cases hS : 0 < S.card
  · simp only [seedCoeff, dif_pos hS]
    let o : Fin S.card := ⟨0, hS⟩
    have hterm (β : Fin S.card → Bool × Bool) :
        ‖∫ y in I, ∫ z in I, ∫ᵛ x,
          (basis _).repr ((List.ofFn fun i => field c B (β i)
            (x (.inl i) + (y,z))).prod) S
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl o)).plane]‖ ≤
          Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) * V ^ 2 := by
      let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl o)).plane
      have hμ : μ.variation Set.univ ≤ (m : ℝ≥0∞) := hplane β (.inl o)
      have hfinite : IsFiniteMeasure μ.variation := by
        refine ⟨?_⟩
        exact hμ.trans_lt ENNReal.coe_lt_top
      letI : IsFiniteMeasure μ.variation := hfinite
      have hmass : μ.variation.real Set.univ ≤ (m : ℝ) := by
        have hreal := ENNReal.toReal_mono (ne_of_lt ENNReal.coe_lt_top) hμ
        simpa [Measure.real] using hreal
      let Q : (ℝ × ℝ) × Pos S.card 0 → ℂ := fun p =>
        (basis _).repr ((List.ofFn fun i => field c B (β i)
          (p.2 (.inl i) + p.1)).prod) S
      have hQ : Continuous Q := by
        simpa [Q, c] using
          packet9NativeFieldProduct_coordinate_continuous w B S.card β S
      have hpoint (p : ℝ × ℝ) (x : Pos S.card 0) : ‖Q (p,x)‖ ≤ Cfield := by
        simpa [Q, Cfield, c] using
          packet9NativeFieldProduct_coordinate_bound w B S.card β p.1 p.2 x S
      let G : ℝ × ℝ → ℂ := fun p =>
        ∫ᵛ x, Q (p,x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
      have hG : Continuous G := by
        change Continuous (fun p : ℝ × ℝ =>
          ∫ᵛ x, Q (p,x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ])
        apply VectorMeasure.continuous_of_dominated
        · intro p
          exact (hQ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · intro p
          filter_upwards [] with x
          exact hpoint p x
        · exact integrable_const Cfield
        · filter_upwards [] with x
          exact hQ.comp (continuous_id.prodMk continuous_const)
      have hvector (y z : ℝ) :
          ‖G (y,z)‖ ≤ Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) := by
        have hae : ∀ᵐ x ∂μ.variation, ‖Q ((y,z),x)‖ ≤ Cfield :=
          Filter.Eventually.of_forall (hpoint (y,z))
        calc
          _ ≤ Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * μ.variation.real Set.univ :=
            VectorMeasure.norm_integral_le_of_norm_le_const hae
          _ ≤ Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) := by
            exact mul_le_mul_of_nonneg_left hmass
              (mul_nonneg hCfield (norm_nonneg _))
      let Z : ℝ → ℂ := fun y => ∫ z in I, G (y,z) ∂volume
      letI : IsFiniteMeasure (volume.restrict I) :=
        isFiniteMeasure_restrict.mpr (by simpa [I] using measure_Ioc_lt_top)
      have hZ : Continuous Z := by
        change Continuous (fun y : ℝ => ∫ z, G (y,z) ∂(volume.restrict I))
        apply MeasureTheory.continuous_of_dominated
        · intro y
          exact (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · intro y
          filter_upwards [] with z
          exact hvector y z
        · exact integrable_const (Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ))
        · filter_upwards [] with z
          exact hG.comp (continuous_id.prodMk continuous_const)
      have hz (y : ℝ) :
          ‖Z y‖ ≤ Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) * V := by
        calc
          _ ≤ (Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ)) *
              volume.real I :=
            norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
              (fun z hz => hvector y z)
          _ = Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) * V := by
            simp [V, mul_assoc]
      have _hZintegrable : Integrable Z (volume.restrict I) := by
        apply Integrable.of_bound hZ.aestronglyMeasurable
          (Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) * V)
        filter_upwards [] with y
        exact hz y
      calc
        _ = ‖∫ y in I, Z y ∂volume‖ := by rfl
        _ ≤ (Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) * V) * V :=
          norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (fun y hy => hz y)
        _ = Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) * V ^ 2 := by ring
    have hsum :
        ‖∑ β : Fin S.card → Bool × Bool, ∫ y in I, ∫ z in I, ∫ᵛ x,
          (basis _).repr ((List.ofFn fun i => field c B (β i)
            (x (.inl i) + (y,z))).prod) S
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl o)).plane]‖ ≤
          (4 : ℝ)^S.card * Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ *
            (m : ℝ) * V ^ 2 := by
      calc
        _ ≤ ∑ β : Fin S.card → Bool × Bool, ‖∫ y in I, ∫ z in I, ∫ᵛ x,
            (basis _).repr ((List.ofFn fun i => field c B (β i)
              (x (.inl i) + (y,z))).prod) S
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl o)).plane]‖ := norm_sum_le _ _
        _ ≤ ∑ _β : Fin S.card → Bool × Bool,
            Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) * V ^ 2 := by
          apply Finset.sum_le_sum
          intro β hβ
          exact hterm β
        _ = (4 : ℝ)^S.card * Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ *
            (m : ℝ) * V ^ 2 := by
          calc
            _ = (Fintype.card (Fin S.card → Bool × Bool) : ℝ) *
                (Cfield * ‖ContinuousLinearMap.mul ℝ ℂ‖ * (m : ℝ) * V ^ 2) := by
              simp [Finset.sum_const, nsmul_eq_mul]
            _ = _ := by
              have hcard : Fintype.card (Fin S.card → Bool × Bool) = 4 ^ S.card := by
                simp [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool]
              have hcardR : (Fintype.card (Fin S.card → Bool × Bool) : ℝ) =
                  (4 : ℝ)^S.card := by exact_mod_cast hcard
              rw [hcardR]
              ring
    have hfinal := hsum
    simpa [Tval, Cfield, c, mul_assoc, mul_left_comm, mul_comm] using hfinal
  · rw [seedCoeff, dif_neg hS]
    simp
    positivity

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
