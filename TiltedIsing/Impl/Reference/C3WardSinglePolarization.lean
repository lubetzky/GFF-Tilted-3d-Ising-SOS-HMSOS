-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVPartition
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import all TiltedIsing.Impl.Reference.C3WardUVPartition
import all TiltedIsing.Impl.Reference.C3AnnularLogPolarization
import Mathlib.Tactic

/-! # The independently restricted single-source Ward coefficients -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The full labelled logarithm coefficient with `r` interaction copies
is `r!` times the coefficient with a single coupling and one
density label. The moment functional may take values in an even
exterior algebra, so this identity includes every surviving field word. -/
private theorem ward_exponentialPartition_log_oneMark {R A : Type*}
    [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    (E : R →ₗ[ℂ] A) (hE : E 1 = 1) (X : Option (Fin 1) → R) (r : ℕ) :
    let Y := Sum.elim (fun _ : Fin r => X none) (fun i : Fin 1 => X (some i))
    let a : Option (Fin 1) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) 1
    (r.factorial : ℂ) • coeff a (referenceUV_formalSourceLog (referenceUV_exponentialPartition E X)) =
      coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin r ⊕ Fin 1)))
        (referenceUV_finiteLog (r+1)
          (referenceUV_labeledIncrement (fun S => E (∏ i ∈ S, Y i)))) := by
  classical
  intro Y a
  let Z := referenceUV_exponentialPartition E X
  let W := referenceUV_exponentialPartition E Y
  let e := referenceUV_labelIndex (Finset.univ : Finset (Fin r ⊕ Fin 1))
  have ha : referenceUV_collapseCoupling e = a := by
    ext i
    cases i with
    | none => simp [a, e]
    | some j => fin_cases j <;> simp [a, e]
  have hZ : Z.constantCoeff = 1 := exponentialPartition_constant E hE X
  have hW : W.constantCoeff = 1 := exponentialPartition_constant E hE Y
  have hclone (S : Finset (Fin r ⊕ Fin 1)) :
      coeff (referenceUV_labelIndex S) (subst referenceUV_cloneCoupling Z) =
        coeff (referenceUV_labelIndex S) W :=
    exponentialPartition_clone_squarefree E X S
  have hcz : (subst (referenceUV_cloneCoupling (U := Fin r) (A := A)) Z).constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    have hz : referenceUV_labelIndex (∅ : Finset (Fin r ⊕ Fin 1)) = 0 := by ext i; simp
    rw [← hz, hclone, hz, coeff_zero_eq_constantCoeff_apply, hW]
  have he : e.degree = r+1 := by simp [e, Finsupp.degree_eq_sum]
  have hfac : Nat.multinomial Finset.univ (fun i : Fin r => e (Sum.inl i)) = r.factorial := by
    simp [e, Nat.multinomial]
  have h := referenceUV_coeff_subst_cloneCoupling_log Z hZ e
  rw [hfac, ha, referenceUV_formalSourceLog_coeff_eq_finiteLog _ hcz _ _ he.le] at h
  change (r.factorial : ℂ) • coeff a (referenceUV_formalSourceLog Z) = _
  rw [Algebra.smul_def, map_natCast, ← h]
  refine referenceUV_finiteLog_congr_squarefree _ _ _ ?_
  intro S
  rw [map_sub, hclone, exponentialPartition_coeff_squarefree,
    referenceUV_labeledIncrement_coeff, coeff_one]
  have hz : referenceUV_labelIndex S = 0 ↔ S = ∅ := by
    rw [← Finsupp.support_eq_empty, referenceUV_labelIndex_support]
  by_cases hS : S = ∅
  · have hzero : referenceUV_labelIndex (∅ : Finset (Fin r ⊕ Fin 1)) = 0 := by ext i; simp
    simp [hS, hzero, hE]
  · simp [hS, hz]

/-- The one-source logarithm coefficient of the same Gaussian moments is the signed
Wick cumulant with precisely the coupling factorial. -/
private theorem ward_exponentialPartition_log_oneMark_eq_cumulant
    {R : Type*} [CommRing R] [Algebra ℂ R] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (F : R →ₐ[ℂ] GaussianExternalAlgebra n d)
    (hF : ∀ a, parityMap _ (F a) = F a) (X : Option (Fin 1) → R) (r : ℕ) :
    let Z := referenceUV_exponentialPartition (packet7C3EvenExpectation C F hF) X
    let a : Option (Fin 1) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) 1
    (coeff a (referenceUV_formalSourceLog Z)).val =
      (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
        (fun i : Fin (r+1) => F (Fin.addCases (fun _ : Fin r => X none)
          (fun j : Fin 1 => X (some j)) i)) := by
  classical
  intro Z a
  let Y : Fin r ⊕ Fin 1 → R := Sum.elim (fun _ => X none) (fun j => X (some j))
  let e : Fin r ⊕ Fin 1 ≃ Fin (r+1) := finSumFinEquiv
  let labelOrder : LinearOrder (Fin r ⊕ Fin 1) := LinearOrder.lift' e e.injective
  letI labelLE : LE (Fin r ⊕ Fin 1) := labelOrder.toLE
  let P := packet7C3EvenExpectation C F hF
  have h := ward_exponentialPartition_log_oneMark P (evenExpectation_one C F hF) X r
  have hM (S : Finset (Fin r ⊕ Fin 1)) :
      P (∏ i ∈ S, Y i) = referenceUV_evenGaussianMoment C (F ∘ Y) (fun i => hF (Y i)) S := by
    apply Subtype.ext
    change externalCovarianceFunctional C (F (∏ i ∈ S, Y i)) =
      externalCovarianceFunctional C ((S.sort (fun i j : Fin r ⊕ Fin 1 => i ≤ j)).map (F ∘ Y)).prod
    rw [← List.map_map, ← map_list_prod, ← List.prod_toFinset Y (S.sort_nodup (fun i j : Fin r ⊕ Fin 1 => i ≤ j)),
      Finset.sort_toFinset]
  change (r.factorial : ℂ) • coeff a (referenceUV_formalSourceLog Z) =
    coeff _ (referenceUV_finiteLog (r+1)
      (referenceUV_labeledIncrement (fun S => P (∏ i ∈ S, Y i)))) at h
  simp_rw [hM] at h
  have hc := congrArg Subtype.val h
  rw [Subalgebra.coe_smul] at hc
  have hlabel : (Fintype.card (Fin r ⊕ Fin 1)) = r+1 := by simp
  rw [← hlabel, ← referenceUV_gaussianLogCoefficient,
    referenceUV_gaussianLogCoefficient_eq_cumulant] at hc
  have hComm (i j : Fin r ⊕ Fin 1) : Commute ((F ∘ Y) i) ((F ∘ Y) j) :=
    (Commute.all (Y i) (Y j)).map F
  have hE := referenceUV_gaussianCovarianceJointCumulant_equiv C (F ∘ Y) hComm e.symm
  have hX : (fun i : Fin (r+1) => F (Fin.addCases (fun _ : Fin r => X none)
      (fun j : Fin 1 => X (some j)) i)) = (F ∘ Y) ∘ e.symm := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Y, e]
    · intro j
      simp [Y, e]
  rw [hX, hE, ← hc, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)),
    one_smul]

private theorem restrictWardExponentialPartition
    {V U R A : Type*} [Fintype V] [Fintype U] [CommRing R] [CommRing A]
    [Algebra ℂ R] [Algebra ℂ A] (e : U ↪ V)
    (E : R →ₗ[ℂ] A) (X : V → R) :
    killCompl e (referenceUV_exponentialPartition E X) =
      referenceUV_exponentialPartition E (X ∘ e) := by
  classical
  apply MvPowerSeries.ext
  intro a
  rw [coeff_killCompl]
  simp only [referenceUV_exponentialPartition, coeff_apply]
  congr 1
  calc
    _ = ∏ i ∈ Finset.univ.map e, (((Finsupp.embDomain e a i).factorial : ℂ)⁻¹) •
        X i ^ Finsupp.embDomain e a i := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have h : i ∉ Set.range e := by
        simpa only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range] using hi
      rw [Finsupp.embDomain_of_notMem_range e a i h]
      simp
    _ = _ := by simp only [Finset.prod_map, Finsupp.embDomain_apply_self, Function.comp_apply]

private def wardSingleLabel (i : Fin 2) : Option (Fin 1) ↪ Option (Fin 2) :=
  ⟨Option.map (fun _ => i), by
    intro x y h
    cases x with
    | none => cases y <;> simp_all
    | some j =>
      cases y with
      | none => cases h
      | some k => exact congrArg some (Subsingleton.elim j k)⟩

/-- Each first marked series is the corresponding one-label signed
cumulant. The restricted partition uses the original Gaussian and the
same tested insertion as that label of the two-source weight. -/
theorem packet7C3WardUVPartition_single_coord
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (i : Fin 2) (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (r : ℕ) :
    let Z := packet7C3WardUVPartition G g L N ω a
    let S := referenceUV_formalSourceLog Z
    let R := packet7C3UVMarkedReadout G L N
    (basis _).coord u (R (PowerSeries.coeff r (referenceUV_restrictedSourceDerivative i S))) =
      packet7C3WardUVOrder G g L N r (fun _ : Fin 1 => ω i) (fun _ => a i) u := by
  intro Z S R
  rw [referenceUV_coeff_restrictedSourceDerivative]
  let e := wardSingleLabel i
  let index : Option (Fin 1) →₀ ℕ := Finsupp.single none r + Finsupp.single (some 0) 1
  have he : Finsupp.embDomain e index = Finsupp.single none r + Finsupp.single (some i) 1 := by
    simp only [index, Finsupp.embDomain_add, Finsupp.embDomain_single]
    rfl
  let C := Matrix.diagonal (gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) L N)
  let F := packet7C3UVMarkedSplit (irDim (gmt20NativeUVRadius N) L)
  let X := packet7C3WardUVEvenInsertions G g L N ω a
  let E := packet7C3EvenExpectation C F (packet7C3_parityMap_markedSplit _)
  let Z₁ := referenceUV_exponentialPartition E (X ∘ e)
  have hZ : killCompl e Z = Z₁ := restrictWardExponentialPartition e E X
  have hS : killCompl e S = referenceUV_formalSourceLog Z₁ :=
    (referenceUV_formalSourceLog_killCompl e Z
      (packet7C3WardUVPartition_constant G g L N ω a)).trans (congrArg _ hZ)
  rw [← he, ← coeff_killCompl, hS]
  let Y (j : Fin (r+1)) : Alg (irDim (gmt20NativeUVRadius N) L) := Fin.addCases (fun _ : Fin r =>
    gmt20NativeUVVertex (packet7C3Parameters G) packet7C3UVProfile packet7Gaussian g L N)
    (fun _ : Fin 1 => packet7C3WardTestedDensity G g L N (ω i) (a i)) j
  have hY (j : Fin (r+1)) :
      F (Fin.addCases (fun _ : Fin r => (X ∘ e) none)
        (fun k : Fin 1 => (X ∘ e) (some k)) j) = splitAlg (substitute (Y j)) := by
    refine Fin.addCases (motive := fun j =>
      F (Fin.addCases (fun _ : Fin r => (X ∘ e) none)
        (fun k : Fin 1 => (X ∘ e) (some k)) j) = splitAlg (substitute (Y j))) ?_ ?_ j
    · intro k
      simp only [F, X, Y, Function.comp_apply, Fin.addCases_left, wardMarkedSplit_evenInsertions,
        packet7C3WardUVInsertions, show e none = none from rfl]
    · intro k
      simp only [F, X, Y, Function.comp_apply, Fin.addCases_right, wardMarkedSplit_evenInsertions,
        packet7C3WardUVInsertions, show e (some k) = some i from rfl]
  have h : (coeff index (referenceUV_formalSourceLog Z₁)).val =
      (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
        (fun j => splitAlg (substitute (Y j))) := by
    rw [← funext hY]
    exact ward_exponentialPartition_log_oneMark_eq_cumulant C F
      (packet7C3_parityMap_markedSplit _) (X ∘ e) r
  let Q := ((basis _).coord u).comp
    ((gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius G) L).comp phiEmbed).toLinearMap
  change Q (coeff index (referenceUV_formalSourceLog Z₁)).val = _
  rw [h, map_smul, smul_eq_mul]
  rfl

end TiltedIsing.Impl.Reference
