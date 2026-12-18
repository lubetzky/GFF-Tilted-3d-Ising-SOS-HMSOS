-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # Chirality conservation in the signed C.3 UV rows -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A signed BBF density vanishes when its contracted black and white
chirality counts differ. Reweight the selected lines and residual
determinant together, keeping the interpolation and exterior readout.
The marked density is unchanged by inverse weights on matching colours. -/
theorem packet7C3_markedDensity_eq_zero_of_fastChiralityImbalance
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (C : Matrix (Fin q) (Fin q) ℂ) (χ ψ : Fin q → Bool)
    (hC : ∀ i j, χ i ≠ ψ j → C i j = 0)
    (hCount : (∑ i, if χ i then (1 : ℕ) else 0) ≠ ∑ i, if ψ i then (1 : ℕ) else 0) :
    referenceUV_markedDensity A id id e C u S H = 0 := by
  let a (i : Fin q) : ℂ := (2 : ℂ)^(if χ i then 1 else (0 : ℕ))
  let b (j : Fin q) : ℂ := ((2 : ℂ)^(if ψ j then 1 else (0 : ℕ)))⁻¹
  let F := (∏ i, a i) * ∏ j, b j
  have hTwist (i j : Fin q) : C i j = a i * C i j * b j := by
    by_cases h : χ i = ψ j
    · simp only [a, b, h]
      rw [mul_comm _ (C i j), mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), mul_one]
    · rw [hC i j h, mul_zero, zero_mul]
  have hF : F ≠ 1 := by
    intro h
    dsimp only [F, a, b] at h
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      ← div_eq_mul_inv] at h
    have eqPow := (div_eq_iff (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))).mp h
    rw [one_mul] at eqPow
    have hNat : (2 : ℕ)^(∑ i, if χ i then (1 : ℕ) else 0) =
        (2 : ℕ)^(∑ i, if ψ i then (1 : ℕ) else 0) := by exact_mod_cast eqPow
    exact hCount ((pow_right_injective₀ (by decide : (0 : ℕ) < 2)
      (by decide : (2 : ℕ) ≠ 1)) hNat)
  have hTerm (s : S → ℝ) :
      contractionCovarianceProduct C H * (wickResidualMatrix S A.blackVertex A.whiteVertex C s H).det = 0 := by
    let x := contractionCovarianceProduct C H * (wickResidualMatrix S A.blackVertex A.whiteVertex C s H).det
    have h := referenceUV_bbfContraction_mul_endpointFactors S H A.blackVertex A.whiteVertex
      C C a b hTwist s
    change x = F*x at h
    by_contra hx
    apply hF
    exact mul_right_cancel₀ hx (h.symm.trans (one_mul x).symm)
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [mul_assoc (A.wickSign * (contractionHistorySign H : ℂ)), ← integral_const_mul]
  simp only [hTerm, integral_zero, mul_zero, zero_mul]

/-- Each actual marked term of the compact-width UV coefficient obeys
fast chirality conservation at every width, period and upper cutoff. -/
theorem packet7C3TopBareMarkedDensity_eq_zero_of_fastChiralityImbalance
    {r q f : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (S : Finset (ForestPair (Fin (r+q))))
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) (x : ReferenceUVBarePositions r q) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    (∑ i, if A.blackChirality i then (1 : ℕ) else 0) ≠
      (∑ i, if A.whiteChirality i then (1 : ℕ) else 0) →
    nativeUVC3TopBareMarkedDensity L hL v χ s j top h M S H x = 0 := by
  intro A hCount
  let C := nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
    (A.blackPosition x) (A.whitePosition x)
  have hC (i j : Fin A.contractedPairs) (hne : A.blackChirality i ≠ A.whiteChirality j) :
      C i j = 0 := by
    simp only [C, nativeUVC3TopOccurrenceCovariance, Matrix.of_apply, ite_eq_right hne]
  exact packet7C3_markedDensity_eq_zero_of_fastChiralityImbalance A.occurrences
    (A.retainedProbes x) A.monomial S H C A.blackChirality A.whiteChirality hC hCount

/-- The retained chirality charge is the opposite of the charge in the
two fast blocks. The equality uses the original slot enumeration
and counts occurrences even at coincident sites. -/
theorem packet7C3BareRetainedWord_chiralityCharge
    {r q f : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (ω : Bool) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let α := referenceUV_bareRetainedWord χ s
    (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) =
      (∑ i, if A.whiteChirality i = ω then (1 : ℤ) else 0) -
        (∑ i, if A.blackChirality i = ω then (1 : ℤ) else 0) := by
  classical
  intro A α
  have hs := (Finset.mem_filter.mp s.property).2
  let role := referenceUV_bareRole s.val
  let k := firstTreeRoleCount role .fastBlack
  let e := firstTreeBalancedRoleEnum role hs.1
  let σ := jetKernelOneStepInputEnum (referenceUV_bareDegree r q)
  let charge (a : JetKernelOneStepInputSlots (referenceUV_bareDegree r q)) : ℤ :=
    if referenceUV_bareChirality χ a = ω then
      (if a.2.val % 2 = 0 then 1 else -1) else 0
  have hTotal : ∑ a, charge a = 0 := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < r
    · calc
        _ = ∑ l ∈ Finset.range (referenceUV_bareDegree r q i),
            if decide (2 ≤ l) = ω then (if l % 2 = 0 then (1 : ℤ) else -1) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [charge, referenceUV_bareChirality, dite_eq_left hi]
        _ = 0 := by
          rw [show referenceUV_bareDegree r q i = 4 from ite_eq_left hi]
          cases ω <;> decide
    · let color := χ ⟨i.val-r, by have := i.isLt; omega⟩
      calc
        _ = ∑ l ∈ Finset.range (referenceUV_bareDegree r q i),
            if color = ω then (if l % 2 = 0 then (1 : ℤ) else -1) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [charge, referenceUV_bareChirality, dite_eq_right hi, color]
        _ = 0 := by
          rw [show referenceUV_bareDegree r q i = 2 from ite_eq_right hi]
          cases color <;> cases ω <;> decide
  let b (i : Fin k) := σ.symm (e (Fin.castAdd _ (Fin.castAdd k i)))
  let w (i : Fin k) := σ.symm (e (Fin.castAdd _ (Fin.natAdd k i)))
  have hb (i : Fin k) : (b i).2.val % 2 = 0 := by
    have h := firstTreeBalancedRoleEnum_black role hs.1 i
    change (if _ ∈ s.val then .external else
      if (b i).2.val % 2 = 0 then .fastBlack else .fastWhite) = FirstTreeFieldRole.fastBlack at h
    split_ifs at h with hsel hcolor <;> simp_all
  have hw (i : Fin k) : (w i).2.val % 2 ≠ 0 := by
    have h := firstTreeBalancedRoleEnum_white role hs.1 i
    change (if _ ∈ s.val then .external else
      if (w i).2.val % 2 = 0 then .fastBlack else .fastWhite) = FirstTreeFieldRole.fastWhite at h
    split_ifs at h with hsel hcolor <;> simp_all
  have hB (i : Fin k) : charge (b i) = if A.blackChirality i = ω then 1 else 0 := by
    simp only [charge, hb i, ite_true]
    rfl
  have hW (i : Fin k) : charge (w i) = -(if A.whiteChirality i = ω then 1 else 0) := by
    simp only [charge, hw i, ite_false]
    change (if A.whiteChirality i = ω then (-1 : ℤ) else 0) = _
    split <;> simp
  have hExt : (∑ i : Fin (firstTreeRoleCount role .external),
      charge (σ.symm (e (Fin.natAdd (k+k) i)))) =
      ∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0 := by
    rw [← (finCongr hs.2.symm).sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    let a := referenceUV_bareRetainedSlot s i
    change charge a = (if referenceUV_bareChirality χ a = ω then
      (if decide (a.2.val % 2 = 0) then (1 : ℤ) else -1) else 0)
    by_cases h : a.2.val % 2 = 0 <;> simp [charge, h]
  have h := ((e.trans σ.symm).sum_comp charge).trans hTotal
  change (∑ i, charge (σ.symm (e i))) = 0 at h
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at h
  change ((∑ i, charge (b i)) + ∑ i, charge (w i)) +
    (∑ i : Fin (firstTreeRoleCount role .external), charge (σ.symm (e (Fin.natAdd (k+k) i)))) = 0 at h
  rw [hExt] at h
  simp only [hB, hW, Finset.sum_neg_distrib] at h
  let B : ℤ := ∑ i : Fin A.contractedPairs, if A.blackChirality i = ω then 1 else 0
  let W : ℤ := ∑ i : Fin A.contractedPairs, if A.whiteChirality i = ω then 1 else 0
  let T : ℤ := ∑ i, if (α i).1 = ω then (if (α i).2 then 1 else -1) else 0
  change B + -W + T = 0 at h
  change T = W - B
  omega

private theorem topOrderedCoefficient_eq_zero_of_retainedChiralityCharge
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (ω : Bool) (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    nativeUVC3TopOrderedCoefficient (r := r) L hL v top h M χ α j = 0 := by
  classical
  rw [nativeUVC3TopOrderedCoefficient_eq_markedTrees L hL v hv top h M χ α j]
  refine (congrArg ((((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) • ·) ?_).trans (smul_zero _)
  refine Finset.sum_eq_zero fun a ha => ?_
  let A := referenceUV_bareSelectedCoefficient L v χ a j
  let b (i : Fin A.contractedPairs) := decide (A.blackChirality i = ω)
  let w (i : Fin A.contractedPairs) := decide (A.whiteChirality i = ω)
  have hCharge := packet7C3BareRetainedWord_chiralityCharge L v χ a j ω
  dsimp only at hCharge
  rw [(Finset.mem_filter.mp ha).2] at hCharge
  have hCount : (∑ i, if b i then (1 : ℕ) else 0) ≠ ∑ i, if w i then (1 : ℕ) else 0 := by
    intro hEqual
    apply hα
    rw [hCharge]
    apply sub_eq_zero.mpr
    have hInt := congrArg (fun a : ℕ => (a : ℤ)) hEqual.symm
    push_cast at hInt
    simpa only [b, w, decide_eq_true_eq] using hInt
  refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun H _ => ?_
  have hZero : nativeUVC3TopBareMarkedDensity L hL v χ a j top h M S H = 0 := by
    funext x
    let C := nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x)
    have hC (i j : Fin A.contractedPairs) (hne : b i ≠ w j) : C i j = 0 := by
      have hContra : A.blackChirality i ≠ A.whiteChirality j := by
        intro he
        exact hne (by simp only [b, w, he])
      simp only [C, nativeUVC3TopOccurrenceCovariance, Matrix.of_apply, ite_eq_right hContra]
    exact packet7C3_markedDensity_eq_zero_of_fastChiralityImbalance A.occurrences
      (A.retainedProbes x) A.monomial S H C b w hC hCount
  simp only [hZero, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]

/-- At fixed order and cutoff each signed compact-width C.3 coefficient
conserves each chirality separately. Permutations preserve the complete
retained charge. -/
theorem packet7C3TopCoefficient_eq_zero_of_retainedChiralityCharge
    {r q f : ℕ} (hlabels : 0 < r+q) (L width : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (h M : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (ω : Bool) (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    nativeUVC3TopCoefficient L width hL hw top h M r χ α j = 0 := by
  classical
  have occupiedLabels : Nonempty (Fin (r+q)) := ⟨⟨0,hlabels⟩⟩
  obtain ⟨_,_,_,_,_,_,hPot⟩ := nativeUVTorusPotential_uniformBounds width 0 hw le_rfl
  have hZero (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      nativeUVC3TopOrderedCoefficient (r := r) L hL (nativeUVTorusPotential L width hL hw)
        top h M (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j) = 0 := by
    apply topOrderedCoefficient_eq_zero_of_retainedChiralityCharge L hL _
      (hPot L hL hL₁).continuous top h M _ _ _ ω
    simpa only [Function.comp_apply, p.symm.sum_comp
      (fun i => if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0)] using hα
  simp only [nativeUVC3TopCoefficient, referenceUV_symmetrizeCoefficient, hZero,
    VectorMeasure.map_zero, smul_zero, Finset.sum_const_zero]

/-- The separate chirality support of the cutoff coefficients passes
through the fixed-period UV limit and then the plane limit. -/
theorem packet7C3PlaneCoefficient_eq_zero_of_retainedChiralityCharge
    {r q f : ℕ} (hlabels : 0 < r+q) (width : ℝ) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (ω : Bool) (hα : (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0)
    (U : Set.Ici (1 : ℝ) → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hU : ∀ L : Set.Ici (1 : ℝ), let hL := zero_lt_one.trans_le L.property
      letI _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M : ℕ => VectorMeasure.etvDist (U L)
        (nativeUVC3TopCoefficient L width hL hw top h M r χ α j)) atTop (𝓝 0))
    (hV : Tendsto (fun L => VectorMeasure.etvDist (U L) V) atTop (𝓝 0)) : V = 0 := by
  have hPeriod (L : Set.Ici (1 : ℝ)) : U L = 0 := by
    have hL := zero_lt_one.trans_le L.property
    let positivePeriod : Fact (0 < L.val) := ⟨hL⟩
    have hZ (M : ℕ) : nativeUVC3TopCoefficient L width hL hw top h M r χ α j = 0 :=
      packet7C3TopCoefficient_eq_zero_of_retainedChiralityCharge hlabels L width hL hw L.property
        top h M χ α j ω hα
    have hLim : Tendsto (fun _ : ℕ => VectorMeasure.etvDist (U L) 0) atTop (𝓝 0) := by
      simpa only [hZ] using hU L
    exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp (tendsto_nhds_unique tendsto_const_nhds hLim)
  have hLim : Tendsto (fun _ : Set.Ici (1 : ℝ) => VectorMeasure.etvDist 0 V) atTop (𝓝 0) := by
    simpa only [hPeriod] using hV
  exact ((VectorMeasure.etvDist_eq_zero_iff _ _).mp
    (tendsto_nhds_unique tendsto_const_nhds hLim)).symm

end TiltedIsing.Impl.Reference
