-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRow
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportNorm
import Mathlib.Tactic

/-! # Rooted mass of the moving physical bulk row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

/-- The output factorial cancels the multiplicity of ordered exterior
words in the moving bulk row. A bound on the absolute signed tuple
coefficients rooted at zero therefore bounds all the ordered rows,
including every output period lift (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBulkRow_degreeMass_le
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (c : ℝ) (W : Finset FieldOccurrence → ℝ) :
    let Γ := rgPeriodLattice T.basis
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let row (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :=
      let x : Fin (n + 2) → HexCoord :=
        Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
      fun j => torusFirstStepImageOutputOccurrence (x j, q.1 j)
    let mass n q γ (i : I) := ENNReal.ofReal
      (W (Finset.univ.image (row n q γ)) * Real.exp (c * firstSourceTupleSize i) *
        ‖lastMode_movingBulkRowTerm Q L M D member r sites T y n q (γ, i)‖)
    let budget (S : Finset FieldOccurrence) := ∑' i : I, ENNReal.ofReal
      (W S * Real.exp (c * firstSourceTupleSize i) *
        ‖movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S‖)
    (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' γ, ∑' i, mass n q γ i) ≤
      ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then budget S else 0 := by
  intro Γ I row mass budget
  let rooted (S : Finset FieldOccurrence) := ∑' α : Fin 4,
    if (α, 0) ∈ S then budget S else 0
  have hdegree (n : ℕ) : (∑' q, ∑' γ, ∑' i, mass n q γ i) ≤
      ((n + 2).factorial : ℝ≥0∞) * ∑' S, if S.card = n + 2 then rooted S else 0 := by
    let R := TorusFirstStepImageRow Γ n × (Fin (n + 1) → Γ)
    let f (p : R) := row n p.1 p.2
    have hf : Function.Injective f := by
      rintro ⟨⟨b, x⟩, γ⟩ ⟨⟨b', x'⟩, γ'⟩ he
      have hfield (i : Fin (n + 2)) := congrFun he i
      have hb : b = b' := by
        funext i
        have h := congrArg Prod.fst (hfield i)
        change (if !(b i) then (0 : Fin 4) else 1) = (if !(b' i) then 0 else 1) at h
        cases hb : b i <;> cases hb' : b' i <;> simp_all
      have hx : (x, γ) = (x', γ') := by
        apply (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1))).injective
        funext j
        have h := congrArg Prod.snd (hfield j.succ)
        change selectedPatchFourierCoord (-finiteVolumeRelativeImageEquiv Γ _ (x, γ) j) =
          selectedPatchFourierCoord (-finiteVolumeRelativeImageEquiv Γ _ (x', γ') j) at h
        simpa [selectedPatchFourierCoord, Prod.ext_iff] using h
      cases hx
      rw [hb]
    let full (v : Fin (n + 2) → FieldOccurrence) :=
      if Function.Injective v ∧ (v 0).2 = 0 then budget (Finset.univ.image v) else 0
    have hmass (p : R) : (∑' i, mass n p.1 p.2 i) ≤ full (f p) := by
      let v := f p
      have hzero : (v 0).2 = 0 := by
        simp [v, f, row, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence,
          selectedPatchFourierCoord]
      have hphase : ‖∏ j, torusFirstStepImageTwist T y n p.1.1 j (p.2 j)‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun j _ => torusFirstStepImageBoundaryCharacter_norm T y _ _
      by_cases hi : Function.Injective v
      · obtain ⟨σ, hsign⟩ := initialEndpoint_orderingSign_isSign v hi
        have hnorm : ‖initialEndpoint_orderingSign v‖ = 1 := by
          rw [hsign, firstTree_unitSign_norm]
        simp only [full, ← show v = f p from rfl, hi, hzero, and_self, ite_true, budget]
        refine ENNReal.tsum_le_tsum fun i => le_of_eq ?_
        change ENNReal.ofReal (W (Finset.univ.image v) * Real.exp (c * firstSourceTupleSize i) *
          ‖(∏ j, torusFirstStepImageTwist T y n p.1.1 j (p.2 j)) *
            (initialEndpoint_orderingSign v * movingFirstStepSignedGlobalCoefficient
              Q L M D member r sites i (Finset.univ.image v))‖) = _
        rw [norm_mul, norm_mul, hphase, hnorm, one_mul, one_mul]
      · have hz : initialEndpoint_orderingSign v = 0 := by
          unfold initialEndpoint_orderingSign
          rw [show initialEndpoint_word v = 0 from
            AlternatingMap.map_eq_zero_of_not_injective _ _
              (fun hv => hi (Function.Injective.of_comp hv))]
          simp
        have hz' (i : I) : lastMode_movingBulkRowTerm Q L M D member r sites T y n p.1 (p.2, i) = 0 := by
          change _ * (initialEndpoint_orderingSign v * _) = 0
          rw [hz, zero_mul, mul_zero]
        simp [mass, hz', full, ← show v = f p from rfl, hi]
    have hprod := ENNReal.tsum_prod' (f := fun p : R => ∑' i, mass n p.1 p.2 i)
    rw [← hprod]
    exact (ENNReal.tsum_le_tsum hmass).trans
      ((ENNReal.tsum_comp_le_tsum_of_injective hf full).trans
        (initialEndpoint_positionRoot_tuple_tsum_le (n + 1) 0 budget))
  calc
    _ ≤ ∑' n, ∑' S, if S.card = n + 2 then rooted S else 0 := by
      apply ENNReal.tsum_le_tsum
      intro n
      refine (mul_le_mul_of_nonneg_left (hdegree n) bot_le).trans_eq ?_
      have hcancel : (((n + 2).factorial : ℝ≥0∞)⁻¹ * ((n + 2).factorial : ℝ≥0∞)) = 1 := by
        rw [mul_comm, ENNReal.mul_inv_cancel (by positivity) (by simp)]
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ _ := by
      rw [ENNReal.tsum_comm]
      apply ENNReal.tsum_le_tsum
      intro S
      calc
        _ ≤ ∑' k : ℕ, if S.card = k then rooted S else 0 :=
          ENNReal.tsum_comp_le_tsum_of_injective (fun a b h => Nat.add_right_cancel h) _
        _ = rooted S := by simp [eq_comm]

end TiltedIsing.Impl.Transfer
