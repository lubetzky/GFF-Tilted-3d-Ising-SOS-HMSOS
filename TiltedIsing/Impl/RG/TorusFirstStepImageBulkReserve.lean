-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageBulkBBF
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportNorm
import TiltedIsing.Impl.RG.BulkFirstStepZeroSource
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedNorm
import Mathlib.Tactic

/-! # Transfer of the planar size moment to the joint image carrier -/

public section

open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge

private theorem orderingSign_norm_le_one [LinearOrder FieldOccurrence] {n : ℕ}
    (v : Fin n → FieldOccurrence) :
    ‖initialEndpoint_orderingSign v‖ ≤ if Function.Injective v then 1 else 0 := by
  classical
  by_cases h : Function.Injective v
  · obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign v h
    rw [hσ, firstTree_unitSign_norm, ite_eq_left h]
  · have hz : initialEndpoint_word v = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _
        (fun hi => h (Function.Injective.of_comp hi))
    simp [h, initialEndpoint_orderingSign, hz]

/-- Transfer a finite initial-size moment on the actual planar support
coefficients to a summable real mass on the joint (output lift, input
tuple) carrier. No signed output lifts or input tuples have been summed. -/
theorem torusFirstStep_bulkImageTuple_sizeMoment_of_rootedSupport
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)] (n : ℕ)
    (τ : (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ b i γ, ‖τ b i γ‖ = 1) (q : TorusFirstStepImageRow Γ n) (c : ℝ)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let row (γ : Fin (n + 1) → Γ) :=
      let x : Fin (n + 2) → HexCoord :=
        Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
      fun j => firstTreePlanarOccurrence (x j, q.1 j)
    let value (p : (Fin (n + 1) → Γ) × I) :=
      (∏ j, τ q.1 j (p.1 j)) * torusFirstStepBulkOrderedTuple Q D L M sites (row p.1) p.2
    let reserve (i : I) := Real.exp (c * firstSourceTupleSize i)
    let mass (p : (Fin (n + 1) → Γ) × I) := reserve p.2 * ‖value p‖
    let cost (i : I) (S : Finset FieldOccurrence) := ENNReal.ofReal
      (reserve i * ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.val 1 sites i S‖)
    (∀ α : Fin 4, (∑' i : I, ∑' S : Finset FieldOccurrence,
      if (α, 0) ∈ S then cost i S else 0) ≤ B) →
    Summable mass ∧ ENNReal.ofReal (∑' p, mass p) ≤ ((n + 2).factorial : ℝ≥0∞) * (4 * B) := by
  intro I row value reserve mass cost hroot
  let E := finiteVolumeRelativeImageEquiv Γ (Fin (n + 1))
  have hrow : Function.Injective row := by
    intro γ δ h
    apply (Prod.mk_right_injective q.2)
    apply E.injective
    funext j
    have hj := congrArg (fun g : Fin (n + 2) → FieldOccurrence => (g j.succ).2) h
    have hcoord (x z : HexCoord) (he : selectedPatchFourierCoord (-x) = selectedPatchFourierCoord (-z)) :
        x = z := by
      simpa [selectedPatchFourierCoord, Prod.ext_iff] using he
    exact hcoord _ _ hj
  let budget (S : Finset FieldOccurrence) : ℝ≥0∞ := ∑' i : I, cost i S
  let full (v : Fin (n + 2) → FieldOccurrence) :=
    if Function.Injective v ∧ (v 0).2 = 0 then budget (Finset.univ.image v) else 0
  have htotal : (∑' p, ENNReal.ofReal (mass p)) ≤
      ((n + 2).factorial : ℝ≥0∞) * (4 * B) := by
    calc
      _ ≤ ∑' γ : Fin (n + 1) → Γ, full (row γ) := by
        rw [ENNReal.tsum_prod']
        apply ENNReal.tsum_le_tsum
        intro γ
        have hzero : (row γ 0).2 = 0 := by
          simp [row, firstTreePlanarOccurrence, selectedPatchFourierCoord]
        have hphase : ‖∏ j, τ q.1 j (γ j)‖ = 1 := by simp [norm_prod, hτ]
        by_cases hi : Function.Injective (row γ)
        · simp only [full, hi, hzero, and_self, ite_true, budget]
          apply ENNReal.tsum_le_tsum
          intro i
          apply ENNReal.ofReal_le_ofReal
          unfold mass value torusFirstStepBulkOrderedTuple
          rw [initialEndpoint_signedGlobalCoefficient_eq, firstBulkZeroSourceGlobalCoefficient_eq]
          simp only [norm_mul, hphase, one_mul, cost]
          have h₁ := orderingSign_norm_le_one (row γ)
          rw [ite_eq_left hi] at h₁
          have h₂ : ‖initialEndpoint_supportSign sites (Finset.univ.image (row γ))‖ ≤ 1 := by
            unfold initialEndpoint_supportSign
            exact (orderingSign_norm_le_one _).trans (by split_ifs <;> norm_num)
          apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
          calc
            _ ≤ 1 * (‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
                D.profile.toFun D.cutoff.d.val 1 sites i (Finset.univ.image (row γ))‖ * 1) :=
              mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)) (by positivity) zero_le_one
            _ = _ := by simp
        · have hsgn : ‖initialEndpoint_orderingSign (row γ)‖ = 0 := by
            exact le_antisymm (by simpa only [ite_eq_right hi] using orderingSign_norm_le_one (row γ))
              (norm_nonneg _)
          simp [mass, value, torusFirstStepBulkOrderedTuple, norm_mul, hsgn, full, hi]
      _ ≤ ∑' v, full v := ENNReal.tsum_comp_le_tsum_of_injective hrow full
      _ ≤ _ := by
        refine (initialEndpoint_positionRoot_tuple_tsum_le (n + 1) 0 budget).trans ?_
        apply mul_le_mul' le_rfl
        calc
          _ ≤ ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then budget S else 0 :=
            ENNReal.tsum_le_tsum (fun S => by split_ifs <;> simp)
          _ = ∑' α : Fin 4, ∑' i : I, ∑' S : Finset FieldOccurrence,
              if (α, 0) ∈ S then cost i S else 0 := by
            rw [ENNReal.tsum_comm]
            apply tsum_congr
            intro α
            rw [ENNReal.tsum_comm]
            apply tsum_congr
            intro S
            by_cases hm : (α, 0) ∈ S <;> simp [hm, budget]
          _ ≤ ∑' _α : Fin 4, B := ENNReal.tsum_le_tsum hroot
          _ = _ := by simp [tsum_fintype, nsmul_eq_mul]
  have hnonneg p : 0 ≤ mass p := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hs : Summable mass := by
    have hfinite : (∑' p, ENNReal.ofReal (mass p)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness) htotal
    simpa only [ENNReal.toReal_ofReal (hnonneg _)] using ENNReal.summable_toReal hfinite
  exact ⟨hs, by rw [ENNReal.ofReal_tsum_of_nonneg hnonneg hs]; exact htotal⟩

/-- The bulk size reserve can be summed over all ordered output degrees.
Dividing by the output ordering factorial cancels the multiplicity of
each support. The cumulant factorial remains in the actual tuple value. -/
theorem torusFirstStep_bulkImageTuple_degreeSizeMoment_of_rootedSupport
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (Γ : AddSubgroup HexCoord) (c : ℝ)
    (τ : (n : ℕ) → (Fin (n + 2) → Bool) → Fin (n + 1) → AddChar Γ ℂ)
    (hτ : ∀ n b i γ, ‖τ n b i γ‖ = 1)
    (W : Finset FieldOccurrence → ℝ) (hW : ∀ S, 0 ≤ W S) :
    let I := FirstTreeInputTupleIndex FirstTreeCanonicalInput
    let row (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :=
      let x : Fin (n + 2) → HexCoord :=
        Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ))
      fun j => firstTreePlanarOccurrence (x j, q.1 j)
    let value n q (γ : Fin (n + 1) → Γ) (i : I) :=
      (∏ j, τ n q.1 j (γ j)) * torusFirstStepBulkOrderedTuple Q D L M sites (row n q γ) i
    let mass n q γ (i : I) := ENNReal.ofReal
      (W (Finset.univ.image (row n q γ)) * Real.exp (c * firstSourceTupleSize i) *
        ‖value n q γ i‖)
    let budget (S : Finset FieldOccurrence) := ∑' i : I, ENNReal.ofReal
      (W S * Real.exp (c * firstSourceTupleSize i) *
        ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
          D.profile.toFun D.cutoff.d.val 1 sites i S‖)
    (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ∑' γ, ∑' i, mass n q γ i) ≤
      ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then budget S else 0 := by
  intro I row value mass budget
  let rooted (S : Finset FieldOccurrence) := ∑' α : Fin 4,
    if (α, 0) ∈ S then budget S else 0
  have hdegree (n : ℕ) : (∑' q, ∑' γ, ∑' i, mass n q γ i) ≤
      ((n + 2).factorial : ℝ≥0∞) * ∑' S, if S.card = n + 2 then rooted S else 0 := by
    let A := TorusFirstStepImageRow Γ n × (Fin (n + 1) → Γ)
    let f (p : A) := row n p.1 p.2
    have hf : Function.Injective f := by
      rintro ⟨⟨b, x⟩, γ⟩ ⟨⟨b', x'⟩, γ'⟩ he
      have hfield (i : Fin (n + 2)) := congrFun he i
      have hb : b = b' := by
        funext i
        have h := congrArg Prod.fst (hfield i)
        change (if b i then (0 : Fin 4) else 1) = (if b' i then 0 else 1) at h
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
    have hmass (p : A) : (∑' i, mass n p.1 p.2 i) ≤ full (f p) := by
      let v := f p
      have hzero : (v 0).2 = 0 := by
        simp [v, f, row, firstTreePlanarOccurrence, selectedPatchFourierCoord]
      have hphase : ‖∏ j, τ n p.1.1 j (p.2 j)‖ = 1 := by simp [norm_prod, hτ]
      have hnorm : ‖initialEndpoint_orderingSign v‖ ≤ if Function.Injective v then 1 else 0 :=
        orderingSign_norm_le_one v
      by_cases hi : Function.Injective v
      · simp only [full, ← show v = f p from rfl, hi, hzero, and_self, ite_true, budget]
        rw [ite_eq_left hi] at hnorm
        apply ENNReal.tsum_le_tsum
        intro i
        unfold mass value torusFirstStepBulkOrderedTuple
        rw [initialEndpoint_signedGlobalCoefficient_eq, firstBulkZeroSourceGlobalCoefficient_eq]
        simp only [norm_mul, hphase, one_mul]
        have hsign : ‖initialEndpoint_supportSign sites (Finset.univ.image v)‖ ≤ 1 := by
          unfold initialEndpoint_supportSign
          exact (orderingSign_norm_le_one _).trans (by split_ifs <;> norm_num)
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hW _) (Real.exp_nonneg _))
        exact (mul_le_mul hnorm (mul_le_mul_of_nonneg_left hsign (norm_nonneg _))
          (by positivity) zero_le_one).trans_eq (by simp [v, f])
      · have hz : ‖initialEndpoint_orderingSign v‖ = 0 :=
          le_antisymm (by simpa only [ite_eq_right hi] using hnorm) (norm_nonneg _)
        simp [mass, value, torusFirstStepBulkOrderedTuple, ← show v = f p from rfl,
          v, f, hz, full, hi]
    have hprod := ENNReal.tsum_prod' (f := fun p : A => ∑' i, mass n p.1 p.2 i)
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

end TiltedIsing.Impl.RG
