-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceivingActivityEnvelope
public import TiltedIsing.Impl.RG.SelectedPlaneTaylorLocalizedActivity

/-! # Ordered torus activity from grouped Taylor-localized rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The weighted variation of one torus receiving word in the selected
length units. The degree and source prices are inserted by the envelope. -/
@[expose] noncomputable def torusReceivingWordMass (T κ : ℝ) (j : ℕ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * T)] (v : SelectedPlaneWords) (p : PlaneInputIndex) : ℝ≥0∞ :=
  let ⟨f,m,β,c⟩ := p
  let R := ((2 : ℝ)^j)⁻¹
  ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(v f m β c).variation

private theorem torusReceivingActivity_eq_nativeJetMass
    (T κ a : ℝ) (j : ℕ) [Fact (0 < ((2 : ℝ)^j)⁻¹ * T)] (v : SelectedPlaneWords)
    {f m : ℕ} (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3)
    (he : Even f) (hp : 0 < f) (hm : m ≤ 2) :
    let R := ((2 : ℝ)^j)⁻¹
    envelopeActivity a 1 j (torusReceivingWordMass T κ j v) ⟨f,m,β,c⟩ =
      ENNReal.ofReal ((m.factorial : ℝ)⁻¹) *
        nativeJetMass T κ a R R (selectedPlaneDirections ∘ β) (v f m β c) := by
  intro R
  have h : Even f ∧ 0 < f ∧ m ≤ 2 := ⟨he,hp,hm⟩
  simp only [envelopeActivity, ite_eq_left h, torusReceivingWordMass, nativeJetMass,
    one_pow, mul_one, ordinaryJetOrder, Function.comp_apply]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [mul_pow]
  ring

/-- Grouping the signed torus rows by ordered word, with all Taylor
branches and contact rows retained in the group, costs at most their joint
native mass. This is the torus version of the selected plane slice bound. -/
theorem torusActivity_slice_le_of_grouped {I : Type*} {f m : ℕ} (T κ a : ℝ) (j : ℕ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * T)]
    (v : SelectedPlaneWords) (p : I → SectorWord m) (U : ∀ i, VM (p i).1 m)
    (d : ∀ i, Fin (p i).1 → List (Fin 2))
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (he : Even f) (hp : 0 < f) (hm : m ≤ 2)
    (hs : ∀ z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), ∀ E, MeasurableSet E →
      HasSum (fun i : p ⁻¹' {(⟨f,z⟩ : SectorWord m)} =>
        (cast (congrArg (fun q : SectorWord m => VM q.1 m)
          (show p i.val = ⟨f,z⟩ from i.property)) (U i.val)) E) (v f m z.1 z.2 E)) :
    (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
      envelopeActivity a 1 j (torusReceivingWordMass T κ j v) ⟨f,m,z⟩) ≤
      ENNReal.ofReal ((m.factorial : ℝ)⁻¹) *
        nativeJetFamilyMass (fun i => (p i).1) T κ a ((2:ℝ)^j)⁻¹ ((2:ℝ)^j)⁻¹ d U := by
  let R := ((2:ℝ)^j)⁻¹
  let M (i : I) := nativeJetMass T κ a R R (d i) (U i)
  change _ ≤ _ * ∑' i, M i
  rw [← ENNReal.tsum_fiberwise M p, ENNReal.tsum_sigma']
  have hF := ENNReal.le_tsum (f := fun n : ℕ =>
    ∑' z : (Fin n → SelectedPlaneLeg) × (Fin m → Fin 3),
      ∑' i : p ⁻¹' {(⟨n,z⟩ : SectorWord m)}, M i.val) f
  refine le_trans ?_ (mul_le_mul' le_rfl hF)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  let w (i : p ⁻¹' {(⟨f,z⟩ : SectorWord m)}) : VM f m := cast (congrArg (fun q : SectorWord m => VM q.1 m)
    (show p i.val = ⟨f,z⟩ from i.property)) (U i.val)
  have hv : (v f m z.1 z.2).variation ≤ Measure.sum (fun i => (w i).variation) := by
    apply VectorMeasure.variation_le_of_forall_enorm_le
    intro E hE
    rw [Measure.sum_apply _ hE, ← (hs z E hE).tsum_eq]
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i =>
      VectorMeasure.enorm_measure_le_variation (w i) E)
  have hc (x y : SectorWord m) (e : x = y) (u : VM x.1 m) :
      nativeJetMass T κ a R R (selectedPlaneDirections ∘ y.2.1)
        (cast (congrArg (fun q : SectorWord m => VM q.1 m) e) u) =
      nativeJetMass T κ a R R (selectedPlaneDirections ∘ x.2.1) u := by
    subst y
    rfl
  rw [torusReceivingActivity_eq_nativeJetMass T κ a j v z.1 z.2 he hp hm]
  refine mul_le_mul' le_rfl ?_
  unfold nativeJetMass
  refine (mul_le_mul' le_rfl (lintegral_mono' hv le_rfl)).trans_eq ?_
  rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  have h := hc (p i.val) ⟨f,z⟩ i.property (U i.val)
  unfold nativeJetMass at h
  rw [hd] at h
  exact h

/-- Choosing the wider field price before the period pays both the
geometric degree reserve and the count of field labels. The count of
source colours stays in the corresponding fixed source sector. -/
theorem reservedActivitySlice_le_of_wideFieldPrice
    (A : ℝ) (j f m : ℕ) (raw : PlaneInputIndex → ℝ≥0∞) :
    let C := 2 * (Fintype.card SelectedPlaneLeg : ℝ)
    (2 : ℝ≥0∞)^f *
        (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞) *
        (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
          envelopeActivity A 1 j raw ⟨f,m,z⟩) =
      (3 : ℝ≥0∞)^m * ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        envelopeActivity (C*A) 1 j raw ⟨f,m,z⟩ := by
  intro C
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hWide (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :
      envelopeActivity (C*A) 1 j raw ⟨f,m,z⟩ =
        ENNReal.ofReal (C^f) * envelopeActivity A 1 j raw ⟨f,m,z⟩ := by
    simp only [envelopeActivity]
    split
    · rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hC _)]
      congr 2
      rw [mul_assoc C A, mul_pow]
      ring
    · rw [mul_zero]
  have hCard :
      (2 : ℝ≥0∞)^f *
        (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞) =
      (3 : ℝ≥0∞)^m * ENNReal.ofReal (C^f) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    dsimp only [C]
    rw [ENNReal.ofReal_pow hC, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, mul_pow]
    rw [show ((3 : ℕ) : ℝ≥0∞) = 3 by norm_num]
    ac_rfl
  simp_rw [hWide]
  rw [ENNReal.tsum_mul_left, hCard, mul_assoc]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
