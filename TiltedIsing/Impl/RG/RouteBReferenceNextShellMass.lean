-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass

/-! # Degree sums at the receiving plane scale -/

public section

open MeasureTheory
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Halving the spatial scale decreases the Steiner moment. At the
same time the engineering price at the next shell costs at most four
times the current price, before the change in field price. -/
private theorem nextShellActivity_le_of_moment {M f m j : ℕ}
    (κ a t : ℝ) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (ht : 0 < t)
    (V : SelectedPlaneWords) (out : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    {H : ℝ≥0∞}
    (hMass : (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
      ∂(V f m out col).variation) ≤ H) :
    let R := ((2 : ℝ)^j)⁻¹
    boundedSourceInputActivity M κ a 1 (j+1) V ⟨f,m,out,col⟩ ≤
      ENNReal.ofReal (4 * (a/t)^f) *
        (ENNReal.ofReal ((t * Real.sqrt R)^f *
          R^(ordinaryJetOrder (selectedPlaneDirections ∘ out) + m) / R^2 / m.factorial) * H) := by
  intro R
  unfold boundedSourceInputActivity
  dsimp only
  split_ifs with h
  · let R' := ((2 : ℝ)^(j+1))⁻¹
    let K := ordinaryJetOrder (selectedPlaneDirections ∘ out) + m
    have hR : 0 < R := by unfold R; positivity
    have hR' : 0 < R' := by unfold R'; positivity
    have hRhalf : R' = (1/2 : ℝ) * R := by
      unfold R R'
      rw [pow_succ, mul_inv, mul_comm, one_div]
    have hRle : R' ≤ R := by rw [hRhalf]; linarith
    have hWeight : (∫⁻ x, referencePlanar_steinerWeight κ (R' • x)
        ∂(V f m out col).variation) ≤ H := by
      refine (lintegral_mono ?_).trans hMass
      intro x
      let : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, h.2.1⟩⟩
      simpa only [← Pi.smul_def, smul_smul, ← hRhalf] using
        referencePlanar_p115_steinerWeight_smul_le (1/2) κ (by norm_num) (by norm_num) hκ (R • x)
    have hEngineering :
        (a * Real.sqrt R')^f * R'^K / R'^2 / m.factorial ≤
          (4 * (a/t)^f) * ((t * Real.sqrt R)^f * R^K / R^2 / m.factorial) := calc
      _ ≤ (a * Real.sqrt R)^f * R^K / R'^2 / m.factorial := by
        gcongr
      _ = _ := by
        rw [hRhalf, mul_pow a, mul_pow t, div_pow]
        field_simp
        ring
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    simp only [one_pow, mul_one]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hEngineering) hWeight
  · simp

/-- A sum over the outgoing labels and degrees is finite at the
receiving price when the incoming activity pays the retained fields.
All source lengths have the same field-price overhead. -/
theorem packet9RouteBReference_nextShellDegreeSum_le
    (M m j : ℕ) (B κ A δ t a : ℝ) (U V : SelectedPlaneWords)
    (hm : m ≤ M) (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hA : 0 < A) (hδ : 0 < δ)
    (ht : 1 ≤ t) (ha : 0 ≤ a) (hReserve : 32 * Real.sqrt (384 / Real.pi^2) ≤ A)
    (hPrice : 2 * (Fintype.card SelectedPlaneLeg : ℝ) * a ≤ t)
    (hMass : ∀ f (out : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3),
      (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
        ∂(V f m out col).variation) ≤
        ∑' d : SelectedPlaneShape (m := m) out, shapeMajorant B κ j U col d) :
    let E := ∑' p, boundedSourceInputActivity M κ (t*A) δ j U p
    (∑' f : ℕ, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
      boundedSourceInputActivity M κ a 1 (j+1) V ⟨f,m,z⟩) ≤
      ENNReal.ofReal (8 * (3 : ℝ)^m * m.factorial / δ^m) *
        E * (∑' r : ℕ, (ENNReal.ofReal B * E)^r) := by
  intro E
  let G := ENNReal.ofReal ((m.factorial : ℝ) / δ^m) *
    E * (∑' r : ℕ, (ENNReal.ofReal B * E)^r)
  let L := Fintype.card SelectedPlaneLeg
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hRatio : (L : ℝ) * (a / t) ≤ 1/2 := by
    rw [← mul_div_assoc, div_le_iff₀ ht']
    linarith only [hPrice]
  have hSlice (f : ℕ) :
      (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        boundedSourceInputActivity M κ a 1 (j+1) V ⟨f,m,z⟩) ≤
        (2⁻¹ : ℝ≥0∞)^f * (ENNReal.ofReal (4 * (3:ℝ)^m) * G) := by
    calc
      _ ≤ ∑' _ : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
          ENNReal.ofReal (4 * (a/t)^f) * G := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        exact (nextShellActivity_le_of_moment κ a t hκ ha ht' V z.1 z.2
          (hMass f z.1 z.2)).trans (mul_le_mul' le_rfl
            (boundedSourceShapeMass_mul_price_le M B κ A δ t j U hB hA hδ ht hReserve z.1 z.2 hm))
      _ = ENNReal.ofReal (((L : ℝ) * (a/t))^f) * (ENNReal.ofReal (4 * (3:ℝ)^m) * G) := by
        have hCard : Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) =
            L^f * 3^m := by
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hCard,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
        have hFactors : ((L : ℝ≥0∞)^f * (3 : ℝ≥0∞)^m) * ENNReal.ofReal (4 * (a/t)^f) =
            ENNReal.ofReal (((L : ℝ) * (a/t))^f) * ENNReal.ofReal (4 * (3:ℝ)^m) := by
          rw [← ENNReal.ofReal_natCast L, ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_pow (Nat.cast_nonneg L), ← ENNReal.ofReal_pow (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow]
          ring
        change (L : ℝ≥0∞)^f * (3 : ℝ≥0∞)^m *
          (ENNReal.ofReal (4 * (a/t)^f) * G) = _
        rw [← mul_assoc, hFactors, mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul' _ le_rfl
        rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat,
          ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (by simpa only [one_div] using hRatio)) f
  refine (ENNReal.tsum_le_tsum hSlice).trans_eq ?_
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  unfold G
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 3
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
