-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneComparison

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- For the finitely many vertices of a placed history, the engineering
mass supplies a common spatial integral bound and convergence of each
signed incoming word. -/
theorem nativeHistoryWordInputs_of_familyMass
    {I X : Type*} {m n : ℕ} (l : Filter X)
    (f : I → ℕ) (slots : ∀ i, Nonempty (Fin (f i) ⊕ Fin m))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (pick : Fin n → I)
    (T : X → {t : ℝ // 0 < t}) (κ ρ R : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    (U : X → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hV : nativeJetPlaneFamilyMass f κ ρ R R dirs V ≤ B)
    (hU : ∀ᶠ x in l, nativeJetFamilyMassAt f (T x).val κ ρ R R dirs (U x) ≤ B)
    (hCmp : Tendsto (fun x => nativeJetFamilyMassAt f (T x).val κ ρ R R dirs (U x - V)) l (𝓝 0)) :
    let mass (x : X) (i : I) (μ : VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :=
      let : Fact (0 < R*(T x).val) := ⟨mul_pos hR (T x).property⟩
      ∫⁻ y, referenceUV_torusSteinerWeight (R*(T x).val) κ (R • y) ∂μ.variation
    (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V (pick k)).variation) < ⊤) ∧
    (∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ᶠ x in l, ∀ k,
      mass x (pick k) (U x (pick k)) ≤ M ∧ mass x (pick k) (V (pick k)) ≤ M) ∧
    ∀ k, Tendsto (fun x => mass x (pick k) (U x (pick k) - V (pick k))) l (𝓝 0) := by
  intro mass
  let price (i : I) := ENNReal.ofReal
    (ρ^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i) + m) / R^2)
  have hp (i : I) : price i ≠ 0 := by dsimp [price]; positivity
  have hInv (i : I) : (price i)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (hp i)
  have hUndo (i : I) {a b : ℝ≥0∞} (h : price i * a ≤ b) : a ≤ (price i)⁻¹ * b := by
    have hh := mul_le_mul' (show (price i)⁻¹ ≤ (price i)⁻¹ from le_rfl) h
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (hp i) ENNReal.ofReal_ne_top, one_mul] at hh
  have hWord (x : X) (i : I)
      (Y : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ) :
      mass x i (Y i) ≤ (price i)⁻¹ * nativeJetFamilyMassAt f (T x).val κ ρ R R dirs Y := by
    apply hUndo i
    let : Fact (0 < R*(T x).val) := ⟨mul_pos hR (T x).property⟩
    simp only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR (T x).property)]
    exact ENNReal.le_tsum (f := fun i => nativeJetMass (T x).val κ ρ R R (dirs i) (Y i)) i
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h := hUndo (pick k) ((ENNReal.le_tsum (f := fun i => price i *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V i).variation) (pick k)).trans hV)
    exact h.trans_lt (ENNReal.mul_lt_top (hInv (pick k)).lt_top hB.lt_top)
  · refine ⟨∑ k, (price (pick k))⁻¹ * B, ?_, ?_⟩
    · exact (ENNReal.sum_lt_top.mpr fun k _ =>
        ENNReal.mul_lt_top (hInv (pick k)).lt_top hB.lt_top).ne
    · filter_upwards [hU] with x hx k
      have hk : (price (pick k))⁻¹ * B ≤ ∑ k, (price (pick k))⁻¹ * B :=
        Finset.single_le_sum (f := fun k => (price (pick k))⁻¹ * B)
          (fun _ _ => zero_le) (Finset.mem_univ k)
      have hVx := (nativeJetFamilyMassAt_le_plane f slots (T x).val κ ρ R R hκ dirs V).trans hV
      exact ⟨(hWord x (pick k) (U x)).trans ((mul_le_mul' le_rfl hx).trans hk),
        (hWord x (pick k) V).trans ((mul_le_mul' le_rfl hVx).trans hk)⟩
  · intro k
    have hLim : Tendsto (fun x => (price (pick k))⁻¹ *
        nativeJetFamilyMassAt f (T x).val κ ρ R R dirs (U x - V)) l (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := (price (pick k))⁻¹) hCmp (Or.inr (hInv _))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ => bot_le) (fun x => hWord x (pick k) (U x - V))

end TiltedIsing.Impl.Reference.Packet7R1
