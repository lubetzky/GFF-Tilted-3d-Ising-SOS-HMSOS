-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAtRatioTelescope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSubsetEngineering

/-! # Engineering price of moving retained-subset inputs -/

public section

open Filter MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The auxiliary shell's signed coefficient difference is charged
to one changed incoming word at a time. The coefficient of the product
bound is uniform over admissible auxiliary periods at that shell. -/
theorem selectedFiniteWindowSubset_differenceMass_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ : ℝ) (j : ℕ)
      (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      letI : Fact (0 < R*T) := ⟨mul_pos (by positivity) Fact.out⟩
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ ≤ 1/2 → 1 ≤ R*L →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ k, Fin (f k) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ k, Fin (f k) → List (Fin 2)),
        (∀ k l, (dirs k l).length ≤ 2) →
      ∀ (keep : Fin m → Σ k, Fin (src k))
        (U V : ∀ k, VM (f k) (src k)) [∀ k, IsFiniteMeasure (U k).variation]
        [∀ k, IsFiniteMeasure (V k).variation] (factor : ℂ) (a : ℝ), 0 ≤ a →
      let M (k : Fin (r+1)) (μ : VM (f k) (src k)) :=
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂μ.variation
      let ν (X : ∀ k, VM (f k) (src k)) := K.coefficient (selectedTorusGeometryAtRatio D z j L)
        root dirs keep X (fun _ => 1) factor
      let C := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
        ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
          R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
          ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))
      (∀ k, 0 < f k) → (∀ k, M k (U k) < ⊤) → (∀ k, M k (V k) < ⊤) →
      ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(ν U - ν V).variation) ≤
        C * ∑ i, ∏ k, M k (if k = i then U k - V k else if k < i then U k else V k) := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := selectedFiniteWindowSubset_engineeringMass_of_inputMass_atRatio P
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,?_⟩
  intro i z κ j L hL D R T hκ hκ₀' hz hside r m f src β K root dirs hd keep U V
    _ _ factor a ha M ν C hf hU hV
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let : Fact (0 < R*T) := ⟨mul_pos (by dsimp only [R]; positivity) Fact.out⟩
  let X (i k : Fin (r+1)) := if k = i then U k - V k else if k < i then U k else V k
  let weight (x : Pos K.degree m) := referenceUV_torusSteinerWeight (R*T) κ (R • x)
  let F := ENNReal.ofReal ((a * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  have hFin (i k : Fin (r+1)) : M k (X i k) < ⊤ := by
    by_cases h : k = i
    · rw [show X i k = U k - V k from if_pos h]
      refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr ⟨hU k,hV k⟩
    · by_cases h' : k < i
      · simpa only [X, if_neg h, if_pos h'] using hU k
      · simpa only [X, if_neg h, if_neg h'] using hV k
  have hSub : ν U - ν V = ∑ i, ν (X i) :=
    selectedTorusRetainedSubsetAtRatio_sub_eq_sum D z j L K root dirs keep U V (fun _ => 1) factor
  have hPrice (i' : Fin (r+1)) : F * (∫⁻ x, weight x ∂(ν (X i')).variation) ≤
      (∏ k, M k (X i' k)) * C :=
    (H i z κ j L hL hκ hκ₀' hz hside K root dirs hd keep (X i') factor a ha hf (hFin i')).2
  change F * (∫⁻ x, weight x ∂(ν U - ν V).variation) ≤ _
  rw [hSub]
  calc
    _ ≤ F * ∑ i, ∫⁻ x, weight x ∂(ν (X i)).variation :=
      mul_le_mul' le_rfl (referenceUV_weightedVariation_finsetSum_le Finset.univ (fun i => ν (X i)) weight)
    _ = ∑ i, F * (∫⁻ x, weight x ∂(ν (X i)).variation) := Finset.mul_sum ..
    _ ≤ ∑ i, (∏ k, M k (X i k)) * C := Finset.sum_le_sum fun i _ => hPrice i
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- At a fixed arity and retained subset, variation convergence of
each incoming signed word gives variation convergence of the raw
output, at the same incoming ratio on both sides. The auxiliary
period and common ratio may both vary along the filter. -/
theorem selectedFiniteWindowSubset_weightedVariation_tendsto_of_movingInput
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
        (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
        (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
        (hf : ∀ k, 0 < f k) (keep : Fin m → Σ k, Fin (src k)) (factor : ℂ)
        {ι : Type*} (l : Filter ι) (side : ι → {L : ℝ // 0 < L}) (z : ι → ℂ)
        (U V : ι → ∀ k, VM (f k) (src k)) (cap : ℝ≥0∞), cap ≠ ⊤ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (x : ι) := packet7InitialRadius D / 2 * (side x).val
      let M (x : ι) {p q : ℕ} (μ : VM p q) :=
        let : Fact (0 < R*T x) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) (side x).property)⟩
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T x) κ (R • y) ∂μ.variation
      let ν (x : ι) (Y : ∀ k, VM (f k) (src k)) :=
        let : Fact (0 < T x) := ⟨mul_pos (packet7InitialRadius_half_pos D) (side x).property⟩
        K.coefficient (selectedTorusGeometryAtRatio D (z x) j (side x).val)
          root dirs keep Y (fun _ => 1) factor
      (∀ᶠ x in l, ‖z x‖ ≤ 1/2 ∧ 1 ≤ R*(side x).val) →
      (∀ᶠ x in l, ∀ k, M x (U x k) ≤ cap ∧ M x (V x k) ≤ cap) →
      (∀ k, Tendsto (fun x => M x (U x k - V x k)) l (𝓝 0)) →
      Tendsto (fun x => M x (ν x (U x) - ν x (V x))) l (𝓝 0) := by
  classical
  obtain ⟨B,Γ,κ₀,_,_,hκ₀,H⟩ := selectedFiniteWindowSubset_differenceMass_le_atRatio P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i j κ hκ hκ₀' r m f src β K root dirs hd hf keep factor
    ι l side z U V cap hcap D R T M ν hGuard hCap hDiff
  have hR : 0 < R := by dsimp only [R]; positivity
  let F := ENNReal.ofReal ((1 * Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs)))
  let C := ‖factor * (r.factorial : ℂ)⁻¹‖ₑ *
    ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
      R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r)) *
    ((Nat.card (JetKernelOneStepAssignedWickTrees
      (fun k => f k - (K.slots k).card)) : ℝ≥0∞) *
      ENNReal.ofReal ((1 : ℝ)^K.degree * B^r * Γ^(K.pairs-r)))
  have hF : F ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hFin : F⁻¹ * C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hF) (by
    dsimp only [C]
    finiteness)
  let E (x : ι) := ∑ k, cap^r * M x (U x k - V x k)
  have hELim : Tendsto E l (𝓝 0) := by
    have hPow : cap^r ≠ ⊤ := ENNReal.pow_ne_top hcap
    simpa only [E, mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun k _ =>
        ENNReal.Tendsto.const_mul (hDiff k) (Or.inr hPow))
  have hELim' : Tendsto (fun x => (F⁻¹ * C) * E x) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hELim (Or.inr hFin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hELim'
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hGuard,hCap] with x hx hMass
  let : Fact (0 < T x) := ⟨mul_pos (packet7InitialRadius_half_pos D) (side x).property⟩
  let : Fact (0 < R*T x) := ⟨mul_pos hR Fact.out⟩
  have hFV (k : Fin (r+1)) (μ : VM (f k) (src k)) (hμ : M x μ ≤ cap) :
      IsFiniteMeasure μ.variation := by
    let : Nonempty (Fin (f k) ⊕ Fin (src k)) := ⟨.inl ⟨0,hf k⟩⟩
    constructor
    rw [← lintegral_one]
    refine lt_of_le_of_lt (lintegral_mono fun y => ?_) (hμ.trans_lt (lt_top_iff_ne_top.mpr hcap))
    exact referenceUV_torusSteinerWeight_one_le (R*T x) κ hκ (R • y)
  let (k : Fin (r+1)) : IsFiniteMeasure (U x k).variation := hFV k _ (hMass k).1
  let (k : Fin (r+1)) : IsFiniteMeasure (V x k).variation := hFV k _ (hMass k).2
  let Y (i k : Fin (r+1)) := if k = i then U x k - V x k else if k < i then U x k else V x k
  have hOne (i : Fin (r+1)) : (∏ k, M x (Y i k)) ≤ cap^r * M x (U x i - V x i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), show Y i i = U x i - V x i by simp [Y]]
    apply mul_le_mul' _ le_rfl
    calc
      (∏ k ∈ Finset.univ.erase i, M x (Y i k)) ≤ ∏ _k ∈ Finset.univ.erase i, cap := by
        apply Finset.prod_le_prod
        intro k hk
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        by_cases hki' : k < i
        · simpa only [Y, if_neg hki, if_pos hki'] using (hMass k).1
        · simpa only [Y, if_neg hki, if_neg hki'] using (hMass k).2
      _ = cap^r := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have h := H i (z x) κ j (side x).val (side x).property hκ hκ₀' hx.1 hx.2 K root dirs hd
    keep (U x) (V x) factor 1 zero_le_one hf
    (fun k => (hMass k).1.trans_lt (lt_top_iff_ne_top.mpr hcap))
    (fun k => (hMass k).2.trans_lt (lt_top_iff_ne_top.mpr hcap))
  have hp : F * M x (ν x (U x) - ν x (V x)) ≤ C * E x :=
    h.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => hOne k))
  have hTop : F ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← ENNReal.inv_mul_cancel_left hF hTop (b := M x (ν x (U x) - ν x (V x))), mul_assoc]
  exact mul_le_mul' le_rfl hp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
