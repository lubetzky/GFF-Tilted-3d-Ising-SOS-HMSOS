-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorSectorPassage
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceEnvelope
import TiltedIsing.Impl.RG.FiniteWindowMarkedEngineeringEnvelope

/-! # Variation prices for the marked successor at arbitrary source order -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A summable engineering price over an ordered sector gives a
variation price on the full word index. Division by the positive
engineering coefficient retains the degree reserve in the activity sum. -/
theorem packet9MarkedSectorVariationEnvelope_of_engineeringPrice {m : ℕ}
    (cap : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (E : SectorWord m → ℝ≥0∞) (hE : (∑' q, E q) < ⊤) :
    let R := ((2 : ℝ)^j)⁻¹
    let tag (q : SectorWord m) : PlaneInputIndex := ⟨q.1,m,q.2⟩
    let c (q : SectorWord m) := ENNReal.ofReal
      (ρ^q.1 * (Real.sqrt R)^q.1 *
        R^(ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) + m) / R^2)
    ∃ M : PlaneInputIndex → ℝ≥0∞, (∀ p, M p < ⊤) ∧
      (∀ δ : ℝ, 0 ≤ δ →
        (∑' p, packet9MarkedEnvelopeActivity cap ρ δ j M p) ≤
          ENNReal.ofReal (δ^m/m.factorial) * ∑' q, E q) ∧
      ∀ q x, c q * x ≤ E q → x ≤ M (tag q) := by
  classical
  intro R tag c
  have ht : Function.Injective tag := by
    intro ⟨f,x⟩ ⟨g,y⟩ h
    change (⟨f,m,x⟩ : PlaneInputIndex) = ⟨g,m,y⟩ at h
    cases h
    rfl
  let e : PlaneInputIndex → ℝ≥0∞ := Function.extend tag E 0
  have heSum : (∑' p, e p) = ∑' q, E q := by
    apply HasSum.tsum_eq
    exact (hasSum_extend_zero ht).mpr ENNReal.summable.hasSum
  have he : (∑' p, e p) < ⊤ := heSum.trans_lt hE
  obtain ⟨M,hM,hAct,hMass⟩ := packet9MarkedVariationEnvelope_of_engineeringPrice cap ρ hρ j e he
  refine ⟨M,hM,?_,?_⟩
  · intro δ hδ
    rw [← heSum,← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro p
    by_cases hp : Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ cap
    · rw [hAct δ hδ p hp]
      by_cases h : p ∈ Set.range tag
      · obtain ⟨q,rfl⟩ := h
        rfl
      · have he₀ : e p = 0 := Function.extend_apply' _ _ _ h
        simp only [he₀,mul_zero,le_rfl]
    · obtain ⟨f,m,β,col⟩ := p
      simp [packet9MarkedEnvelopeActivity,hp]
  · intro q x hx
    let A := Function.update (0 : PlaneInputIndex → ℝ≥0∞) (tag q) x
    have hA (p : PlaneInputIndex) :
        ENNReal.ofReal (ρ^p.1 * (Real.sqrt R)^p.1 *
          R^(ordinaryJetOrder (selectedPlaneDirections ∘ p.2.2.1) + p.2.1) / R^2) * A p ≤ e p := by
      by_cases hp : p = tag q
      · subst p
        simpa only [A,Function.update_self,e,ht.extend_apply] using hx
      · simp [A,Function.update_of_ne hp]
    simpa only [A,Function.update_self] using hMass A hA (tag q)

/-- The sector price can be chosen before reading any of the outgoing
colours. Its variation bounds use the outgoing dyadic radius and exactly
the same engineering coefficient for the torus and plane word. -/
theorem packet9MarkedSuccessorSectorPrice_of_engineeringPrices {m : ℕ}
    (cap : ℕ) (κ ρ : ℝ) (hρ : 0 < ρ) (j : ℕ)
    (E : (Fin m → Fin 3) → SectorWord m → ℝ≥0∞)
    (hE : ∀ col, (∑' q, E col q) < ⊤) :
    let R := ((2 : ℝ)^j)⁻¹ / 2
    let tag (q : SectorWord m) : PlaneInputIndex := ⟨q.1,m,q.2⟩
    ∃ M : PlaneInputIndex → ℝ≥0∞, (∀ p, M p < ⊤) ∧
      (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 (j+1) M p) < ⊤ ∧
      (∀ (q : SectorWord m) (T : ℝ) [Fact (0 < R*T)] (μ : VM q.1 m),
        nativeJetMass T κ ρ R R (selectedPlaneDirections ∘ q.2.1) μ ≤ E q.2.2 q →
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂μ.variation) ≤ M (tag q)) ∧
      ∀ (q : SectorWord m) (μ : VM q.1 m),
        nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ ρ R R
          (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => μ) ≤ E q.2.2 q →
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation) ≤ M (tag q) := by
  classical
  intro R tag
  let e (q : SectorWord m) := E q.2.2 q
  have hSum (F : Finset (Fin m → Fin 3)) :
      (∑' q, ∑ col ∈ F, E col q) = ∑ col ∈ F, ∑' q, E col q := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert col F hcol ih =>
      simp only [Finset.sum_insert hcol, ENNReal.tsum_add, ih]
  have he : (∑' q, e q) < ⊤ := by
    refine (ENNReal.tsum_le_tsum (g := fun q => ∑ col, E col q) (fun q => ?_)).trans_lt ?_
    · exact Finset.single_le_sum (f := fun col => E col q) (fun _ _ => bot_le) (Finset.mem_univ q.2.2)
    · rw [hSum]
      exact ENNReal.sum_lt_top.mpr fun col _ => hE col
  obtain ⟨M,hM,hActivity,hPrice⟩ := packet9MarkedSectorVariationEnvelope_of_engineeringPrice cap ρ hρ (j+1) e he
  have hR : ((2 : ℝ)^(j+1))⁻¹ = R := by
    change stagedScale (j+1) = stagedScale j / 2
    exact stagedScale_succ j
  refine ⟨M,hM,(hActivity 1 zero_le_one).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top he),?_,?_⟩
  · intro q T hT μ hμ
    apply hPrice q
    rw [hR]
    exact hμ
  · intro q μ hμ
    apply hPrice q
    rw [hR]
    simpa only [nativeJetPlaneFamilyMass,tsum_fintype,Finset.univ_unique,Finset.sum_singleton] using hμ

/-- The same period and cutoff tails suffice for the bounds and signed
grouping of every colour in a selected outgoing sector. -/
theorem FiniteWindowSuccessorSectorPassage.jointMarkedPrice {D : AdaptedInfraredCutoffData}
    {j : ℕ} (cap : ℕ) {κ κ' ρ : ℝ} (hρ : 0 < ρ) {m : ℕ}
    {Signed : (Fin m → Fin 3) → Window → (∀ q : SectorWord m, VM q.1 m) → Prop}
    (S : ∀ col, FiniteWindowSuccessorSectorPassage D j κ κ' ρ m (Signed col)) :
    let R := ((2 : ℝ)^j)⁻¹ / 2
    let T (L : ℝ) := packet7InitialRadius D/2*L
    let tag (q : SectorWord m) : PlaneInputIndex := ⟨q.1,m,q.2⟩
    let Side := {L : ℝ // 0 < L}
    let ell : Filter Side := comap Subtype.val atTop
    let U (L : Side) (N : ℕ) (q : SectorWord m) := (S q.2.2).cutoff L N q
    let V (L : Side) (q : SectorWord m) := (S q.2.2).physical L q
    let Y (q : SectorWord m) := (S q.2.2).plane q
    let mass (η : ℝ) (L : Side) (q : SectorWord m) (μ : VM q.1 m) :=
      letI : Fact (0 < R*T L.val) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T L.val) η (R • x) ∂μ.variation
    ∃ M : PlaneInputIndex → ℝ≥0∞, (∀ p, M p < ⊤) ∧
      (∑' p, packet9MarkedEnvelopeActivity cap ρ 1 (j+1) M p) < ⊤ ∧
      (∀ q, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(Y q).variation) ≤ M (tag q)) ∧
      (∀ᶠ L in ell,
        (∀ q, 0 < q.1 → mass κ' L q (V L q) ≤ M (tag q)) ∧
        (∀ᶠ N : ℕ in atTop,
          (∀ col, Signed col ⟨D,L.val,L.property,N⟩ ((S col).cutoff L N)) ∧
          ∀ q, 0 < q.1 → mass κ' L q (U L N q) ≤ M (tag q)) ∧
        ∀ q, 0 < q.1 → Tendsto (fun N => VectorMeasure.etvDist (U L N q) (V L q)) atTop (𝓝 0)) ∧
      ∀ q, Tendsto (fun L => mass κ L q (V L q - Y q)) ell (𝓝 0) := by
  intro R T tag Side ell U V Y mass
  obtain ⟨M,hM,hAct,hTorus,hPlane⟩ := packet9MarkedSuccessorSectorPrice_of_engineeringPrices
    cap κ' ρ hρ j (fun col => (S col).price) (fun col => (S col).price_lt_top)
  refine ⟨M,hM,hAct,fun q => hPlane q (Y q) ((S q.2.2).plane_le q),?_,?_⟩
  · filter_upwards [eventually_all.mpr (fun col => (S col).physical_rows)] with L hL
    letI : Fact (0 < R*T L.val) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    refine ⟨fun q hq => hTorus q (T L.val) (V L q) ((hL q.2.2).1 q hq),?_,
      fun q hq => (hL q.2.2).2.2 q hq⟩
    filter_upwards [eventually_all.mpr (fun col => (hL col).2.1)] with N hN
    exact ⟨fun col => (hN col).1,fun q hq => hTorus q (T L.val) (U L N q) ((hN q.2.2).2 q hq)⟩
  · exact fun q => (S q.2.2).period_tendsto q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
