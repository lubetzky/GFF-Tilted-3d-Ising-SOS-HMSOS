-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumMaskedChildren

/-! # Quantitative child activities of the shell-zero vacuum history -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The activity at a given complete field label, before the source
engineering factor. The empty word uses the ordinary field pin.
A positive word uses its absolute field slice. -/
@[expose] noncomputable def vacuumInitialLabelBudget {D : KernelChart}
    (B : Item5PrimitivePrefix D) (κ s : ℝ) (w : SourceWord)
    (n : ℕ) (l : Fin n → JetLeg) : ℝ :=
  match w with
  | [] => wickChildLabelBudget B.ordinary κ s l
  | _ :: _ => (item5VacuumSourceLabelSlice (Item5Expansion.positiveWords B.initial) s w n l).toReal

/-- From the two initial endpoint budgets, obtain the masked complete
label activity of any allocated child. A child carrying a source can
also supply the absolute field sum, with the very same activity. -/
theorem vacuumInitialMaskedEnvelope_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (w : SourceWord) (n : ℕ) (pivot : Fin (n + 2))
    (mask : (Fin (n + 2) → JetLeg) → Prop) {κ b ρ : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) (hρ : 0 < ρ) {C : ENNReal} (hC : C < ⊤) :
    let s := infraredScale D.shell 0
    wickJoinedNormAt B.ordinary κ b s < ⊤ →
    item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b s ρ ≤ C →
    let K (l : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :=
      (s : ℂ) ^ jetWordOrder l * (if mask l then B.sourcePrepared 0 w (n + 2) l x else 0)
    let M := ∑ l, if mask l then B.vacuumInitialLabelBudget κ s w (n + 2) l else 0
    (∃ A : {z : Fin (n + 2) → JetLeg × Pt // (z pivot).2 = 0} → ℝ,
      (∀ z, 0 ≤ A z) ∧ Summable A ∧
      (∀ t z, ‖K (Prod.fst ∘ z.val) (fun i => (z.val i).2 + t)‖ ≤ A z) ∧
      (∑' z, A z) = M) ∧
    (w ≠ [] → Summable (fun z => ‖K (Prod.fst ∘ z) (Prod.snd ∘ z)‖) ∧
      (∑' z, ‖K (Prod.fst ∘ z) (Prod.snd ∘ z)‖) = M) := by
  intro s hO hMass K M
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  cases w with
  | nil =>
    refine ⟨?_, fun h => (h rfl).elim⟩
    have hK := B.sourcePrepared_zero_eq_endpoint hz []
    simpa only [K, M, vacuumInitialLabelBudget, hK] using
      item5_vacuumOrdinaryMaskedEnvelope_of_joinedNorm B.ordinary hκ hb hs hO n pivot mask
  | cons a w =>
    let U := Item5Expansion.positiveWords B.initial
    let e : Fin (w.length + 1) → CoefficientRgEdge := (a :: w).get
    have he : List.ofFn e = a :: w := List.ofFn_get _
    have hfin : (∑ l, item5VacuumSourceLabelSlice U s (a :: w) (n + 2) l) < ⊤ := by
      rw [← he]
      exact item5_vacuumSourceLabelSlices_lt_top_of_endpointMass U e n hκ hb hs hρ hC hMass
    have hM :
        (∑ l, if mask l then item5VacuumSourceLabelSlice U s (a :: w) (n + 2) l else 0).toReal =
        M := by
      rw [ENNReal.toReal_sum (fun l _ => ?_)]
      · unfold M vacuumInitialLabelBudget
        exact Finset.sum_congr rfl (fun l _ => by split_ifs <;> simp [U])
      · by_cases hm : mask l
        · rw [ite_eq_left hm]
          exact ((Finset.single_le_sum (f := item5VacuumSourceLabelSlice U s (a :: w) (n + 2))
            (fun _ _ => zero_le) (Finset.mem_univ l)).trans_lt hfin).ne
        · simp [hm]
    have hK : B.sourcePrepared 0 (a :: w) = U (a :: w) :=
      B.sourcePrepared_zero_eq_endpoint hz (a :: w)
    refine ⟨?_, fun _ => ?_⟩
    · simpa only [K, hK, hM] using
        item5_vacuumSourceMaskedEnvelope_of_finite U s hs (a :: w) (n + 2) pivot mask hfin
    · simpa only [K, hK, hM] using
        item5_vacuumSourceMaskedSlice_sum U s hs (a :: w) (n + 2) mask hfin

/-- All the quantitative child budgets come from the endpoint norms.
Only empty allocations spend the ordinary activity. The source
engineering factor is indexed by the actual length of the subword. -/
theorem vacuumInitialLabelActivity_le_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (w : SourceWord)
    {κ b ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hρ : 0 < ρ)
    {C δ : ENNReal} (hδ : δ < ⊤) :
    let s := infraredScale D.shell 0
    wickJoinedNormAt B.ordinary κ b s ≤ δ →
    item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b s ρ ≤ C →
    wickSineLabelActivity b s (fun n l => s ^ w.length * B.vacuumInitialLabelBudget κ s w n l) ≤
      (if w = [] then δ else 1) * (max 1 C * max 1 (ENNReal.ofReal ρ)⁻¹) ^ w.length := by
  intro s hO hMass
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  cases w with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul, if_true, mul_one, vacuumInitialLabelBudget]
    rw [wickSineLabelActivity_child_eq_joinedNormAt_of_finite B.ordinary κ b s hb hs (hO.trans_lt hδ)]
    exact hO
  | cons a w =>
    let U := Item5Expansion.positiveWords B.initial
    let e : Fin (w.length + 1) → CoefficientRgEdge := (a :: w).get
    have he : List.ofFn e = a :: w := List.ofFn_get _
    have h := item5_vacuumSourceActivity_le_of_endpointMass U e hκ hb hs hρ hMass
    rw [he] at h
    simp only [List.cons_ne_nil, if_false, one_mul, List.length_cons, vacuumInitialLabelBudget]
    refine h.trans ?_
    rw [div_eq_mul_inv, ENNReal.ofReal_pow hρ.le, ENNReal.inv_pow, mul_pow]
    exact mul_le_mul' ((le_max_right 1 C).trans
      (le_self_pow₀ (le_max_left 1 C) (Nat.succ_ne_zero w.length)))
      (pow_le_pow_left' (le_max_right _ _) _)

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
