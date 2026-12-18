-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasThin

/-! # The `thin` predicate of a gas group and the thin envelope bound

See the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]: "sum the absolute weight of each summand into its `thin` envelope if `q ≥ d_β|P|` and into its `fat` envelope otherwise", where `q` is the total
size of the high-cost base groups of the group and `s` the size of its enlarged pattern; "Summing `|Q| ≤ BH` over these groups gives `q ≤ B Σ H`".

A component `B` of the gas is high-cost when `|Q_B| ≤ B_c E_B` (`Q_B` the expanded footprint, before the
witness enlargement); a mark is a high-cost group of its own with size at most `c' m_X`
(`interfaceMarkFaces_card_le`: `c' = 6 C_0`).  A configuration `g` is `thin` if
`d |pattern g| ≤ (size of its high-cost components) + c' (masses of its marks, counted once)`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical ENNReal symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
  (M : RootingVolumeTorusTiling n Θ₁ Θ₂)

/-- The size an object contributes to the high-cost mass: `|Q_B|` for a high-cost component, `0` otherwise. -/
def interfaceGasObjSize (β Bc : ℝ) : InterfaceGasObj U hn M β → ℝ
  | Sum.inl B =>
      if ((interfaceExpandedComponentPattern M B.1).card : ℝ) ≤
          Bc * interfaceExpandedComponentExcess M B.1
      then ((interfaceExpandedComponentPattern M B.1).card : ℝ) else 0
  | Sum.inr _ => 0

/-- The mass an object contributes to the mark mass: `m_X` for a mark, `0` for a component. -/
def interfaceGasObjMark (β : ℝ) : InterfaceGasObj U hn M β → ℝ
  | Sum.inl _ => 0
  | Sum.inr m => (interfaceContactLabelMass U hn M m.1 : ℝ)

/-- The `thin` predicate of a configuration of the gas at geometry `β` and weight temperature `t`
(the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]); the pattern does not depend on `t` (`interfaceMarkedGas_pattern_eq`). -/
def interfaceGasIsThin (β t Bc c' d : ℝ) (c : (interfaceMarkedGasData U hn M β t).Config) : Prop :=
  d * (((interfaceMarkedGasData U hn M β t).pattern c).card : ℝ) ≤
    ∑ o ∈ c.support, (interfaceGasObjSize U hn M β Bc o + c' * interfaceGasObjMark U hn M β o)

theorem interfaceGasObj_thin_le (β Bc c' : ℝ) (hBc : 0 ≤ Bc) (hc' : 0 ≤ c')
    (o : InterfaceGasObj U hn M β) :
    interfaceGasObjSize U hn M β Bc o + c' * interfaceGasObjMark U hn M β o ≤
      max Bc c' * interfaceGasObjCost U hn M β o := by
  rcases o with B | m
  · have hE := interfaceExpandedComponentExcess_nonneg M B.1
    have hmax : Bc ≤ max Bc c' := le_max_left _ _
    show (if ((interfaceExpandedComponentPattern M B.1).card : ℝ) ≤
        Bc * interfaceExpandedComponentExcess M B.1
        then ((interfaceExpandedComponentPattern M B.1).card : ℝ) else 0) + c' * 0 ≤
      max Bc c' * interfaceExpandedComponentExcess M B.1
    split_ifs with h
    · nlinarith
    · nlinarith
  · have hm : (0 : ℝ) ≤ (interfaceContactLabelMass U hn M m.1 : ℝ) := Nat.cast_nonneg _
    have hmax : c' ≤ max Bc c' := le_max_right _ _
    show (0 : ℝ) + c' * (interfaceContactLabelMass U hn M m.1 : ℝ) ≤
      max Bc c' * (interfaceContactLabelMass U hn M m.1 : ℝ)
    nlinarith

/-- A `thin` group has cost at least `d |pattern| / K`, `K = max(B_c, c')` (Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem interfaceGasIsThin_cost_ge (β t Bc c' d : ℝ) (hBc : 0 ≤ Bc) (hc' : 0 ≤ c')
    (c : (interfaceMarkedGasData U hn M β t).Config) (hthin : interfaceGasIsThin U hn M β t Bc c' d c) :
    d * (((interfaceMarkedGasData U hn M β t).pattern c).card : ℝ) ≤
      max Bc c' * interfaceGasCost U hn M β c := by
  refine hthin.trans ?_
  unfold interfaceGasCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun o ho => ?_
  refine (interfaceGasObj_thin_le U hn M β Bc c' hBc hc' o).trans ?_
  have hK : 0 ≤ max Bc c' := le_trans hBc (le_max_left _ _)
  have hco : (1 : ℝ) ≤ (c o : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ho)
  have hcost := interfaceGasObjCost_nonneg U hn M β o
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hcost hco) hK

/-- The footprints of the gas objects do not depend on the weight temperature. -/
theorem interfaceMarkedGas_foot_eq (β t t' : ℝ) :
    (interfaceMarkedGasData U hn M β t).foot = (interfaceMarkedGasData U hn M β t').foot := by
  funext o
  rcases o with B | m <;> rfl

theorem interfaceMarkedGas_ov_eq (β t t' : ℝ) :
    (interfaceMarkedGasData U hn M β t).ov = (interfaceMarkedGasData U hn M β t').ov := by
  funext o o'
  unfold GasData.ov
  rw [interfaceMarkedGas_foot_eq U hn M β t t']

theorem interfaceMarkedGas_pattern_eq (β t t' : ℝ) (c : (interfaceMarkedGasData U hn M β t).Config) :
    (interfaceMarkedGasData U hn M β t).pattern c = (interfaceMarkedGasData U hn M β t').pattern c := by
  unfold GasData.pattern
  rw [interfaceMarkedGas_foot_eq U hn M β t t']
  rfl

/-- The groups at a pattern do not depend on the weight temperature. -/
theorem interfaceMarkedGas_groupsAt_iff (β t t' : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (g : (interfaceMarkedGasData U hn M β t).Config) :
    (IsGroup (interfaceMarkedGasData U hn M β t).ov g ∧
        (interfaceMarkedGasData U hn M β t).pattern g = P) ↔
      (IsGroup (interfaceMarkedGasData U hn M β t').ov g ∧
        (interfaceMarkedGasData U hn M β t').pattern g = P) := by
  rw [interfaceMarkedGas_ov_eq U hn M β t t', interfaceMarkedGas_pattern_eq U hn M β t t' g]
  exact Iff.rfl

/-- The `thin` envelope at the pattern `P`: the sum of the absolute activities of the `thin` groups with pattern `P`. -/
def interfaceGasThinEnvelope (β t Bc c' d : ℝ) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) : ℝ≥0∞ :=
  ∑' g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
    if interfaceGasIsThin U hn M β t Bc c' d g.1 then
      (interfaceMarkedGasData U hn M β t).absWeight g.1 else 0

/-- **Extraction of half the energy** (the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]): the `thin` envelope at `(β, t)` is at most
`e^{-(t-t') d |P| / K}` times the full envelope at `(β, t')` (the same geometry), for `t' ≤ t`. -/
theorem interfaceGasThinEnvelope_le (β t t' Bc c' d : ℝ) (hBc : 0 ≤ Bc) (hc' : 0 ≤ c')
    (hK : 0 < max Bc c') (htt : t' ≤ t) (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    interfaceGasThinEnvelope U hn M β t Bc c' d P ≤
      ENNReal.ofReal (Real.exp (-(t - t') * d * (P.card : ℝ) / max Bc c')) *
        interfaceMarkedPatternEnvelope U hn M β t' P := by
  unfold interfaceGasThinEnvelope
  calc ∑' g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
        (if interfaceGasIsThin U hn M β t Bc c' d g.1 then
          (interfaceMarkedGasData U hn M β t).absWeight g.1 else 0)
      ≤ ∑' g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
          ENNReal.ofReal (Real.exp (-(t - t') * d * (P.card : ℝ) / max Bc c')) *
            (interfaceMarkedGasData U hn M β t').absWeight g.1 := by
        refine ENNReal.tsum_le_tsum fun g => ?_
        by_cases hth : interfaceGasIsThin U hn M β t Bc c' d g.1
        · rw [if_pos hth, interfaceMarkedGas_absWeight_shift U hn M β t t' g.1]
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) _
          have hpat : (((interfaceMarkedGasData U hn M β t).pattern g.1).card : ℝ) = (P.card : ℝ) := by
            rw [g.2.2]
          have hge := interfaceGasIsThin_cost_ge U hn M β t Bc c' d hBc hc' g.1 hth
          rw [hpat] at hge
          have hcost : d * (P.card : ℝ) / max Bc c' ≤ interfaceGasCost U hn M β g.1 := by
            rw [div_le_iff₀ hK]; linarith
          have := mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr htt)
          calc -(t - t') * interfaceGasCost U hn M β g.1
              ≤ -((t - t') * (d * (P.card : ℝ) / max Bc c')) := by linarith
            _ = -(t - t') * d * (P.card : ℝ) / max Bc c' := by ring
        · rw [if_neg hth]; exact bot_le
    _ = ENNReal.ofReal (Real.exp (-(t - t') * d * (P.card : ℝ) / max Bc c')) *
          ∑' g : (interfaceMarkedGasData U hn M β t).GroupsAt P,
            (interfaceMarkedGasData U hn M β t').absWeight g.1 := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (Real.exp (-(t - t') * d * (P.card : ℝ) / max Bc c')) *
          interfaceMarkedPatternEnvelope U hn M β t' P := by
        congr 1
        exact (Equiv.subtypeEquivRight (interfaceMarkedGas_groupsAt_iff U hn M β t t' P)).tsum_eq
          (fun g : (interfaceMarkedGasData U hn M β t').GroupsAt P =>
            (interfaceMarkedGasData U hn M β t').absWeight g.1)

end

end TiltedIsing.Impl.Interface

/-!
## Statement

* Source: the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`] (`thin` split `q ≥ d_β s`; extraction of half the energy).
* `interfaceGasIsThin U hn M β t Bc c' d c`: the gas-level `thin` predicate (own formalization): `d |pattern c| ≤
  ∑_{o ∈ supp c} (size_Bc(o) + c' mass(o))`, where a component `B` has `size_Bc = |Q_B|` if high-cost
  (`|Q_B| ≤ Bc E_B`, `Q_B` the expanded footprint) and `0` otherwise, and a mark has `mass = m_X` (counted once, as in
  `interfaceMarkedIsThin`).  It is NOT shown here to coincide with the earlier `interfaceMarkedIsThin` on pairs `(A,L)`.
* `interfaceGasIsThin_cost_ge`: a thin configuration has `d |pattern| ≤ max(Bc,c') · H`.  PROVEN, premises `0 ≤ Bc, c'`.
* `interfaceGasThinEnvelope_le β t t' Bc c' d`: premises `0 ≤ Bc`, `0 ≤ c'`, `0 < max Bc c'`, `t' ≤ t`; conclusion
  `thin envelope(β,t) ≤ exp(-(t-t') d |P| / max Bc c') · envelope(β,t')`.  PROVEN.  (geometry `β` held fixed.)
-/
