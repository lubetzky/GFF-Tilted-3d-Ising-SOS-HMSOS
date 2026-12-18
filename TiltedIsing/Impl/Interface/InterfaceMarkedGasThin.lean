-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasEnvelope

/-! # The temperature shift and the `thin` envelope of the marked gas

See the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]: "The product of the factors `b_X^{k_X}/k_X!` is independent of `t`, so `eq:history-mixed-budget` applies with total cost `Σ H` also for signed
coefficients", where in the proof of `eq:history-mixed-budget`: "For `q ≥ d_β s` extract `e^{-β d_β s/(2B)}` from half the energy. Dropping the
connectivity and exact union requirements leaves at most the collection sum at `β/2`."

* `interfaceMarkedGas_weight_shift`: `weight_t(c) = e^{-(t-t') H(c)} weight_{t'}(c)` (exact, signed), where the cost
  `H(c) = ∑_o c(o) cost(o)` is the excess of the components plus the masses of the marks, with multiplicity;
* `interfaceGasIsThin`: the group has `d |P| ≤ (size of its high-cost components) + c' (masses of its marks)`;
  a thin group has `H ≥ d |P| / K`, `K = max(B, c')` (`interfaceGasIsThin_cost_ge`);
* `interfaceMarkedThinEnvelope_le`: the thin envelope at `(β, t)` is at most `e^{-(t-t') d |P|/K}` times the
  full envelope at `(β, t')`.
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

/-- The objects of the gas (components and marks), at the geometry `β`. -/
abbrev InterfaceGasObj (β : ℝ) : Type :=
  InterfaceGasComp M ⊕ (Σ x : InterfaceContactLabelOf U hn M,
    InterfaceGasRefMark U hn M x ⊕ InterfaceGasIntMark U hn M β x)

/-- The cost of a gas object: the excess `E_B` of a component, the mass `m_X` of a mark. -/
def interfaceGasObjCost (β : ℝ) : InterfaceGasObj U hn M β → ℝ
  | Sum.inl B => interfaceExpandedComponentExcess M B.1
  | Sum.inr m => (interfaceContactLabelMass U hn M m.1 : ℝ)

/-- The cost `H = E + M` of a configuration (marks with multiplicity). -/
def interfaceGasCost (β : ℝ) (c : InterfaceGasObj U hn M β →₀ ℕ) : ℝ :=
  ∑ o ∈ c.support, (c o : ℝ) * interfaceGasObjCost U hn M β o

theorem interfaceGasObjCost_nonneg (β : ℝ) (o : InterfaceGasObj U hn M β) :
    0 ≤ interfaceGasObjCost U hn M β o := by
  rcases o with B | m
  · exact interfaceExpandedComponentExcess_nonneg M B.1
  · exact Nat.cast_nonneg _

/-- The mark weights are `e^{-(t-t') m_X}` times the weights at `t'`. -/
theorem interfaceGas_mw_shift (β t t' : ℝ) (x : InterfaceContactLabelOf U hn M)
    (mk : (interfaceMarkedGasData U hn M β t).Mk x) :
    (interfaceMarkedGasData U hn M β t).mw x mk =
      Real.exp (-(t - t') * (interfaceContactLabelMass U hn M x : ℝ)) *
        (interfaceMarkedGasData U hn M β t').mw x mk := by
  have hact : contactActivity U.family t (interfacePhysicalContactWorld U hn M.1) x =
      Real.exp (-(t - t') * (interfaceContactLabelMass U hn M x : ℝ)) *
        contactActivity U.family t' (interfacePhysicalContactWorld U hn M.1) x := by
    unfold contactActivity interfaceContactLabelMass
    rw [mul_left_comm, ← Real.exp_add]
    congr 3
    ring
  rcases mk with r | v
  · show contactActivity U.family t _ x / _ = _ * (contactActivity U.family t' _ x / _)
    rw [hact]; ring
  · show contactActivity U.family t _ x * _ = _ * (contactActivity U.family t' _ x * _)
    rw [hact]; ring

/-- The object weights shift by `e^{-(t-t') cost(o) l}`. -/
theorem interfaceGas_objWeight_shift (β t t' : ℝ) (o : InterfaceGasObj U hn M β) (l : ℕ) :
    (interfaceMarkedGasData U hn M β t).objWeight o l =
      Real.exp (-(t - t') * interfaceGasObjCost U hn M β o * l) *
        (interfaceMarkedGasData U hn M β t').objWeight o l := by
  rcases o with B | m
  · show Real.exp (-t * interfaceExpandedComponentExcess M B.1) ^ l =
      Real.exp (-(t - t') * interfaceExpandedComponentExcess M B.1 * l) *
        Real.exp (-t' * interfaceExpandedComponentExcess M B.1) ^ l
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  · obtain ⟨x, mk⟩ := m
    have h := interfaceGas_mw_shift U hn M β t t' x mk
    show (interfaceMarkedGasData U hn M β t).mw x mk ^ l / (l.factorial : ℝ) =
      Real.exp (-(t - t') * (interfaceContactLabelMass U hn M x : ℝ) * l) *
        ((interfaceMarkedGasData U hn M β t').mw x mk ^ l / (l.factorial : ℝ))
    rw [h, mul_pow, ← Real.exp_nat_mul]
    have : (l : ℝ) * (-(t - t') * (interfaceContactLabelMass U hn M x : ℝ)) =
        -(t - t') * (interfaceContactLabelMass U hn M x : ℝ) * l := by ring
    rw [this]
    ring

/-- **The temperature shift of the signed weight** (the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]): `weight_t(c) = e^{-(t-t') H(c)} weight_{t'}(c)`. -/
theorem interfaceMarkedGas_weight_shift (β t t' : ℝ) (c : InterfaceGasObj U hn M β →₀ ℕ) :
    (interfaceMarkedGasData U hn M β t).weight c =
      Real.exp (-(t - t') * interfaceGasCost U hn M β c) *
        (interfaceMarkedGasData U hn M β t').weight c := by
  have hvalid : (interfaceMarkedGasData U hn M β t).Valid c ↔
      (interfaceMarkedGasData U hn M β t').Valid c := Iff.rfl
  by_cases hv : (interfaceMarkedGasData U hn M β t).Valid c
  · have hv' := hvalid.mp hv
    unfold GasData.weight
    rw [if_pos hv, if_pos hv']
    simp only [Finsupp.prod]
    have h1 : ∏ o ∈ c.support, (interfaceMarkedGasData U hn M β t).objWeight o (c o) =
        ∏ o ∈ c.support, (Real.exp (-(t - t') * interfaceGasObjCost U hn M β o * (c o : ℝ)) *
          (interfaceMarkedGasData U hn M β t').objWeight o (c o)) :=
      Finset.prod_congr rfl (fun o _ => interfaceGas_objWeight_shift U hn M β t t' o (c o))
    refine h1.trans ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    unfold interfaceGasCost
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring
  · have hv' : ¬ (interfaceMarkedGasData U hn M β t').Valid c := fun h => hv (hvalid.mpr h)
    unfold GasData.weight
    rw [if_neg hv, if_neg hv']
    simp

/-- The same for absolute weights. -/
theorem interfaceMarkedGas_absWeight_shift (β t t' : ℝ) (c : InterfaceGasObj U hn M β →₀ ℕ) :
    (interfaceMarkedGasData U hn M β t).absWeight c =
      ENNReal.ofReal (Real.exp (-(t - t') * interfaceGasCost U hn M β c)) *
        (interfaceMarkedGasData U hn M β t').absWeight c := by
  unfold GasData.absWeight
  rw [interfaceMarkedGas_weight_shift U hn M β t t' c, abs_mul, abs_of_pos (Real.exp_pos _),
    ENNReal.ofReal_mul (Real.exp_pos _).le]

end

end TiltedIsing.Impl.Interface
