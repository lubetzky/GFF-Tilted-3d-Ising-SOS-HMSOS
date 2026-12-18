-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryPatternTransport

/-! # Energy extraction for the actual auxiliary signed gas -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- The cost of an actual gas object is its history excess or its label mass. -/
def auxiliaryLiftFirstGasObjectCost : (auxiliaryLiftFirstNormalizedGasData U s 0).Obj → ℝ
  | .inl B => B.val.history.excess
  | .inr ⟨.inl m, _⟩ => U.family.mass (some s) m.1
  | .inr ⟨.inr x, _⟩ => U.family.mass (some s) x

/-- Total cost, with each marked occurrence counted at its multiplicity. -/
def auxiliaryLiftFirstGasCost (g : (auxiliaryLiftFirstNormalizedGasData U s 0).Config) : ℝ :=
  ∑ o ∈ g.support, (g o : ℝ) * auxiliaryLiftFirstGasObjectCost U s o

private theorem liftFirstContactActivity_shift (t u : ℝ) (x : U.family.Label (some s)) :
    contactActivity U.family t (some s) x =
      Real.exp (-(t - u) * (U.family.mass (some s) x : ℝ)) * contactActivity U.family u (some s) x := by
  unfold contactActivity
  rw [mul_left_comm, ← Real.exp_add]
  congr 3
  ring

/-- Temperature changes the weight of every labelled object by the Boltzmann
factor of its retained cost and multiplicity. -/
theorem auxiliaryLiftFirstGasObjectWeight_shift (t u : ℝ) (o : (auxiliaryLiftFirstNormalizedGasData U s 0).Obj) (l : ℕ) :
    (auxiliaryLiftFirstNormalizedGasData U s t).objWeight o l =
      Real.exp (-(t - u) * auxiliaryLiftFirstGasObjectCost U s o * l) *
        (auxiliaryLiftFirstNormalizedGasData U s u).objWeight o l := by
  have pow_shift {a b H : ℝ} (ha : a = Real.exp (-(t - u) * H) * b) :
      a ^ l / (l.factorial : ℝ) =
        Real.exp (-(t - u) * H * l) * (b ^ l / (l.factorial : ℝ)) := by
    rw [ha, mul_pow, ← Real.exp_nat_mul, mul_comm (l : ℝ)]
    ring
  rcases o with B | ⟨x, a⟩
  · change Real.exp (-t * B.val.history.excess) ^ l =
      Real.exp (-(t - u) * B.val.history.excess * l) * Real.exp (-u * B.val.history.excess) ^ l
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  · rcases x with m | x
    · change auxiliaryReferenceMarkWeight U s t m ^ l / _ =
        Real.exp (-(t - u) * (U.family.mass (some s) m.1 : ℝ) * l) *
          (auxiliaryReferenceMarkWeight U s u m ^ l / _)
      apply pow_shift
      unfold auxiliaryReferenceMarkWeight
      rw [liftFirstContactActivity_shift U s t u m.1]
      ring
    · change auxiliaryLiftFirstNormalizedInteractionWeight U s t a.val x ^ l / _ =
        Real.exp (-(t - u) * (U.family.mass (some s) x : ℝ) * l) *
          (auxiliaryLiftFirstNormalizedInteractionWeight U s u a.val x ^ l / _)
      apply pow_shift
      unfold auxiliaryLiftFirstNormalizedInteractionWeight
      rw [liftFirstContactActivity_shift U s t u x]
      ring

/-- Changing temperature retains the same valid groups and gives exactly
the Boltzmann factor of their total excess plus mark mass. -/
theorem auxiliaryLiftFirstGasWeight_shift (t u : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s 0).Config) :
    (auxiliaryLiftFirstNormalizedGasData U s t).weight g =
      Real.exp (-(t - u) * auxiliaryLiftFirstGasCost U s g) * (auxiliaryLiftFirstNormalizedGasData U s u).weight g := by
  by_cases ht : (auxiliaryLiftFirstNormalizedGasData U s t).Valid g
  · have hu : (auxiliaryLiftFirstNormalizedGasData U s u).Valid g := ht
    rw [GasData.weight_eq_prod _ ht, GasData.weight_eq_prod _ hu]
    trans ∏ o ∈ g.support, Real.exp (-(t - u) * auxiliaryLiftFirstGasObjectCost U s o * (g o : ℝ)) *
      (auxiliaryLiftFirstNormalizedGasData U s u).objWeight o (g o)
    · exact Finset.prod_congr rfl (fun o _ => auxiliaryLiftFirstGasObjectWeight_shift U s t u o (g o))
    · rw [Finset.prod_mul_distrib, ← Real.exp_sum, auxiliaryLiftFirstGasCost, Finset.mul_sum]
      congr 3
      funext o
      ring
  · have hu : ¬ (auxiliaryLiftFirstNormalizedGasData U s u).Valid g := ht
    rw [GasData.weight, ite_eq_right ht, GasData.weight, ite_eq_right hu, mul_zero]

/-- Absolute weights have the same energy extraction as signed weights. -/
theorem auxiliaryLiftFirstGasAbsWeight_shift (t u : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s 0).Config) :
    (auxiliaryLiftFirstNormalizedGasData U s t).absWeight g =
      ENNReal.ofReal (Real.exp (-(t - u) * auxiliaryLiftFirstGasCost U s g)) *
        (auxiliaryLiftFirstNormalizedGasData U s u).absWeight g := by
  unfold GasData.absWeight
  rw [auxiliaryLiftFirstGasWeight_shift U s t u, abs_mul, abs_of_pos (Real.exp_pos _),
    ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Footprints at fixed geometry are independent of the weight temperature. -/
theorem auxiliaryLiftFirstGas_foot_eq (t u : ℝ) :
    (auxiliaryLiftFirstNormalizedGasData U s t).foot = (auxiliaryLiftFirstNormalizedGasData U s u).foot := by
  funext o
  rcases o with B | m <;> rfl

/-- Groups with a fixed pattern have the same index at both weight temperatures. -/
def auxiliaryLiftFirstGasGroupsAtEquiv (t u : ℝ) (P : Finset (U.family.Plaquette (some s))) :
    (auxiliaryLiftFirstNormalizedGasData U s t).GroupsAt P ≃
      (auxiliaryLiftFirstNormalizedGasData U s u).GroupsAt P := by
  refine Equiv.subtypeEquivRight (fun g => ?_)
  unfold GasData.ov GasData.pattern
  rw [auxiliaryLiftFirstGas_foot_eq U s t u]

/-- The part of the absolute envelope consisting of groups whose actual cost is at least h. -/
def auxiliaryLiftFirstGasCostCutEnvelope (t h : ℝ) (P : Finset (U.family.Plaquette (some s))) : ℝ≥0∞ :=
  ∑' g : (auxiliaryLiftFirstNormalizedGasData U s t).GroupsAt P,
    if h ≤ auxiliaryLiftFirstGasCost U s g.val then (auxiliaryLiftFirstNormalizedGasData U s t).absWeight g.val else 0

/-- The exact temperature shift bounds the actual cost-filtered envelope
by the corresponding cost extraction times the full lower-temperature envelope. -/
theorem auxiliaryLiftFirstGasCostCutEnvelope_le (t u h : ℝ) (hu : u ≤ t)
    (P : Finset (U.family.Plaquette (some s))) :
    auxiliaryLiftFirstGasCostCutEnvelope U s t h P ≤
      ENNReal.ofReal (Real.exp (-(t - u) * h)) * (auxiliaryLiftFirstNormalizedGasData U s u).envelope P := by
  unfold auxiliaryLiftFirstGasCostCutEnvelope GasData.envelope
  rw [← ENNReal.tsum_mul_left]
  let e := auxiliaryLiftFirstGasGroupsAtEquiv U s t u P
  rw [← e.tsum_eq (fun g => ENNReal.ofReal (Real.exp (-(t - u) * h)) *
    (auxiliaryLiftFirstNormalizedGasData U s u).absWeight g.val)]
  apply ENNReal.tsum_le_tsum
  intro g
  split
  · rename_i hg
    rw [auxiliaryLiftFirstGasAbsWeight_shift U s t u]
    change ENNReal.ofReal (Real.exp (-(t - u) * auxiliaryLiftFirstGasCost U s g.val)) *
        (auxiliaryLiftFirstNormalizedGasData U s u).absWeight g.val ≤
      ENNReal.ofReal (Real.exp (-(t - u) * h)) * (auxiliaryLiftFirstNormalizedGasData U s u).absWeight g.val
    have hmono : ENNReal.ofReal (Real.exp (-(t - u) * auxiliaryLiftFirstGasCost U s g.val)) ≤
        ENNReal.ofReal (Real.exp (-(t - u) * h)) :=
      ENNReal.ofReal_le_ofReal
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hg (neg_nonpos.mpr (sub_nonneg.mpr hu))))
    gcongr
  · exact bot_le

/-- Half-temperature cost extraction on the actual matching cylinder.
The cutoff is supplied as a cost, so the estimate applies with the interface
budget and with any lower bound derived from the thin geometry. -/
theorem auxiliaryLiftFirstGasCostCutEnvelope_halfBudget {C₀ : ℕ} (V : InterfacePerturbation C₀) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≥ t₀, ∀ (w : V.family.Sector)
      (_hS : AuxiliarySectorVerticalActive (V.sectorEquiv w))
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap (V.sectorEquiv w)))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap (V.sectorEquiv w)) ''
        orientedReferenceFaces (auxiliaryReference (V.sectorEquiv w)) →
      ∀ (P : Finset (V.family.Plaquette (some w))) (h : ℝ),
      P ⊆ auxiliaryWindowContactFaces V w W →
      let u := β / 2
      let δ := V.normC * Real.exp (-V.normc * u)
      auxiliaryLiftFirstGasCostCutEnvelope V w β h P ≤
        ENNReal.ofReal (Real.exp (-u * h + (3 * δ + C * Real.exp (-c * (u - δ))) * (W.card : ℝ))) := by
  obtain ⟨C, c, t₀, hC, hc, hb⟩ := auxiliaryLiftFirstGasEnvelope_absBudget V
  refine ⟨C, c, 2 * max t₀ 0, hC, hc, ?_⟩
  intro β hβ w hS W hW P h hP
  let u := β / 2
  let δ := V.normC * Real.exp (-V.normc * u)
  have hu : t₀ ≤ u := by
    dsimp [u]
    linarith only [hβ, le_max_left t₀ (0 : ℝ)]
  have huβ : u ≤ β := by
    dsimp [u]
    linarith only [hβ, le_max_right t₀ (0 : ℝ)]
  have hβu : β - u = u := by dsimp [u]; ring
  have hcut := auxiliaryLiftFirstGasCostCutEnvelope_le V w β u h huβ P
  rw [hβu] at hcut
  refine hcut.trans ?_
  have he := hb u hu w hS W hW P hP
  change _ ≤ ENNReal.ofReal
    (Real.exp (-u * h + (3 * δ + C * Real.exp (-c * (u - δ))) * (W.card : ℝ)))
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  gcongr

end
end TiltedIsing.Impl.Interface
