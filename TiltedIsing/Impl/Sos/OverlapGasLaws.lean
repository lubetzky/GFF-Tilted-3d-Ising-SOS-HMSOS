-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasTypes
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Normalized gases retaining arbitrary internal states

See the proof of Proposition 6.9 [`prop:pi_decay`]. A gas law has finite partition function; this is
its normalization condition, not an assumed switching property.
There is no finiteness assumption on the full type space.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open TiltedIsing.Impl.Tetris
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier}

/-- The finite-volume partition function, retaining all full-type states. -/
def partition (z : G.Carrier → NNReal) (L : Set G.Carrier) : ENNReal :=
  ∑' F : GasAllowedFamily (G := G) L, familyWeight G z F.val

/-- The empty family ensures a nonzero partition function. -/
theorem partition_ne_zero (z : G.Carrier → NNReal) (L : Set G.Carrier) :
    partition z L ≠ 0 := by
  let e : GasAllowedFamily (G := G) L := ⟨⟨∅, by simp⟩, by simp⟩
  have hle : familyWeight G z e.val ≤ partition z L := by
    exact ENNReal.le_tsum (f := fun F : GasAllowedFamily (G := G) L => familyWeight G z F.val) e
  have he : familyWeight G z e.val = 1 := by simp [familyWeight,e]
  rw [he] at hle
  exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ENNReal) < 1) hle)

/-- A well-defined finite-volume hard-core gas, with nonnegative activities.
The sole field says its normalizer is finite; nonvanishing is proved from
the empty family. This is the source's assumed existence of its gas law. -/
structure Law (z : G.Carrier → NNReal) (L : Set G.Carrier) : Prop where
  partition_ne_top : partition z L ≠ ⊤

/-- The actual normalized law, not an arbitrary invariant measure. -/
def lawPMF {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L) :
    PMF (GasAllowedFamily (G := G) L) :=
  PMF.normalize (fun F => familyWeight G z F.val)
    (by simpa only [partition] using partition_ne_zero z L)
    (by simpa only [partition] using π.partition_ne_top)

/-- Real occurrence probabilities for expectation sums. -/
def probability {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L)
    (F : GasAllowedFamily (G := G) L) : ℝ := (lawPMF π F).toReal

/-- Full-type product weights divided by the source normalizer. -/
theorem lawPMF_apply {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L)
    (F : GasAllowedFamily (G := G) L) :
    lawPMF π F = familyWeight G z F.val * (partition z L)⁻¹ := by
  rw [lawPMF, PMF.normalize_apply]
  rfl

/-- The real probabilities sum to one. -/
theorem probability_sum {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L) :
    ∑' F, probability π F = 1 := by
  unfold probability
  rw [← ENNReal.tsum_toReal_eq (lawPMF π).apply_ne_top, (lawPMF π).tsum_coe]
  rfl

/-- Probabilities are summable also for infinite state spaces. -/
theorem probability_summable {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L) :
    Summable (probability π) := ENNReal.summable_toReal (lawPMF π).tsum_coe_ne_top

/-- Independent pair probability for two gases with common full-type activities. -/
def pairProbability {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (p : GasAllowedPair (G := G) L M) : ℝ :=
  probability π p.1 * probability ρ p.2

/-- Copy switching preserves the normalized independent law. -/
theorem switch_probability {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (A : Set G.Carrier) (p : GasAllowedPair (G := G) L M) :
    pairProbability π ρ (gasColoredSwitch (G := G) A p) = pairProbability π ρ p := by
  have hw := congrArg ENNReal.toReal (gasColoredSwitch_weight (G := G) z A p)
  simp only [ENNReal.toReal_mul] at hw
  simp only [pairProbability, probability, lawPMF_apply, ENNReal.toReal_mul]
  calc
    _ = ((familyWeight G z (gasColoredSwitch (G := G) A p).1.val).toReal *
        (familyWeight G z (gasColoredSwitch (G := G) A p).2.val).toReal) *
        ((partition z L)⁻¹.toReal * (partition z M)⁻¹.toReal) := by ring
    _ = _ := by rw [hw]; ring

/-- Dependence on the full polymer types in A, not merely on their supports. -/
def ObservableOn (A : Set G.Carrier) (F : Finset G.Carrier → ℝ) : Prop :=
  ∀ X Y : Finset G.Carrier, (X : Set G.Carrier) ∩ A = (Y : Set G.Carrier) ∩ A → F X = F Y

/-- Discrete L1 integrability in the source's normalized gas. -/
def Integrable {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L)
    (F : Finset G.Carrier → ℝ) : Prop :=
  Summable fun X : GasAllowedFamily (G := G) L => probability π X * |F X.val.val|

/-- Normalized expectation, with all internal states retained. -/
def expectation {z : G.Carrier → NNReal} {L : Set G.Carrier} (π : Law z L)
    (F : Finset G.Carrier → ℝ) : ℝ :=
  ∑' X : GasAllowedFamily (G := G) L, probability π X * F X.val.val

/-- Source integrability of the marginals gives the joint L1 bound. -/
theorem pair_integrable {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (F : Finset G.Carrier → ℝ)
    (hπ : Integrable π F) (hρ : Integrable ρ F) :
    Summable fun p : GasAllowedPair (G := G) L M =>
      pairProbability π ρ p * (|F p.1.val.val| + |F p.2.val.val|) := by
  have h₁ := hπ.mul_of_nonneg (probability_summable ρ)
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
    (fun _ => ENNReal.toReal_nonneg)
  have h₂ := (probability_summable π).mul_of_nonneg hρ
    (fun _ => ENNReal.toReal_nonneg)
    (fun _ => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
  convert h₁.add h₂ using 1
  funext p
  dsimp [pairProbability]
  ring

/-- The joint signed difference is dominated by the joint L1 bound. -/
theorem pair_difference_bound {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (F : Finset G.Carrier → ℝ)
    (p : GasAllowedPair (G := G) L M) :
    ‖pairProbability π ρ p * (F p.1.val.val - F p.2.val.val)‖ ≤
      pairProbability π ρ p * (|F p.1.val.val| + |F p.2.val.val|) := by
  have hp : 0 ≤ pairProbability π ρ p :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) hp

/-- Fubini identifies the product-law signed difference with the difference
of its actual marginal expectations. -/
theorem pair_difference {z : G.Carrier → NNReal} {L M : Set G.Carrier}
    (π : Law z L) (ρ : Law z M) (F : Finset G.Carrier → ℝ)
    (hπ : Integrable π F) (hρ : Integrable ρ F) :
    (∑' p : GasAllowedPair (G := G) L M,
      pairProbability π ρ p * (F p.1.val.val - F p.2.val.val)) =
        expectation π F - expectation ρ F := by
  have hπn : Summable fun X : GasAllowedFamily (G := G) L =>
      ‖probability π X * F X.val.val‖ := by
    simpa only [Integrable,probability,Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg] using hπ
  have hρn : Summable fun X : GasAllowedFamily (G := G) M =>
      ‖probability ρ X * F X.val.val‖ := by
    simpa only [Integrable,probability,Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg] using hρ
  have hpπ : Summable fun X => ‖probability π X‖ := by
    simpa only [Real.norm_eq_abs] using (probability_summable π).abs
  have hpρ : Summable fun X => ‖probability ρ X‖ := by
    simpa only [Real.norm_eq_abs] using (probability_summable ρ).abs
  have h₁ := summable_mul_of_summable_norm hπn hpρ
  have h₂ := summable_mul_of_summable_norm hpπ hρn
  have hsplit : (fun p : GasAllowedPair (G := G) L M =>
      pairProbability π ρ p * (F p.1.val.val - F p.2.val.val)) =
      (fun p => (probability π p.1 * F p.1.val.val) * probability ρ p.2 -
        probability π p.1 * (probability ρ p.2 * F p.2.val.val)) := by
    funext p
    dsimp [pairProbability]
    ring
  rw [hsplit,h₁.tsum_sub h₂,← tsum_mul_tsum_of_summable_norm hπn hpρ,
    ← tsum_mul_tsum_of_summable_norm hpπ hρn,probability_sum,probability_sum,mul_one,one_mul]
  rfl

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas
