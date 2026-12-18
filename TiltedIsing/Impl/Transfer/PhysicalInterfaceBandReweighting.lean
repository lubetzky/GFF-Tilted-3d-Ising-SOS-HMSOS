-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceRootedFiniteness
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceContact
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The rooted physical band law is a normalized reweighting

See the proof of Proposition 6.19 [`prop:physical-interface-law`]. The source cutoff is typing data `M: ℕ+`.
The finite band law is defined from its actual bubble-free configurations;
the rooted law is defined from the actual infinite-height weights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical BigOperators ENNReal

/-- The actual infinite-height rooted partition, before taking its real-valued
presentation. Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceRootPartitionENN {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) : ℝ≥0∞ :=
  ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
    interfacePerturbedWeight U β hn φ hφ I.1

/-- The rooted law's atom mass on the actual physical root carrier.
Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceRootProbability {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ≥0∞ :=
  interfacePerturbedWeight U β hn φ hφ I.1 /
    physicalInterfaceRootPartitionENN U β hn φ hφ

/-- The actual finite-band partition sum, counting each band configuration once.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceBandPartitionENN {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (M : ℕ+) : ℝ≥0∞ :=
  ∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ),
    interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J)

/-- The actual band law pushed to physical roots. Its numerator sums actual
band configurations rooted at `I`; no translate count is built into the
definition. See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceBandRootProbability {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (M : ℕ+) (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ≥0∞ :=
  (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ),
    if physicalInterfaceRootOf (physicalInterfaceBandInclusion J) = I then
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J) else 0) /
    physicalInterfaceBandPartitionENN U β hn φ hφ M

/-- The source factor `r_M=b_M/(2M)`, represented in nonnegative extended
reals to describe atom masses. The proof of Proposition 6.19 [`prop:physical-interface-law`]; keeps `M` positive. -/
def physicalInterfaceBandRatioENN {n Θ₁ Θ₂ : ℕ+} (M : ℕ+)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ≥0∞ :=
  (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞) /
    ((2 * (M : ℕ) : ℕ) : ℝ≥0∞)

/-- The rooted-law expectation of `r_M`, which normalizes the reweighting.
See the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
def physicalInterfaceBandRatioMeanENN {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (M : ℕ+) : ℝ≥0∞ :=
  ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
    physicalInterfaceRootProbability U β hn φ hφ I *
      physicalInterfaceBandRatioENN M I

private theorem physicalInterfaceBand_event_weight_eq {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (M : ℕ+)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ),
      if physicalInterfaceRootOf (physicalInterfaceBandInclusion J) = I then
        interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J) else 0) =
      (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞) *
        interfacePerturbedWeight U β hn φ hφ I.1 := by
  have h := physicalInterface_band_event_sum n Θ₁ Θ₂ (M : ℕ)
    (fun J : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
      interfacePerturbedWeight U β hn φ hφ J.1)
    ({I} : Set (PhysicalInterfaceRoot n Θ₁ Θ₂))
  have hweight (J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ)) :
      interfacePerturbedWeight U β hn φ hφ
          (physicalInterfaceRootOf (physicalInterfaceBandInclusion J)).1 =
        interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J) := by
    let K := physicalInterfaceBandInclusion J
    have hK : physicalInterfaceVerticalAction (physicalInterfaceRootHeight K)
        (physicalInterfaceRootOf K) = K := by
      change physicalInterfaceVerticalAction (physicalInterfaceRootHeight K)
          (physicalInterfaceVerticalAction (-physicalInterfaceRootHeight K) K) = K
      rw [physicalInterfaceVerticalAction_comp, add_neg_cancel,
        physicalInterfaceVerticalAction_zero]
    change interfacePerturbedWeight U β hn φ hφ
        (physicalInterfaceRootOf K).1 =
      interfacePerturbedWeight U β hn φ hφ K
    calc
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceRootOf K).1 =
          interfacePerturbedWeight U β hn φ hφ
            (physicalInterfaceVerticalAction (physicalInterfaceRootHeight K)
              (physicalInterfaceRootOf K).1) :=
        (physicalInterfacePerturbedWeight_vertical U β hn φ hφ
          (physicalInterfaceRootOf K) (physicalInterfaceRootHeight K)).symm
      _ = interfacePerturbedWeight U β hn φ hφ K := by rw [hK]
  calc
    _ = ∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ),
        if physicalInterfaceRootOf (physicalInterfaceBandInclusion J) = I then
          interfacePerturbedWeight U β hn φ hφ
            (physicalInterfaceRootOf (physicalInterfaceBandInclusion J)).1 else 0 := by
          apply tsum_congr
          intro J
          by_cases hJ : physicalInterfaceRootOf (physicalInterfaceBandInclusion J) = I
          · rw [← hweight J, hJ]
          · simp [hJ]
    _ = _ := by simpa [Set.mem_singleton_iff, eq_comm] using h.symm

private theorem physicalInterfaceBand_rootPartition_pos {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (M : ℕ+)
    (hfinite : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤) :
    physicalInterfaceRootPartitionENN U β hn φ hφ ≠ 0 := by
  obtain ⟨σ,hσ,hNB⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ (M : ℕ)
  let J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ) := ⟨⟨σ,hσ⟩,hNB⟩
  let I : PhysicalInterfaceRoot n Θ₁ Θ₂ :=
    physicalInterfaceRootOf (physicalInterfaceBandInclusion J)
  have hpos : 0 < interfacePerturbedWeight U β hn φ hφ I.1 := by
    unfold interfacePerturbedWeight
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  intro hzero
  have hterm : interfacePerturbedWeight U β hn φ hφ I.1 = 0 := by
    exact (ENNReal.tsum_eq_zero.mp hzero) I
  exact (ne_of_gt hpos) hterm

private theorem physicalInterfaceBand_partition_pos {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (M : ℕ+) :
    physicalInterfaceBandPartitionENN U β hn φ hφ M ≠ 0 := by
  classical
  letI : Fintype (InterfaceCylinderConfig n Θ₁ Θ₂ (M : ℕ)) :=
    (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ (M : ℕ)).fintype
  letI : Fintype (BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ)) := Fintype.ofFinite _
  obtain ⟨σ,hσ,hNB⟩ := TiltedIsing.tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ (M : ℕ)
  let J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ) := ⟨⟨σ,hσ⟩,hNB⟩
  have hpos : 0 < interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J) := by
    unfold interfacePerturbedWeight
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  intro hzero
  have hterms : ∀ K : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ),
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion K) = 0 := by
    have := ENNReal.tsum_eq_zero.mp hzero
    intro K
    exact this K
  exact (ne_of_gt hpos) (hterms J)

private theorem physicalInterfaceBand_weight_partition {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (φ : TorusTiling n Θ₁ Θ₂)
    (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂) (M : ℕ+) :
    physicalInterfaceBandPartitionENN U β hn φ hφ M =
      ∑' I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (interfaceBandTranslateCount n Θ₁ Θ₂ I.1.1 (M : ℕ) : ℝ≥0∞) *
          interfacePerturbedWeight U β hn φ hφ I.1 := by
  simpa [physicalInterfaceBandPartitionENN] using
    physicalInterface_band_perturbed_sum U β hn (M : ℕ) φ hφ

/-- The actual rooted law reweighted by the number of band translates is the
actual band law after rooting. In the right side, `r_M` is normalized by its
rooted-law expectation, exactly as in the proof of Proposition 6.19 [`prop:physical-interface-law`]. -/
theorem physicalInterface_band_reweighting {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂),
      ∀ β : ℝ, β₀ ≤ β → ∀ M : ℕ+,
      ∀ I : PhysicalInterfaceRoot n Θ₁ Θ₂,
        physicalInterfaceBandRootProbability U β hn φ hφ M I =
          (physicalInterfaceRootProbability U β hn φ hφ I *
            physicalInterfaceBandRatioENN M I) /
            physicalInterfaceBandRatioMeanENN U β hn φ hφ M := by
  obtain ⟨β₀,hβ₀⟩ := physicalInterfaceLaw_rootedFiniteness U
  refine ⟨β₀,?_⟩
  intro n Θ₁ Θ₂ hn φ hφ β hβ M I
  have hfinite := hβ₀ hn φ hφ β hβ
  have hrootTop : physicalInterfaceRootPartitionENN U β hn φ hφ ≠ ⊤ := by
    simpa [physicalInterfaceRootPartitionENN] using hfinite
  have hrootPos := physicalInterfaceBand_rootPartition_pos U β hn φ hφ M hrootTop
  have hbandPos := physicalInterfaceBand_partition_pos U β hn φ hφ M
  let w : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ :=
    fun J => interfacePerturbedWeight U β hn φ hφ J.1
  let b : PhysicalInterfaceRoot n Θ₁ Θ₂ → ℝ≥0∞ :=
    fun J => (interfaceBandTranslateCount n Θ₁ Θ₂ J.1.1 (M : ℕ) : ℝ≥0∞)
  let Z : ℝ≥0∞ := ∑' J, w J
  let B : ℝ≥0∞ := ∑' J, b J * w J
  let c : ℝ≥0∞ := ((2 * (M : ℕ) : ℕ) : ℝ≥0∞)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hZ : Z ≠ 0 := by simpa [Z,w,physicalInterfaceRootPartitionENN] using hrootPos
  have hBP : B = physicalInterfaceBandPartitionENN U β hn φ hφ M := by
    simpa [B,b] using (physicalInterfaceBand_weight_partition U β hn φ hφ M).symm
  have hB : B ≠ 0 := by
    rw [hBP]
    exact hbandPos
  have hcTop : c ≠ ⊤ := by
    simpa [c] using (ENNReal.coe_ne_top : ((2 * (M : ℕ) : ℕ) : ℝ≥0∞) ≠ ⊤)
  have hmean : physicalInterfaceBandRatioMeanENN U β hn φ hφ M = B / (Z*c) := by
    unfold physicalInterfaceBandRatioMeanENN physicalInterfaceRootProbability
      physicalInterfaceBandRatioENN
    dsimp [Z,B,w,b,c]
    change (∑' J : PhysicalInterfaceRoot n Θ₁ Θ₂,
        (w J / Z) * (b J / c)) = B / (Z*c)
    calc
      _ = ∑' J, (b J * w J) / (Z*c) := by
            apply tsum_congr
            intro J
            calc
              (w J / Z) * (b J / c) = (w J * b J) / (Z*c) :=
                (ENNReal.mul_div_mul_comm (c := Z) (d := c)
                  (Or.inl hZ) (Or.inl hfinite)).symm
              _ = (b J * w J) / (Z*c) := by rw [mul_comm]
      _ = B / (Z*c) := by
            calc
              (∑' J, (b J * w J) / (Z*c)) =
                  ∑' J, (b J * w J) * (Z*c)⁻¹ := by
                    apply tsum_congr
                    intro J
                    exact div_eq_mul_inv _ _
              _ = (∑' J, b J * w J) * (Z*c)⁻¹ := ENNReal.tsum_mul_right
              _ = B / (Z*c) := by rw [← div_eq_mul_inv]
  have hnum :
      (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ),
        if physicalInterfaceRootOf (physicalInterfaceBandInclusion J) = I then
          interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J) else 0) =
        b I * w I := by
    simpa [b,w] using physicalInterfaceBand_event_weight_eq U β hn φ hφ M I
  change (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ),
      if physicalInterfaceRootOf (physicalInterfaceBandInclusion J) = I then
        interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J) else 0) /
      physicalInterfaceBandPartitionENN U β hn φ hφ M =
    (physicalInterfaceRootProbability U β hn φ hφ I *
      physicalInterfaceBandRatioENN M I) /
      physicalInterfaceBandRatioMeanENN U β hn φ hφ M
  rw [hnum, ← hBP]
  rw [physicalInterfaceRootProbability, physicalInterfaceBandRatioENN, hmean]
  change (b I * w I) / B =
    ((w I / Z) * (b I / c)) / (B / (Z*c))
  have hDzero : Z*c ≠ 0 := by
    intro h
    rcases (mul_eq_zero.mp h) with hZ' | hc'
    · exact hZ hZ'
    · exact hc hc'
  have hDtop : Z*c ≠ ⊤ := ENNReal.mul_ne_top hfinite hcTop
  have hBtop : B ≠ ⊤ := by
    rw [hBP]
    classical
    letI : Fintype (InterfaceCylinderConfig n Θ₁ Θ₂ (M : ℕ)) :=
      (TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ (M : ℕ)).fintype
    letI : Fintype (BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ)) := Fintype.ofFinite _
    change (∑' J : BubbleFreeInterfaceConfig n Θ₁ Θ₂ (M : ℕ),
      interfacePerturbedWeight U β hn φ hφ (physicalInterfaceBandInclusion J)) ≠ ⊤
    rw [tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro J hJ
    unfold interfacePerturbedWeight
    exact ENNReal.ofReal_ne_top
  have hmeanNZ : B / (Z*c) ≠ 0 :=
    (ENNReal.div_ne_zero).2 ⟨hB,hDtop⟩
  have hmeanTop : B / (Z*c) ≠ ⊤ := ENNReal.div_ne_top hBtop hDzero
  apply (ENNReal.div_eq_div_iff hmeanNZ hmeanTop hB hBtop).2
  calc
    B / (Z*c) * (b I * w I) = B * ((b I * w I) / (Z*c)) :=
      ENNReal.mul_comm_div
    _ = B * ((w I / Z) * (b I / c)) := by
      congr 1
      rw [mul_comm (b I) (w I)]
      exact ENNReal.mul_div_mul_comm (c := Z) (d := c)
        (Or.inl hZ) (Or.inl hfinite)

/-! **Statement — `prop:physical-interface-law#band-reweighting`**
(the proof of Proposition 6.19 [`prop:physical-interface-law`]).

Verbatim Lean statement:

```lean
theorem physicalInterface_band_reweighting {C₀ : ℕ}
 (U: InterfacePerturbation C₀):
 ∃ β₀ : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+} (hn: 3 ≤ (n: ℕ))
 (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂),
 ∀ β : ℝ, β₀ ≤ β → ∀ M: ℕ+,
 ∀ I: PhysicalInterfaceRoot n Θ₁ Θ₂,
 physicalInterfaceBandRootProbability U β hn φ hφ M I =
 (physicalInterfaceRootProbability U β hn φ hφ I *
 physicalInterfaceBandRatioENN M I) /
 physicalInterfaceBandRatioMeanENN U β hn φ hφ M
```

* Uniform tilted torus, physical period condition, and sector are quantified after `β₀`;
 the threshold depends on `U` alone, inherited from rooted finiteness.
* Admissible contact perturbation: `U` is the displayed parameter.
* Sufficiently large β: `∀ β, β₀ ≤ β` follows every torus datum.
* Positive integer cutoff: `M: ℕ+`.
* Rooted interface: `I: PhysicalInterfaceRoot n Θ₁ Θ₂`.
* Band law: the left side is the pushforward of the actual finite-band law
 under physical rooting, by its actual spin-weighted atom sum.
* Reweighting factor: `physicalInterfaceBandRatioENN` is `b_M/(2M)`.
* Normalization: `physicalInterfaceBandRatioMeanENN` is its expectation under
 the actual infinite-height rooted law.
* Conclusion: the normalized reweighting identity is the displayed equality.

The definitions and proof use the actual band spin carrier and the actual
translation-invariant perturbed interface weight, rather than defining either
law by the desired reweighting formula.
-/

end
end TiltedIsing.Impl.Transfer
