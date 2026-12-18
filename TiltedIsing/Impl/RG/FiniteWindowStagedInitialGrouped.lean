-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialWordSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedUVWordPrice
import TiltedIsing.Impl.RG.SelectedUVFiniteSeedBudget

/-! # Grouped UV input with each source chirality retained -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun

/-- The native joint seed price groups the signed orders separately
for each ordered source chirality. The spatial profiles can therefore be
tested after this grouping without losing the distinction between their colours. -/
theorem stagedInitialGroupedWords_of_commonPrice
    (w : Window) (g : ℝ) (top : NativeUVC3TopDilation) (N : ℕ) (m : ℕ) (κ ρ d : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hd : 1 ≤ d)
    (γ σ K A : ℝ≥0∞) (hσ : σ ≠ 0) (hσt : σ ≠ ⊤) (hK : K < ⊤) (hA : A < ⊤)
    (hz : ‖(1 + zAt w g 0)⁻¹‖ ≤ d) :
    let P := packet7C3Parameters w.D
    let s := packet7InitialRadius w.D / 2
    let T := s*w.L
    let hs := packet7InitialRadius_half_pos w.D
    let hT := mul_pos hs w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < (1 : ℝ)*T) := ⟨mul_pos zero_lt_one hT⟩
    let mass := nativeUVC3TopSteinerInputMass T s hT hs top N 0 κ ((8*ρ)*d)
    let row (p : StagedInitialWordIndex m) (r : ℕ) :=
      finiteWindowMarkedUVRow w g top N p.1.property.2
        (fun i χ => if χ = p.2.2 i then 1 else 0) p.2.1 r p.2.2
    let e (f : ℕ) : ℝ≥0∞ := ((8 : ℝ≥0∞)⁻¹)^f * (K * ((σ^m)⁻¹ * A))
    ‖(g : ℂ) / P.discriminant‖ₑ ≤ γ →
    (∀ ω : Fin m → ℤˣ, ‖(m.factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (ω i))⁻¹)‖ₑ ≤ K) →
    referenceUV_uvJointMass γ σ mass ≤ A →
    (∑' p : StagedInitialWordIndex m, e p.1.val) < ⊤ ∧
    ∃ V : ∀ p : StagedInitialWordIndex m, VM p.1.val m,
      (∀ p, IsFiniteMeasure (V p).variation) ∧
      (∀ p, (∑' r, (row p r).variation Set.univ) < ⊤) ∧
      (∀ p E, MeasurableSet E → HasSum (fun r => row p r E) (V p E)) ∧
      (∀ p, nativeJetMass T κ ρ 1 1 (fun _ => []) (V p) ≤ e p.1.val) := by
  classical
  intro P s T hs hT mass row e hg hCal hJoint
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < (1 : ℝ)*T) := ⟨mul_pos zero_lt_one hT⟩
  let F := {f : ℕ // Even f ∧ 0 < f}
  let B (ω : Fin m → ℤˣ) (i : Fin m) (χ : ℤˣ) : ℂ := if χ = ω i then 1 else 0
  have hB (ω σ : Fin m → ℤˣ) : ‖(m.factorial : ℂ) *
      (∏ i, ((s : ℂ) * P.sqrtDisc * packet9InitialDensity w.D g (σ i))⁻¹) *
      ∏ i, B ω i (σ i)‖ₑ ≤ K := by
    rw [enorm_mul]
    refine (mul_le_of_le_one_right' ?_).trans (hCal σ)
    rw [← ofReal_norm, norm_prod]
    apply ENNReal.ofReal_le_one.mpr
    calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
          unfold B
          split_ifs <;> simp
      _ = 1 := Finset.prod_const_one
  have hGroup (ω : Fin m → ℤˣ) :=
    finiteWindowMarkedUV_groupedWords_of_commonPrice w g top N (B ω) κ ρ d
      hκ hρ hd γ σ K A hσ hσt hK hA hz hg (hB ω) hJoint
  have hSum : (∑' f : F, ∑ _ : Fin f.val → Bool × Bool, e f.val) < ⊤ := by
    simpa only [tsum_fintype] using (hGroup (fun _ => 1)).1
  have hTotal : (∑' f : ℕ, ∑' r : ℕ, ‖(g : ℂ) / P.discriminant‖ₑ^r * mass r m f) < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right
      ((finitePreparedSeed_evaluatedSlice_le_of_jointDegree hJoint hg m).trans_lt hA).ne
      (pow_ne_zero m hσ)
  let rows (p : StagedInitialWordIndex m) (i : ℕ × (Fin m → ℤˣ)) :=
    finiteWindowMarkedUVRow w g top N p.1.property.2 (B p.2.2) p.2.1 i.1 i.2
  have hRows (p : StagedInitialWordIndex m) :
      (∑' i, (rows p i).variation Set.univ) ≠ ⊤ :=
    finiteWindowMarkedUV_groupedVariation_of_seedMass w g top N p.1.property.1 p.1.property.2
      (B p.2.2) κ (8*ρ) d hκ (by positivity) hd K hK hz (hB p.2.2)
      ((ENNReal.le_tsum p.1.val).trans_lt hTotal) p.2.1
  choose V hSums hPrice using fun ω => (hGroup ω).2
  let U (p : StagedInitialWordIndex m) := V p.2.2 p.1 p.2.1
  refine ⟨?_, U, ?_, ?_, ?_, fun p => hPrice p.2.2 p.1 p.2.1⟩
  · unfold StagedInitialWordIndex
    rw [ENNReal.tsum_sigma']
    let C : ℝ≥0∞ := Fintype.card (Fin m → ℤˣ)
    have hFibre (f : F) :
        (∑ p : (Fin f.val → Bool × Bool) × (Fin m → ℤˣ), e f.val) =
          C * ∑ _ : Fin f.val → Bool × Bool, e f.val := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by
        simp only [C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [tsum_fintype, hFibre, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hSum
  · intro p
    have hVar := receivingWord_variation_le_of_setwise (rows p) (U p) (hRows p)
      (hSums p.2.2 p.1 p.2.1)
    refine ⟨(hVar Set.univ).trans_lt ?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    exact (hRows p).lt_top
  · intro p
    exact (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun r : ℕ => (r, p.2.2)) (fun _ _ h => congrArg Prod.fst h)
      (fun i => (rows p i).variation Set.univ)).trans_lt (hRows p).lt_top
  · intro p E hE
    have h := (hSums p.2.2 p.1 p.2.1 E hE).prod_fiberwise
      (fun r => hasSum_fintype (fun ω => rows p (r,ω) E))
    refine h.congr_fun fun r => ?_
    symm
    change (∑ ω, rows p (r,ω) E) = row p r E
    rw [Finset.sum_eq_single_of_mem p.2.2 (Finset.mem_univ p.2.2)]
    intro ω _ hω
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hω
    have hZero : ∏ j, B p.2.2 j (ω j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [B, hi])
    unfold rows finiteWindowMarkedUVRow
    simp only [hZero, mul_zero, zero_smul, zero_apply]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
