-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import TiltedIsing.Impl.RG.JetKernelLocalBound
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! # Degree and derivative support of a recursively localized vertex

See the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]. The assertion applies each time a Taylor jet is
reinserted, independently of the order and size of the subgraph
from which the jet was extracted.
-/

public section
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

private theorem jetWordOrder_eq_of_onsite_word {p : Fin 2 → ℝ × ℝ}
    {d : ℕ} (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1)) (hm : jetWordMomentum p b = 0)
    (c : ℂ) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : (JetKernel.onsite p d hd he b hb hm c).value n a x ≠ 0) :
    n = d ∧ jetWordOrder a = jetWordOrder b := by
  obtain ⟨rfl, π, hπ⟩ := JetKernel.onsite_nonzero_word p d hd he b hb hm c n a x h
  refine ⟨rfl, ?_⟩
  have hword : a ∘ π = b := by simpa using hπ
  rw [← hword]
  exact (Equiv.sum_comp π (fun i => (a i).2.order)).symm

/-- The exact quadratic endpoint with one prescribed jet has that
total jet order, including after alternation of the field labels. -/
theorem jetLocalQuadratic_order_of_nonzero
    (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (m : JetMultiIndex) (c : ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : (jetLocalQuadratic p w m c).value n a x ≠ 0) :
    n = 2 ∧ jetWordOrder a = m.order := by
  obtain ⟨hn, horder⟩ := jetWordOrder_eq_of_onsite_word
    (by decide : 2 ≤ 2) (by decide : Even (2 : ℕ)) (jetQuadraticWord w m)
    (jetQuadraticWord_balanced w m) (jetQuadraticWord_momentum p w m) c n a x h
  exact ⟨hn, horder.trans (jetQuadraticWord_order w m)⟩

/-- Every nonzero word of an actual reinserted local Taylor jet is
on site and is either quadratic with at most one derivative or
quartic with no derivatives. The input jet may come from any shell. -/
theorem JetKernel.localize_vertexSupport
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (h : (JetKernel.localize p s l).value n a x ≠ 0) :
    (∀ i j, x i = x j) ∧
      ((n = 2 ∧ jetWordOrder a ≤ 1) ∨ (n = 4 ∧ jetWordOrder a = 0)) := by
  have hsite := JetKernel.localize_isOnsite p s l
  refine ⟨?_, ?_⟩
  · intro i j
    by_contra hij
    exact h (hsite n a x (fun e => hij (e i j)))
  · let Q (w : Fin 2) := (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * l.nu w)).value n a x
    let S (wa : Fin 2 × Fin 2) := (jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2)
      (Complex.I * l.slope wa.1 wa.2)).value n a x
    let A := (jetLocalQuartic p l.quartic).value n a x
    change (∑ w, Q w) + (∑ wa, S wa) + A ≠ 0 at h
    by_cases hQ : ∃ w, Q w ≠ 0
    · obtain ⟨w, hw⟩ := hQ
      obtain ⟨hn, hm⟩ := jetLocalQuadratic_order_of_nonzero p w _ _ n a x hw
      exact Or.inl ⟨hn, by simp [hm, JetMultiIndex.order, JetMultiIndex.zero]⟩
    by_cases hS : ∃ wa, S wa ≠ 0
    · obtain ⟨wa, hw⟩ := hS
      obtain ⟨hn, hm⟩ := jetLocalQuadratic_order_of_nonzero p wa.1 _ _ n a x hw
      refine Or.inl ⟨hn, ?_⟩
      rw [hm]
      obtain ⟨w, b⟩ := wa
      fin_cases b <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit, Fin.sum_univ_two]
    push Not at hQ hS
    simp only [hQ, hS, Finset.sum_const_zero, zero_add] at h
    obtain ⟨hn, hm⟩ := jetWordOrder_eq_of_onsite_word
      (by decide : 2 ≤ 4) (by decide : Even (4 : ℕ)) jetQuarticWord
      jetQuarticWord_balanced (jetQuarticWord_momentum p) l.quartic n a x h
    exact Or.inr ⟨hn, hm.trans (by simp [jetWordOrder, jetQuarticWord,
      JetMultiIndex.order, JetMultiIndex.zero])⟩

/-- A one-vertex canonical self-contraction has a constant quadratic
symbol. Its linear jet vanishes for every covariance, including
complex covariance pencils used to define propagator marks. -/
theorem jetCanonicalSelf_localized_slope_eq_zero
    (p : Fin 2 → ℝ × ℝ) (g : JetKernelOneStepPairingData p)
    (z : JetKernelOneStepCanonicalSelfIndex) (s t : ℝ) (l : JetLocalCoefficients)
    (w a : Fin 2) :
    ((JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)).localReadout t).slope w a =
      0 := by
  let K := JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)
  have hsupp : K.IsOnsite ∧
      ∀ n b x, K.value n b x ≠ 0 → n = 2 ∧ jetWordOrder b = 0 :=
    jetCanonicalSelf_local_support g z s l
  have hconst (q : Fin 2 → ℝ × ℝ) :
      K.symbol 1 (jetQuadraticLabels w) q = K.symbol 1 (jetQuadraticLabels w) 0 := by
    rw [hsupp.1.symbol_eq, hsupp.1.symbol_eq]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : K.value 2 (fun i => (jetQuadraticLabels w i, m i)) (fun _ => 0) = 0
    · rw [hm, zero_mul, zero_mul]
    · have ho : (∑ i, (m i).order) = 0 := (hsupp.2 _ _ _ hm).2
      have hzero (i : Fin 2) : m i = JetMultiIndex.zero := by
        apply (JetMultiIndex.order_eq_zero_iff _).mp
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => Nat.zero_le (m q).order)).mp
          ho i (Finset.mem_univ i)
      simp only [jetWordMultiplier, hzero, jetLegMultiplier_zero, Finset.prod_const_one]
  change deriv (fun u : ℝ => K.symbol 1 (jetQuadraticLabels w)
    (fun _ => u • jetMomentumBasis a)) 0 = 0
  simp_rw [hconst]
  simp

private theorem referenceSeriesInv_coeff_congr_through
    (f g : PowerSeries ℂ) (m : ℕ)
    (h : ∀ i ≤ m, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ i ≤ m, PowerSeries.coeff i (f.invOfUnit 1) =
      PowerSeries.coeff i (g.invOfUnit 1) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [PowerSeries.coeff_invOfUnit, PowerSeries.coeff_invOfUnit]
    split_ifs
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro p hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      split_ifs with hlt
      · rw [h p.1 (by omega), ih p.2 hlt (by omega)]
      · rfl

private theorem referenceSeriesMul_coeff_congr_through
    (f g x y : PowerSeries ℂ) (m : ℕ)
    (hfg : ∀ i ≤ m, PowerSeries.coeff i f = PowerSeries.coeff i g)
    (hxy : ∀ i ≤ m, PowerSeries.coeff i x = PowerSeries.coeff i y) :
    ∀ i ≤ m, PowerSeries.coeff i (f * x) = PowerSeries.coeff i (g * y) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hfg p.1 (by omega), hxy p.2 (by omega)]

/-- A coefficient table through order `m` determines the field-normalized
table through that order. A single inverse rescales a quadratic
coefficient, and its square rescales a quartic coefficient. -/
theorem referenceFieldNormalized_coeff_congr_through
    (f g z w : PowerSeries ℂ) (m : ℕ)
    (hf : ∀ i ≤ m, PowerSeries.coeff i f = PowerSeries.coeff i g)
    (hz : ∀ i ≤ m, PowerSeries.coeff i z = PowerSeries.coeff i w)
    (p : ℕ) : ∀ i ≤ m,
      PowerSeries.coeff i (f * (z.invOfUnit 1)^p) =
        PowerSeries.coeff i (g * (w.invOfUnit 1)^p) := by
  apply referenceSeriesMul_coeff_congr_through _ _ _ _ m hf
  have hInv := referenceSeriesInv_coeff_congr_through z w m hz
  induction p with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ]
    exact referenceSeriesMul_coeff_congr_through _ _ _ _ m ih hInv

end TiltedIsing.Impl.RG
