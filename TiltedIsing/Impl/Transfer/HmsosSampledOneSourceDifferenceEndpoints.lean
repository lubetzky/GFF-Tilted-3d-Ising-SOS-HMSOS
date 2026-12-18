-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceQuotient
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDiscEndpointMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingSeries
import Mathlib.Tactic

/-! # Analytic endpoint budgets for the actual sampled source increment -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The ordinary value envelope is the ordinary absolute coefficient
plus the disc radius times the translation envelope of the anchored
increment. Its norm is translation invariant. -/
@[expose] noncomputable def sourceRGRawOrdinaryValueEnvelope
    (V A : SourceRGRawKernel) (R : ℝ) : SourceRGRawKernel :=
  fun n α x => ((‖V n α x‖ + R * ‖translationEnvelope (A n) α x‖ : ℝ) : ℂ)

/-- The marked envelope at a fixed degree and word is absolutely
summable along each translate of its tuple, so its ordinary
translation envelope dominates every value (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawDiscWeight_norm_le_translationEnvelope
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (A : SourceRGRawKernel)
    (hA : Summable (fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖A i.1 i.2.1 i.2.2‖))
    {n : ℕ} (hn : 0 < n) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ‖A n α x‖ ≤ ‖translationEnvelope (A n) α x‖ := by
  apply norm_le_translationEnvelope
  let e (t : ℤ × ℤ) : HmsosSampledSourceCoefficient := ⟨n, α, fun j => x j + t⟩
  have he : Function.Injective e := by
    intro t u h
    have hx := congrArg Prod.snd (Sigma.mk.inj h).2.eq
    exact add_left_cancel (congrFun hx (⟨0, hn⟩ : Fin n))
  let c := ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * s ^ jetWordOrder α * (s ^ 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hb (t : ℤ × ℤ) : c ≤ hmsosSampledSourceDiscWeight κ ρ s 0 (e t) := by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight c
    dsimp only [e]
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  apply (summable_mul_left_iff hc.ne').mp
  exact (hA.comp_injective he).of_nonneg_of_le (fun _ => mul_nonneg hc.le (norm_nonneg _))
    (fun t => mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))

/-- Shrinking the source disc preserves the arity reserve. The ordinary
endpoint continues to use the same budget, plus an arbitrarily
small contribution from the translation envelope of the source increment.
The radius may be chosen separately at each finite scale
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSource_shrinkDisc_of_ordinaryDegreeBudget
    {R lam N P : ℝ} (hR : 0 < R) (hP : 0 ≤ P) (hlam : 0 ≤ lam)
    (hsmall : lam * N < 1 / 2) :
    ∃ r > 0, r ≤ R ∧ lam * (N + r * P) ≤ 1 / 2 := by
  let gap := 1 / 2 - lam * N
  let a := lam * P
  have hgap : 0 < gap := sub_pos.mpr hsmall
  have ha : 0 ≤ a := mul_nonneg hlam hP
  let r := min R (gap / (1 + a))
  have hr : 0 < r := lt_min hR (div_pos hgap (by linarith))
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  have h : r * (1 + a) ≤ gap :=
    (le_div_iff₀ (by linarith : 0 < 1 + a)).mp (min_le_right _ _)
  dsimp only [a, gap] at h
  nlinarith only [h, hr]

/-- On a smaller disc the actual zero-source kernel and the absolute
anchored increment give the value bound required by the signed
finite Wick product. The ordinary envelope is pinned in its spatial
mass, even though the increment itself is source-anchored
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawOrdinaryValueEnvelope_bounds
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (A : SourceRGRawKernel) (δ : ℂ → SourceRGRawKernel)
    {R r κ ρ s : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hA : Summable (fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖A i.1 i.2.1 i.2.2‖))
    (hδ : ∀ n α x t, t ∈ Metric.ball (0 : ℂ) R → ‖δ t n α x‖ ≤ ‖A n α x‖ * ‖t‖) :
    let B := sourceRGRawOrdinaryValueEnvelope V.value A r
    (∀ n α x t, ‖B n α (fun j => x j + t)‖ = ‖B n α x‖) ∧
    ∀ n, 0 < n → ∀ α x t, t ∈ Metric.ball (0 : ℂ) r →
      ‖sourceRGRawAdd V.value (δ t) n α x‖ ≤ ‖B n α x‖ := by
  intro B
  have h (n α x) : ‖B n α x‖ = ‖V.value n α x‖ + r * ‖translationEnvelope (A n) α x‖ := by
    unfold B sourceRGRawOrdinaryValueEnvelope
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  constructor
  · intro n α x t
    rw [h, h, V.norm_translate, translationEnvelope_translate]
  · intro n hn α x t ht
    have htr : ‖t‖ ≤ r := (mem_ball_zero_iff.mp ht).le
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add_right
      ((hδ n α x t (Metric.ball_subset_ball hrR ht)).trans
        ((mul_le_mul (sourceRGRawDiscWeight_norm_le_translationEnvelope hκ hρ hs A hA hn α x)
          htr (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _))) _)

/-- The pinned ordinary masses and anchored marked masses are summable
over the complete degree index. The contribution is its ordinary
norm, while the increment's pinned contribution is bounded by its total
anchored mass (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawOrdinaryValueEnvelope_degreeBudgets
    {p : Fin 2 → ℝ × ℝ} {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) (A : SourceRGRawKernel)
    (hA : Summable (fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖A i.1 i.2.1 i.2.2‖))
    {r : ℝ} (hr : 0 ≤ r) :
    let B := sourceRGRawOrdinaryValueEnvelope V.value A r
    let K (mark : Prop) (n : ℕ) (W : SourceRGRawKernel) :=
      sourceRGChildMassTerm mark (0 : Fin (n + 2)) κ s 0 W
    let degree (n : ℕ) := (ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)
    let P (n : ℕ) := degree n * ∑' z, K True n A z
    let N (n : ℕ) := degree n * ∑' z, K False n B z
    (∀ n, Summable (K True n A) ∧ Summable (K False n B)) ∧
      Summable P ∧ Summable N ∧
      (∑' n, N n) ≤ (V.normAt κ ρ s).toReal +
        r * ∑' i : HmsosSampledSourceCoefficient,
          hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖A i.1 i.2.1 i.2.2‖ := by
  classical
  intro B K degree P N
  let E : SourceRGRawKernel := fun n => translationEnvelope (A n)
  let Z (n : ℕ) := Fin (n + 2) → JetLeg × (ℤ × ℤ)
  let toIndex (n : ℕ) (z : Z n) : HmsosSampledSourceCoefficient :=
    ⟨n + 2, (fun j => (z j).1), (fun j => (z j).2)⟩
  let C (i : HmsosSampledSourceCoefficient) := hmsosSampledSourceDiscWeight κ ρ s 0 i *
    ‖A i.1 i.2.1 i.2.2‖
  have hindex : Function.Injective (fun z : Σ n, Z n => toIndex z.1 z.2) := by
    rintro ⟨n, z⟩ ⟨m, y⟩ h
    have hn := congrArg Sigma.fst h
    dsimp only [toIndex] at hn
    obtain rfl : n = m := by omega
    have hzy := (Sigma.mk.inj h).2.eq
    exact congrArg (Sigma.mk n) (funext fun j =>
      Prod.ext (congrFun (congrArg Prod.fst hzy) j) (congrFun (congrArg Prod.snd hzy) j))
  have hC (i : HmsosSampledSourceCoefficient) : 0 ≤ C i := by
    unfold C hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hMark (n : ℕ) (z : Z n) : C (toIndex n z) = degree n * K True n A z := by
    simp only [C, toIndex, degree, K, hmsosSampledSourceDiscWeight, sourceRGChildMassTerm,
      sourceAnchoredAreaWeight, zero_mul, add_zero, ite_true, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hs.le]
    ring
  have hM := hA.comp_injective hindex
  obtain ⟨hM', hP⟩ := (summable_sigma_of_nonneg
    (fun z : Σ n, Z n => hC (toIndex z.1 z.2))).mp hM
  have hdeg (n : ℕ) : 0 < degree n := by unfold degree; positivity
  have hArows (n : ℕ) : Summable (K True n A) := by
    apply (summable_mul_left_iff (hdeg n).ne').mp
    exact (hM' n).congr (hMark n)
  have hPs : Summable P := hP.congr fun n => by
    simp_rw [hMark, tsum_mul_left, P]
    rfl
  let eMass (n : ℕ) := degree n * ∑' z, K False n E z
  let vMass (n : ℕ) := degree n * ∑' z, K False n V.value z
  let pins (n : ℕ) : Fin (n + 2) := 0
  have hE := hmsosSampledSourceDiscWeight_translationEnvelope_degreeMass A hκ hρ hs 0 hA pins
  let S (n : ℕ) : Set (Z n) := {z | (z (pins n)).2 = 0}
  let eTerm (n : ℕ) (y : Z n) := (degree n * s ^ jetWordOrder (fun j => (y j).1) *
        ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y j).2))) *
        ‖E (n + 2) (fun j => (y j).1) (fun j => (y j).2)‖
  have hErow (n : ℕ) (z : Z n) : degree n * K False n E z = (S n).indicator (eTerm n) z := by
    by_cases hz : z ∈ S n
    · have hz' : (z 0).2 = 0 := hz
      simp only [Set.indicator_of_mem hz, K, eTerm, sourceRGChildMassTerm, ite_false,
        hz', ite_true, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      ring
    · have hz' : (z 0).2 ≠ 0 := hz
      simp only [Set.indicator_of_notMem hz, K, sourceRGChildMassTerm, ite_false,
        hz', mul_zero]
  have hEr (n : ℕ) : Summable (K False n E) := by
    apply (summable_mul_left_iff (hdeg n).ne').mp
    have ht : Summable (eTerm n ∘ (Subtype.val : S n → Z n)) := hE.1 n
    exact ((summable_subtype_iff_indicator (s := S n) (f := eTerm n)).mp ht).congr
      (fun z => (hErow n z).symm)
  have heSum (n : ℕ) :
      eMass n = ∑' z : S n, eTerm n z.val := by
    dsimp only [eMass]
    rw [← tsum_mul_left, tsum_congr (hErow n), ← tsum_subtype]
  have hEs : Summable eMass := hE.2.1.congr (fun n => (heSum n).symm)
  have hEsum : (∑' n, eMass n) ≤ ∑' i, C i := by
    simp_rw [heSum]
    exact hE.2.2
  have hVr (n : ℕ) : Summable (K False n V.value) :=
    (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ hs 0 n 0).1
  have hVeq (n : ℕ) : vMass n = V.oneStepInputDegreeMass κ ρ s (n + 2) := by
    by_cases hn : Even (n + 2)
    · simpa only [vMass, K, degree, mul_pow] using
        sourceRGChildMassTerm_ordinary_weighted_of_finiteAt hV hρ hs 0 n hn 0
    · have hz (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
          V.value (n + 2) α x = 0 := V.support _ _ (fun h => hn h.2.1) _
      have hz' : V.degreeNorm κ s n = 0 := by
        simp [JetKernel.degreeNorm, JetKernel.sectorNorm_eq_at _ _ _ _ _ 0, hz]
      have hm := (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ hs 0 n 0).2
      simp only [vMass, K, hm, hz', ENNReal.toReal_zero, mul_zero, JetKernel.oneStepInputDegreeMass_add_two]
  have hVs : Summable vMass :=
    (hV.oneStepInputDegreeMass_summable.comp_injective (show Function.Injective
      (fun n : ℕ => n + 2) from fun _ _ h => Nat.add_right_cancel h)).congr (fun n => (hVeq n).symm)
  have hVsum : (∑' n, vMass n) ≤ (V.normAt κ ρ s).toReal := by
    rw [← hV.tsum_oneStepInputDegreeMass]
    exact hVs.tsum_le_tsum_of_inj (fun n => n + 2) (fun _ _ h => Nat.add_right_cancel h)
      (fun _ _ => V.oneStepInputDegreeMass_nonneg κ ρ s _) (fun n => (hVeq n).le)
      hV.oneStepInputDegreeMass_summable
  have hB (n : ℕ) (z : Z n) :
      K False n B z = K False n V.value z + r * K False n E z := by
    have hb (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
        ‖B (n + 2) α x‖ = ‖V.value (n + 2) α x‖ + r * ‖E (n + 2) α x‖ := by
      unfold B sourceRGRawOrdinaryValueEnvelope E
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    unfold K sourceRGChildMassTerm
    simp only [ite_false, norm_mul, hb]
    split <;> ring
  have hBr (n : ℕ) : Summable (K False n B) :=
    ((hVr n).add ((hEr n).mul_left r)).congr (fun z => (hB n z).symm)
  have hNe (n : ℕ) : N n = vMass n + r * eMass n := by
    simp only [N, vMass, eMass, hB, (hVr n).tsum_add ((hEr n).mul_left r), tsum_mul_left]
    ring
  refine ⟨fun n => ⟨hArows n, hBr n⟩, hPs,
    (hVs.add (hEs.mul_left r)).congr (fun n => (hNe n).symm), ?_⟩
  simp_rw [hNe]
  rw [hVs.tsum_add (hEs.mul_left r), tsum_mul_left]
  exact add_le_add hVsum (mul_le_mul_of_nonneg_left hEsum hr)

end TiltedIsing.Impl.RG
