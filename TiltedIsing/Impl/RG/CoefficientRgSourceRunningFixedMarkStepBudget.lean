-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkDatumBound
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkSuccessor
import Mathlib.Tactic

/-! # One sampled step in the fixed-tuple coefficient norm -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal

/-- A field word of degree at least two, retaining the labels and sites
used in the fixed-tuple norm. -/
abbrev SourceRGFixedMarkWord := Σ n : {n : ℕ // 2 ≤ n}, Fin n.val → JetLeg × (ℤ × ℤ)

/-- The engineering, derivative and spatial weights on a single word,
in the inverse-length units for one fixed source tuple. -/
@[expose] noncomputable def sourceRGFixedMarkWordWeight {m : ℕ}
    (κ ρ s : ℝ) (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) : ℝ :=
  ρ ^ z.1.val * s ^ ((z.1.val : ℝ) / 2 - 1) *
    (s ^ jetWordOrder (fun k => (z.2 k).1) *
      sourceRGFixedMarkOutgoingWeight κ s (fun k => (z.2 k).2) e) /
    (z.1.val.factorial : ℝ)

private theorem sourceRGFixedMarkWordWeight_pos {m : ℕ} {κ ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) :
    0 < sourceRGFixedMarkWordWeight κ ρ s e z := by
  unfold sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight
  positivity

private theorem sourceRGFixedMarkWordWeight_carry_le {m : ℕ} {κ ρ s : ℝ} {ζ : ℂ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hζ : (1 / 2 : ℝ) ≤ ‖ζ‖)
    (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) :
    sourceRGFixedMarkWordWeight κ ρ (s / 2) e z * ‖ζ⁻¹ ^ (z.1.val / 2)‖ ≤
      ‖ζ‖⁻¹ * sourceRGFixedMarkWordWeight κ ρ s e z := by
  let n := z.1.val
  let t := (n : ℝ) / 2 - 1
  let k := n / 2 - 1
  have hn := z.1.property
  have hdiv : n / 2 = k + 1 := by dsimp only [k, n]; omega
  have ht : (k : ℝ) ≤ t := by
    have hn' : 2 * k + 2 ≤ n := by dsimp only [k]; omega
    have hc : (2 : ℝ) * k + 2 ≤ n := by exact_mod_cast hn'
    dsimp only [t]
    linarith
  have hz : 0 < ‖ζ‖ := lt_of_lt_of_le (by norm_num) hζ
  have hi : ‖ζ‖⁻¹ ≤ 2 := by
    exact (inv_le_iff_one_le_mul₀ hz).mpr (by linarith)
  have hp : ‖ζ‖⁻¹ ^ k ≤ (2 : ℝ) ^ t :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hz.le) hi k).trans
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht)
  have hNorm : (s / 2) ^ t * ‖ζ⁻¹ ^ (n / 2)‖ ≤ s ^ t * ‖ζ‖⁻¹ := by
    rw [Real.div_rpow hs.le (by norm_num), norm_pow, norm_inv, hdiv, pow_succ]
    calc
      _ ≤ (s ^ t / 2 ^ t) * ((2 : ℝ) ^ t * ‖ζ‖⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
      _ = _ := by field_simp [ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t)]
  let a := fun i => (z.2 i).1
  let x := fun i => (z.2 i).2
  have hDeriv := pow_le_pow_left₀ (by positivity : 0 ≤ s / 2) (by linarith : s / 2 ≤ s)
    (jetWordOrder a)
  have hWeight : sourceRGFixedMarkOutgoingWeight κ (s / 2) x e ≤
      sourceRGFixedMarkOutgoingWeight κ s x e := by
    unfold sourceRGFixedMarkOutgoingWeight
    gcongr
    linarith
  have hE := mul_le_mul hDeriv hWeight (Real.exp_nonneg _) (by positivity)
  have hFull := mul_le_mul hNorm hE
    (show 0 ≤ (s / 2) ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ (s / 2) x e by
      unfold sourceRGFixedMarkOutgoingWeight
      positivity)
    (show 0 ≤ s ^ t * ‖ζ‖⁻¹ by positivity)
  calc
    _ = (ρ ^ n / (n.factorial : ℝ)) *
        (((s / 2) ^ t * ‖ζ⁻¹ ^ (n / 2)‖) *
          ((s / 2) ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ (s / 2) x e)) := by
      unfold sourceRGFixedMarkWordWeight
      dsimp only [a, x, n, t]
      ring
    _ ≤ (ρ ^ n / (n.factorial : ℝ)) *
        ((s ^ t * ‖ζ‖⁻¹) * (s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x e)) :=
      mul_le_mul_of_nonneg_left hFull (by positivity)
    _ = _ := by unfold sourceRGFixedMarkWordWeight; dsimp only [a, x, n, t]; ring

private theorem sum_fixedWordRows_of_bounds {I W : Type*} (w : W → ℝ)
    (hw : ∀ z, 0 < w z) (f : I → W → ℂ) (A : I → ℝ)
    (hA : Summable A) (hRow : ∀ i, Summable fun z => w z * ‖f i z‖)
    (hBound : ∀ i, (∑' z, w z * ‖f i z‖) ≤ A i) :
    (∀ z, Summable fun i => ‖f i z‖) ∧
      (Summable fun z => w z * ‖∑' i, f i z‖) ∧
      ∑' z, w z * ‖∑' i, f i z‖ ≤ ∑' i, A i := by
  let g (u : I × W) := w u.2 * ‖f u.1 u.2‖
  have hg₀ (u : I × W) : 0 ≤ g u := mul_nonneg (hw u.2).le (norm_nonneg _)
  have hSum : Summable fun i => ∑' z, g (i, z) :=
    hA.of_nonneg_of_le (fun i => tsum_nonneg fun z => hg₀ (i, z)) hBound
  have hg : Summable g := (summable_prod_of_nonneg hg₀).mpr ⟨hRow, hSum⟩
  have hT := (summable_prod_of_nonneg (fun u : W × I => hg₀ (u.2, u.1))).mp hg.prod_symm
  have hf (z : W) : Summable fun i => ‖f i z‖ := by
    simpa only [g, ← mul_assoc, inv_mul_cancel₀ (hw z).ne', one_mul] using
      (hT.1 z).mul_left (w z)⁻¹
  have hle (z : W) : w z * ‖∑' i, f i z‖ ≤ ∑' i, g (i, z) :=
    (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hf z)) (hw z).le).trans_eq tsum_mul_left.symm
  have h := hT.2.of_nonneg_of_le (fun z => mul_nonneg (hw z).le (norm_nonneg _)) hle
  refine ⟨hf, h, (h.tsum_le_tsum hle hT.2).trans ?_⟩
  calc
    (∑' z, ∑' i, g (i, z)) = ∑' u : W × I, g (u.2, u.1) := hg.prod_symm.tsum_prod.symm
    _ = ∑' u, g u := (Equiv.prodComm W I).tsum_eq g
    _ = ∑' i, ∑' z, g (i, z) := hg.tsum_prod
    _ ≤ ∑' i, A i := hSum.tsum_le_tsum hBound hA

private theorem sum_fixedMarkWord_of_singleDegree
    (row : SourceRGFixedMarkWord → ℝ) (hrow : ∀ z, 0 ≤ row z)
    (n₀ : {n : ℕ // 2 ≤ n}) (hOn : Summable fun z => row ⟨n₀, z⟩)
    (hzero : ∀ n ≠ n₀, ∀ z, row ⟨n, z⟩ = 0) :
    Summable row ∧ (∑' z, row z) = ∑' z, row ⟨n₀, z⟩ := by
  classical
  have hFiber (n : {n : ℕ // 2 ≤ n}) : Summable fun z => row ⟨n, z⟩ := by
    by_cases hn : n = n₀
    · subst n
      exact hOn
    · simpa only [hzero n hn] using (summable_zero :
        Summable (0 : (Fin n.val → JetLeg × (ℤ × ℤ)) → ℝ))
  have hDegree : Summable fun n : {n : ℕ // 2 ≤ n} => ∑' z, row ⟨n, z⟩ :=
    summable_of_ne_finset_zero (s := {n₀}) fun n hn => by simp [hzero n (by simpa using hn)]
  have h := (summable_sigma_of_nonneg hrow).mpr ⟨hFiber, hDegree⟩
  exact ⟨h, h.tsum_sigma.trans (tsum_eq_single n₀ (fun n hn => by simp [hzero n hn]))⟩

private theorem sourceRGRawColorContraction_eq_zero_of_ne_degree
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (K : Fin r → SourceRGRawKernel) {n : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (h : n ≠ d.external) :
    sourceRGRawColorContraction G r d K n a x = 0 := by
  unfold sourceRGRawColorContraction sourceRGRawSector
  exact dite_eq_right h

set_option backward.isDefEq.respectTransparency false in
private theorem fixedMarkContractedWordMass_le
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hζ : H.normalization j ≠ 0)
    {E : Finset CoefficientRgEdge} {R : NNReal} (hR : 0 < R)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :
    let s := infraredScale D.shell j
    let ζ := H.normalization j
    let G := sourceRGPairing D g j
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let input (t : CoefficientRgFiniteSource E) :=
      sourceRGRawAdd (sourceRGSourceFreeInput D g H V j).value (δ t)
    (∀ a x, Summable fun u => ‖sourceRGOutgoingWickTerm G d (fun _ => input 0) a x u‖) →
    (∀ n a x, AnalyticOnNhd ℂ (fun t => δ t n a x) (Metric.ball 0 (R : ℝ))) →
    (∀ {m : ℕ} (_hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (π : Equiv.Perm (Fin d.external)),
      Summable fun u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin d.external → JetLeg × (ℤ × ℤ)) =>
        let a := fun k => (u.2 k).1
        let x := fun k => (u.2 k).2
        s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout (fun t =>
            sourceRGOutgoingWickTerm G d (fun _ => input t) a x (π, u.1, h)) e‖) →
    (Summable fun m : ℕ =>
      (∑ e : Fin (m + 1) → E, sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e) *
        (R : ℝ) ^ (m + 1)) →
    ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      let row (z : SourceRGFixedMarkWord) :=
        sourceRGFixedMarkWordWeight κ ρ (s / 2) (Subtype.val ∘ e) z *
          ‖ζ⁻¹ ^ (z.1.val / 2) * coefficientRgSourceTaylorReadout (fun t =>
            ((r + 1).factorial : ℂ)⁻¹ * sourceRGRawColorContraction G (r + 1) d
              (fun _ => input t) z.1.val (fun k => (z.2 k).1) (fun k => (z.2 k).2)) e‖
      Summable row ∧ ∑' z, row z ≤ sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e := by
  classical
  intro s ζ G δ input hOrdinary hAnalytic hRows hMass m hm e row
  obtain ⟨hAnal, hSum, hBound⟩ := sourceRGOutgoingFixedMarkTaylorDatum_bound_of_wickMass
    D g H V w j hκ hρ hζ hR d (fun z => hOrdinary _ _) hAnalytic hRows hMass hm e
  let n₀ : {n : ℕ // 2 ≤ n} := ⟨d.external, d.nonconstant⟩
  let C : ℝ := ρ ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 1) *
    ‖ζ⁻¹ ^ (d.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ / (d.external.factorial : ℝ)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hOn :
      Summable (fun z => row ⟨n₀, z⟩) ∧ ∑' z, row ⟨n₀, z⟩ ≤
        sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e := by
    let a (z : Fin d.external → JetLeg × (ℤ × ℤ)) := fun k => (z k).1
    let x (z : Fin d.external → JetLeg × (ℤ × ℤ)) := fun k => (z k).2
    let raw (z : Fin d.external → JetLeg × (ℤ × ℤ)) (t : CoefficientRgFiniteSource E) :=
      sourceRGRawColorContraction G (r + 1) d (fun _ => input t) d.external (a z) (x z)
    let bound z := s ^ jetWordOrder (a z) * sourceRGFixedMarkOutgoingWeight κ s (x z) (Subtype.val ∘ e) *
      ‖coefficientRgSourceTaylorReadout (raw z) e‖
    change Summable bound at hSum
    change C * (∑' z, bound z) ≤ _ at hBound
    have hle (z : Fin d.external → JetLeg × (ℤ × ℤ)) : row ⟨n₀, z⟩ ≤ C * bound z := by
      let c := ((r + 1).factorial : ℂ)⁻¹
      have hC : 0 ≤ C := by dsimp only [C]; positivity
      have hc : coefficientRgSourceTaylorReadout (fun t => c * raw z t) e =
          c * coefficientRgSourceTaylorReadout (raw z) e := by
        unfold coefficientRgSourceTaylorReadout
        have h := iteratedFDeriv_const_smul_apply' (a := c) ((hAnal z).contDiffAt.of_le
          (show (m : WithTop ℕ∞) ≤ ⊤ from le_top))
        change iteratedFDeriv ℂ m (fun t => c * raw z t) 0 =
          c • iteratedFDeriv ℂ m (raw z) 0 at h
        rw [h]
        simp only [ContinuousMultilinearMap.smul_apply, smul_eq_mul]
        ring
      have hw : sourceRGFixedMarkOutgoingWeight κ (s / 2) (x z) (Subtype.val ∘ e) ≤
          sourceRGFixedMarkOutgoingWeight κ s (x z) (Subtype.val ∘ e) := by
        unfold sourceRGFixedMarkOutgoingWeight
        gcongr
        linarith
      have hj : (s / 2) ^ jetWordOrder (a z) ≤ s ^ jetWordOrder (a z) :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      have h := mul_le_mul hj hw (Real.exp_nonneg _) (by positivity)
      change _ ≤ C * (s ^ jetWordOrder (a z) * _ * _)
      unfold row
      dsimp only [n₀, sourceRGFixedMarkWordWeight]
      change _ * ‖ζ⁻¹ ^ (d.external / 2) * coefficientRgSourceTaylorReadout (fun t => c * raw z t) e‖ ≤ _
      rw [hc, norm_mul, norm_mul]
      calc
        _ = C * (((s / 2) ^ jetWordOrder (a z) *
            sourceRGFixedMarkOutgoingWeight κ (s / 2) (x z) (Subtype.val ∘ e)) *
            ‖coefficientRgSourceTaylorReadout (raw z) e‖) := by unfold C c a x; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) hC
    have h := (hSum.mul_left C).of_nonneg_of_le (fun z =>
      mul_nonneg (sourceRGFixedMarkWordWeight_pos hρ (half_pos hs) (Subtype.val ∘ e) ⟨n₀, z⟩).le
        (norm_nonneg _)) hle
    exact ⟨h, (h.tsum_le_tsum hle (hSum.mul_left C)).trans (by simpa only [tsum_mul_left] using hBound)⟩
  have hzero (n : {n : ℕ // 2 ≤ n}) (hn : n ≠ n₀) (z : Fin n.val → JetLeg × (ℤ × ℤ)) :
      row ⟨n, z⟩ = 0 := by
    have hn' : n.val ≠ d.external := fun h => hn (Subtype.ext h)
    dsimp only [row]
    simp only [sourceRGRawColorContraction_eq_zero_of_ne_degree G d _ _ _ hn', mul_zero,
      coefficientRgSourceTaylorReadout, iteratedFDeriv_fun_zero, Pi.zero_apply,
      ContinuousMultilinearMap.zero_apply, norm_zero]
  have h := sum_fixedMarkWord_of_singleDegree row (fun z =>
      mul_nonneg (sourceRGFixedMarkWordWeight_pos hρ (half_pos hs) (Subtype.val ∘ e) z).le
        (norm_nonneg _)) n₀ hOn.1 hzero
  exact ⟨h.1, h.2.trans_le hOn.2⟩

end TiltedIsing.Impl.RG

end
