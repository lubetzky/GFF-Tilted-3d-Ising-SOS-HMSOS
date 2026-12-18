-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSampling

import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # The source-anchored spatial remainder -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem sum_weighted_rows {I O : Type*} (out : I → O)
    (v : I → ℂ) (w : O → ℝ) (hw : ∀ o, 0 < w o)
    (h : (∑' i, ENNReal.ofReal (‖v i‖ * w (out i))) < ⊤) :
    let U (o : O) := ∑' i : out ⁻¹' {o}, v i
    (∑' o, ENNReal.ofReal (‖U o‖ * w o)) ≤
      (∑' i, ENNReal.ofReal (‖v i‖ * w (out i))) ∧
    ∀ (cap : ℝ) (F : O → ℂ), (∀ o, ‖F o‖ ≤ cap * w o) →
      (∑' o, U o * F o) = ∑' i, v i * F (out i) := by
  intro U
  let B (i : I) := v i * (w (out i) : ℂ)
  have hB : Summable (fun i => ‖B i‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    simpa only [B, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hw _)] using h.ne
  let S (o : O) := ∑' i : out ⁻¹' {o}, B i
  let R (o : O) := S o / (w o : ℂ)
  have hRU (o : O) : R o = U o := by
    have hS : S o = U o * (w o : ℂ) := by
      change (∑' i : out ⁻¹' {o}, B i) = (∑' i : out ⁻¹' {o}, v i) * (w o : ℂ)
      rw [← tsum_mul_right]
      apply tsum_congr
      intro i
      have hi : out i.val = o := i.property
      simp only [B, hi]
    change S o / (w o : ℂ) = U o
    rw [hS, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (hw o).ne')]
  simp_rw [← hRU]
  constructor
  · have hs (o : O) : ENNReal.ofReal (‖R o‖ * w o) ≤
        ∑' i : out ⁻¹' {o}, ‖B i‖ₑ := by
      have hf := (norm_tsum_le_tsum_norm (hB.subtype (out ⁻¹' {o})))
      have he : ‖R o‖ * w o = ‖S o‖ := by
        change ‖S o / (w o : ℂ)‖ * w o = ‖S o‖
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw o),
          div_mul_cancel₀ _ (hw o).ne']
      calc
        _ = ENNReal.ofReal ‖S o‖ := congrArg ENNReal.ofReal he
        _ ≤ ENNReal.ofReal (∑' i : out ⁻¹' {o}, ‖B i‖) := ENNReal.ofReal_le_ofReal hf
        _ = ∑' i : out ⁻¹' {o}, ENNReal.ofReal ‖B i‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hB.subtype (out ⁻¹' {o}))
        _ = _ := tsum_congr fun _ => ofReal_norm _
    refine (ENNReal.tsum_le_tsum hs).trans_eq ?_
    rw [ENNReal.tsum_fiberwise (fun i => ‖B i‖ₑ) out]
    apply tsum_congr
    intro i
    simp only [← ofReal_norm, B, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw _)]
  · intro cap F hF
    let b (i : I) := v i * F (out i)
    have hb : Summable b := by
      apply Summable.of_norm
      refine (hB.mul_left cap).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      intro i
      simp only [b, B, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hw _)]
      exact (mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)).trans_eq (by ring)
    have hrow (o : O) : R o * F o = ∑' i : out ⁻¹' {o}, b i := by
      have hw' : (w o : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw o).ne'
      rw [show R o * F o = S o * (F o / (w o : ℂ)) by unfold R; ring]
      change (∑' i : out ⁻¹' {o}, B i) * (F o / (w o : ℂ)) = _
      rw [← tsum_mul_right]
      apply tsum_congr
      intro i
      have hi : out i.val = o := i.property
      simp only [B, b, hi]
      field_simp
    simp_rw [hrow]
    exact (hb.hasSum.tsum_fiberwise out).tsum_eq

private abbrev Position := Fin 2 → ℤ × ℤ
private abbrev Word := Fin 2 → JetMultiIndex
private abbrev Output := Word × Position

private noncomputable def spaceWeight (κ s : ℝ) (x : Position) : ℝ :=
  jetPositionWeight κ s (sourceBilinearAnchor x).val

private def wordOrder (m : Word) : ℕ := ∑ i, (m i).order

private noncomputable def outputWeight (κ s : ℝ) (u : Output) : ℝ :=
  s ^ wordOrder u.1 * spaceWeight κ s u.2

private noncomputable def sourceMoment (x : Position) : ℝ :=
  ∑ i, momentumNorm (rgIntegerDisplacement (x i))

private theorem phase_norm (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (x : Position) :
    ‖jetSymbolPhase α q x‖ = 1 := by
  simp only [jetSymbolPhase, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.norm_exp_I_mul_ofReal]

private theorem wordMultiplier_bound (α : Fin 2 → Fin 4) (m : Word)
    (q : Fin 2 → ℝ × ℝ) {t : ℝ} (hq : ∀ i, momentumNorm (q i) ≤ t) :
    ‖jetWordMultiplier α m q‖ ≤ t ^ wordOrder m := by
  rw [jetWordMultiplier, norm_prod, wordOrder, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => ?_)
  apply jetLegMultiplier_norm_le_of_coordinates
  intro a
  have h := (momentumProductNorm_le (q i)).trans (hq i)
  by_cases ha : a = 0
  · simpa only [jetMomentumCoordinate, ha, ite_true, ← Real.norm_eq_abs] using
      (norm_fst_le (q i)).trans h
  · simpa only [jetMomentumCoordinate, ha, ite_false, ← Real.norm_eq_abs] using
      (norm_snd_le (q i)).trans h

private theorem spaceWeight_one_le (κ t : ℝ) (hκ : 0 ≤ κ) (x : Position) :
    1 ≤ spaceWeight κ t x :=
  Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))

private theorem nonzeroWord_gain (m : Word) (hm : m ≠ fun _ => JetMultiIndex.zero)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hts : t ≤ s) :
    t ^ wordOrder m ≤ (t / s) * s ^ wordOrder m := by
  have h : 0 < wordOrder m := by
    by_contra H
    apply hm
    funext i
    apply (JetMultiIndex.order_eq_zero_iff _).1
    have hi : (m i).order ≤ wordOrder m :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (m j).order) (Finset.mem_univ i)
    omega
  obtain ⟨l, hl⟩ : ∃ l : ℕ, wordOrder m = l + 1 := ⟨wordOrder m - 1, by omega⟩
  rw [hl, pow_succ, pow_succ]
  have he : t / s * (s ^ l * s) = s ^ l * t := by field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hts _) ht

private theorem eval_absSummable {I O : Type*} (out : I → O) (v : I → ℂ)
    (w : O → ℝ) (F : O → ℂ) {cap : ℝ} (hcap : 0 ≤ cap)
    (hF : ∀ o, ‖F o‖ ≤ cap * w o)
    (h : (∑' i, ENNReal.ofReal (‖v i‖ * w (out i))) < ⊤) :
    Summable (fun i => ‖v i * F (out i)‖) := by
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  have hb : (∑' i, ‖v i * F (out i)‖ₑ) ≤
      ENNReal.ofReal cap * ∑' i, ENNReal.ofReal (‖v i‖ * w (out i)) := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_mul hcap]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)).trans_eq (by ring)
  exact (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)).ne

private abbrev Kernel := Word → Position → ℂ
private abbrev TaylorRow := Position × (Fin 2 × (Fin 2 × (ℤ × ℤ)))

private def zeroWord : Word := fun _ => JetMultiIndex.zero

private theorem zeroWord_order : wordOrder zeroWord = 0 := by
  simp [wordOrder, zeroWord, JetMultiIndex.order, JetMultiIndex.zero]

private noncomputable def inputMass (K : Kernel) (κ s : ℝ) (u : Output) : ENNReal :=
  ENNReal.ofReal (‖K u.1 u.2‖ * outputWeight κ s u * (1 + s * sourceMoment u.2))

private noncomputable def carried (K : Kernel) (u : Output) : ℂ :=
  if u.1 = zeroWord then 0 else K u.1 u.2

private def taylorOutput (i : TaylorRow) : Output :=
  (sourceBilinearUnit i.2.1 i.2.2.1, sourceBilinearSample i.1 i.2.1 i.2.2.2)

private noncomputable def taylorCoefficient [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (K : Kernel) (i : TaylorRow) : ℂ :=
  K zeroWord i.1 * sourceBilinearRow D k i.1 i.2.1 i.2.2.1 i.2.2.2

private theorem inputMass_zeroWord (K : Kernel) (κ s : ℝ) (x : Position) :
    inputMass K κ s (zeroWord, x) =
      ENNReal.ofReal (‖K zeroWord x‖ * spaceWeight κ s x * (1 + s * sourceMoment x)) := by
  simp only [inputMass, outputWeight, zeroWord_order, pow_zero, one_mul]

private theorem zeroWord_mass_le (K : Kernel) (κ s : ℝ) :
    (∑' x : Position, inputMass K κ s (zeroWord, x)) ≤ ∑' u, inputMass K κ s u :=
  ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun x : Position => (zeroWord, x)) (fun _ _ h => congrArg Prod.snd h) _

private theorem carried_mass_le (K : Kernel) {κ t s : ℝ} (hκ : 0 ≤ κ)
    (ht : 0 ≤ t) (hs : 0 < s) (hts : t ≤ s) :
    (∑' u, ENNReal.ofReal (‖carried K u‖ * outputWeight κ t u)) ≤
      ENNReal.ofReal (t / s) * ∑' u, inputMass K κ s u := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro u
  by_cases hu : u.1 = zeroWord
  · simp [carried, hu]
  simp only [carried, hu, ite_false, inputMass, outputWeight]
  have hq : 0 ≤ t / s := div_nonneg ht hs.le
  rw [← ENNReal.ofReal_mul hq]
  apply ENNReal.ofReal_le_ofReal
  have hW := jetPositionWeight_scale_mono (sourceBilinearAnchor u.2).val hκ hts
  have hP := nonzeroWord_gain u.1 hu ht hs hts
  have hM₀ : 0 ≤ sourceMoment u.2 := Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
  calc
    _ ≤ ‖K u.1 u.2‖ * (((t / s) * s ^ wordOrder u.1) * spaceWeight κ s u.2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hP hW (Real.exp_pos _).le
        (mul_nonneg hq (pow_nonneg hs.le _))) (norm_nonneg _)
    _ = (t / s) * (‖K u.1 u.2‖ * (s ^ wordOrder u.1 * spaceWeight κ s u.2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right
        (mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le))
        (le_add_of_nonneg_right (mul_nonneg hs.le hM₀))) hq

private theorem taylor_mass_le [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (K : Kernel) {C κ s : ℝ}
    (hC : 0 < C) (hs : 0 < s)
    (hrow : ∀ (x : Position) (a b : Fin 2),
      (∑' y : ℤ × ℤ, ENNReal.ofReal (outputWeight κ (infraredScale D k)
        (taylorOutput (x, a, b, y))) * ‖sourceBilinearRow D k x a b y‖ₑ) ≤
          ENNReal.ofReal (C * (infraredScale D k / s) *
            (s * momentumNorm (rgIntegerDisplacement (x a))) * spaceWeight κ s x)) :
    (∑' i, ENNReal.ofReal
      (‖taylorCoefficient D k K i‖ * outputWeight κ (infraredScale D k) (taylorOutput i))) ≤
      ENNReal.ofReal (2 * C * (infraredScale D k / s)) * ∑' u, inputMass K κ s u := by
  let t := infraredScale D k
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let f (i : TaylorRow) := ENNReal.ofReal (‖taylorCoefficient D k K i‖ * outputWeight κ t (taylorOutput i))
  change (∑' i, f i) ≤ _
  rw [ENNReal.tsum_prod']
  calc
    _ ≤ ∑' x : Position, ENNReal.ofReal (2 * C * (t / s)) * inputMass K κ s (zeroWord, x) := by
      apply ENNReal.tsum_le_tsum
      intro x
      have hwt : 0 ≤ spaceWeight κ s x := (Real.exp_pos _).le
      let A (a : Fin 2) := C * (t / s) * (s * momentumNorm (rgIntegerDisplacement (x a))) *
        spaceWeight κ s x * ‖K zeroWord x‖
      have hA (a : Fin 2) : 0 ≤ A a := by
        dsimp only [A]
        exact mul_nonneg (mul_nonneg (by positivity [momentumNorm_nonneg (rgIntegerDisplacement (x a))])
          hwt) (norm_nonneg _)
      have ha (a b : Fin 2) :
          (∑' y : ℤ × ℤ, f (x, a, b, y)) ≤ ENNReal.ofReal (A a) := by
        let W (y : ℤ × ℤ) := outputWeight κ t (taylorOutput (x, a, b, y))
        have he (y : ℤ × ℤ) :
            f (x, a, b, y) = ENNReal.ofReal ‖K zeroWord x‖ *
              (ENNReal.ofReal (W y) * ‖sourceBilinearRow D k x a b y‖ₑ) := by
          change ENNReal.ofReal (‖K zeroWord x * sourceBilinearRow D k x a b y‖ * W y) = _
          rw [norm_mul, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
            ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
          simp only [ofReal_norm]
          ac_rfl
        simp only [he, ENNReal.tsum_mul_left]
        refine (mul_le_mul' le_rfl (hrow x a b)).trans_eq ?_
        rw [← ENNReal.ofReal_mul (norm_nonneg _)]
        congr 1
        unfold A
        ring
      rw [ENNReal.tsum_prod', tsum_fintype]
      calc
        _ ≤ ∑ a : Fin 2, ∑ _b : Fin 2, ENNReal.ofReal (A a) := by
          apply Finset.sum_le_sum
          intro a _
          rw [ENNReal.tsum_prod', tsum_fintype]
          exact Finset.sum_le_sum fun b _ => ha a b
        _ ≤ _ := by
          have h₂ : 0 ≤ 2 * C * (t / s) := by positivity
          simp only [Fin.sum_univ_two, ← ENNReal.ofReal_add (hA _)
            (hA _), ← ENNReal.ofReal_add (add_nonneg (hA _) (hA _))
            (add_nonneg (hA _) (hA _))]
          rw [inputMass_zeroWord, ← ENNReal.ofReal_mul h₂]
          apply ENNReal.ofReal_le_ofReal
          have hnon : 0 ≤ 2 * C * (t / s) * spaceWeight κ s x * ‖K zeroWord x‖ :=
            mul_nonneg (mul_nonneg h₂ hwt) (norm_nonneg _)
          have hsum : sourceMoment x = momentumNorm (rgIntegerDisplacement (x 0)) +
              momentumNorm (rgIntegerDisplacement (x 1)) := Fin.sum_univ_two _
          rw [hsum]
          calc
            _ = (2 * C * (t / s) * spaceWeight κ s x * ‖K zeroWord x‖) *
                (s * (momentumNorm (rgIntegerDisplacement (x 0)) +
                  momentumNorm (rgIntegerDisplacement (x 1)))) := by unfold A; ring
            _ ≤ (2 * C * (t / s) * spaceWeight κ s x * ‖K zeroWord x‖) *
                (1 + s * (momentumNorm (rgIntegerDisplacement (x 0)) +
                  momentumNorm (rgIntegerDisplacement (x 1)))) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hnon
            _ = _ := by ring
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (zeroWord_mass_le K κ s)

private noncomputable def symbolTest (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (u : Output) : ℂ :=
  jetSymbolPhase α q u.2 * jetWordMultiplier α u.1 q

private theorem symbolTest_norm_le (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    {κ t a : ℝ} (hκ : 0 ≤ κ) (ht : 0 < t) (hq : ∀ i, momentumNorm (q i) ≤ a) (u : Output) :
    ‖symbolTest α q u‖ ≤ (max 1 (a / t)) ^ 4 * outputWeight κ t u := by
  rw [symbolTest, norm_mul, phase_norm, one_mul]
  let c := max 1 (a / t)
  have hc : 1 ≤ c := le_max_left _ _
  have ha : a ≤ c * t := (div_le_iff₀ ht).mp (le_max_right _ _)
  have ho : wordOrder u.1 ≤ 4 := by
    rw [wordOrder, Fin.sum_univ_two]
    exact Nat.add_le_add (u.1 0).property (u.1 1).property
  calc
    _ ≤ (c * t) ^ wordOrder u.1 := wordMultiplier_bound α u.1 q fun i => (hq i).trans ha
    _ = c ^ wordOrder u.1 * t ^ wordOrder u.1 := mul_pow _ _ _
    _ ≤ c ^ 4 * t ^ wordOrder u.1 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc ho) (pow_nonneg ht.le _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (pow_nonneg ht.le _) (spaceWeight_one_le κ t hκ _))
      (pow_nonneg (zero_le_one.trans hc) _)

private theorem zeroWord_summable (K : Kernel) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hM : (∑' u, inputMass K κ s u) < ⊤) :
    Summable (fun x => ‖K zeroWord x‖) := by
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  apply ne_top_of_le_ne_top hM.ne
  calc
    _ ≤ ∑' x : Position, inputMass K κ s (zeroWord, x) := by
      apply ENNReal.tsum_le_tsum
      intro x
      rw [← ofReal_norm, inputMass_zeroWord]
      apply ENNReal.ofReal_le_ofReal
      have hp := spaceWeight_one_le κ s hκ x
      have hm : 1 ≤ 1 + s * sourceMoment x :=
        le_add_of_nonneg_right (mul_nonneg hs (Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _))
      exact (le_mul_of_one_le_right (norm_nonneg _) hp).trans
        (le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (zero_le_one.trans hp)) hm)
    _ ≤ _ := zeroWord_mass_le K κ s

private theorem symbol_eq_tsum (K : Kernel) (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (h : Summable (fun u : Output => K u.1 u.2 * symbolTest α q u)) :
    sourceBilinearSymbol α K q = ∑' u : Output, K u.1 u.2 * symbolTest α q u := by
  rw [h.tsum_prod, tsum_fintype, sourceBilinearSymbol]
  apply Finset.sum_congr rfl
  intro m _
  simp only [symbolTest, ← mul_assoc, tsum_mul_right]

private theorem carried_symbol (K : Kernel) (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (h : Summable (fun u => carried K u * symbolTest α q u)) :
    (∑' u, carried K u * symbolTest α q u) =
      sourceBilinearSymbol α K q - ∑' x, K zeroWord x * jetSymbolPhase α q x := by
  classical
  let T (m : Word) := (∑' x, K m x * jetSymbolPhase α q x) * jetWordMultiplier α m q
  have hz : T zeroWord = ∑' x, K zeroWord x * jetSymbolPhase α q x := by
    simp [T, zeroWord, jetWordMultiplier]
  rw [h.tsum_prod, tsum_fintype, sourceBilinearSymbol]
  change (∑ m, ∑' x, carried K (m, x) * symbolTest α q (m, x)) =
    (∑ m, T m) - ∑' x, K zeroWord x * jetSymbolPhase α q x
  rw [← Finset.sum_erase_add Finset.univ T (Finset.mem_univ zeroWord), hz, add_sub_cancel_right]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ zeroWord)]
  simp only [carried, ite_true, zero_mul, tsum_zero, add_zero]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := (Finset.mem_erase.mp hm).1
  simp only [hm', ite_false, symbolTest, ← mul_assoc, tsum_mul_right, T]

private theorem taylor_symbol [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    {t : ℝ} (hR : t ≤ JetSamplingKernel.plateau D k) (hπ : t ≤ Real.pi)
    (K : Kernel) (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) (hq : ∀ i, momentumNorm (q i) ≤ t)
    (hK : Summable (fun x => ‖K zeroWord x‖))
    (h : Summable (fun i => taylorCoefficient D k K i * symbolTest α q (taylorOutput i))) :
    (∑' i, taylorCoefficient D k K i * symbolTest α q (taylorOutput i)) =
      (∑' x, K zeroWord x * jetSymbolPhase α q x) - ∑' x, K zeroWord x := by
  have hL : Summable (fun x => K zeroWord x * jetSymbolPhase α q x) := by
    apply Summable.of_norm
    simpa only [norm_mul, phase_norm, mul_one] using hK
  rw [h.tsum_prod, ← hL.tsum_sub hK.of_norm]
  apply tsum_congr
  intro x
  have hx := h.prod_factor x
  rw [hx.tsum_prod, tsum_fintype]
  calc
    _ = ∑ a : Fin 2, ∑ b : Fin 2, ∑' y : ℤ × ℤ,
        K zeroWord x * (sourceBilinearRow D k x a b y * symbolTest α q (taylorOutput (x, a, b, y))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [(hx.prod_factor a).tsum_prod, tsum_fintype]
      simp only [taylorCoefficient, mul_assoc]
    _ = _ := by
      simp only [tsum_mul_left, ← Finset.mul_sum]
      change K zeroWord x * (∑ a : Fin 2, ∑ b : Fin 2, ∑' y : ℤ × ℤ,
        sourceBilinearRow D k x a b y *
          (jetSymbolPhase α q (sourceBilinearSample x a y) *
            jetWordMultiplier α (sourceBilinearUnit a b) q)) = _
      rw [sourceBilinearRow_symbol D k hd hR hπ α q hq x, mul_sub, mul_one]

private abbrev RemainderRow := Output ⊕ TaylorRow

private def remainderOutput : RemainderRow → Output := Sum.elim id taylorOutput

private noncomputable def remainderCoefficient [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (K : Kernel) : RemainderRow → ℂ :=
  Sum.elim (carried K) (taylorCoefficient D k K)

/-- Spatial projection of a source-relative bilinear. Every sampled
contribution is added on its actual output fibre. Its coefficients
are defined directly by the signed sum. -/
noncomputable def sourceBilinearSpatialRemainder [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ)
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ) : ℂ :=
  ∑' i : remainderOutput ⁻¹' {(m, x)}, remainderCoefficient D k K i

private theorem remainder_coefficient_symbol [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (K : Kernel) (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    {t : ℝ} (hq : ∀ i, momentumNorm (q i) ≤ t)
    (hR : t ≤ JetSamplingKernel.plateau D k) (hπ : t ≤ Real.pi)
    (hK : Summable (fun x => ‖K zeroWord x‖))
    (h₀ : Summable (fun u => carried K u * symbolTest α q u))
    (h₁ : Summable (fun i => taylorCoefficient D k K i * symbolTest α q (taylorOutput i))) :
    (∑' i, remainderCoefficient D k K i * symbolTest α q (remainderOutput i)) =
      sourceBilinearSymbol α K q - ∑' x, K zeroWord x := by
  have hSplit : (∑' i, remainderCoefficient D k K i * symbolTest α q (remainderOutput i)) =
      (∑' u, carried K u * symbolTest α q u) +
        ∑' i, taylorCoefficient D k K i * symbolTest α q (taylorOutput i) :=
    Summable.tsum_sum (f := fun i =>
      remainderCoefficient D k K i * symbolTest α q (remainderOutput i)) h₀ h₁
  rw [hSplit, carried_symbol K α q h₀, taylor_symbol D k hd hR hπ K α q hq hK h₁]
  abel

private theorem remainder_coefficient_mass [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (K : Kernel) (κ t : ℝ) (B₀ B₁ : ENNReal)
    (h₀ : (∑' u, ENNReal.ofReal (‖carried K u‖ * outputWeight κ t u)) ≤ B₀)
    (h₁ : (∑' i, ENNReal.ofReal
      (‖taylorCoefficient D k K i‖ * outputWeight κ t (taylorOutput i))) ≤ B₁) :
    (∑' i, ENNReal.ofReal
      (‖remainderCoefficient D k K i‖ * outputWeight κ t (remainderOutput i))) ≤ B₀ + B₁ := by
  let f (i : RemainderRow) := ENNReal.ofReal
    (‖remainderCoefficient D k K i‖ * outputWeight κ t (remainderOutput i))
  change (∑' i, f i) ≤ _
  exact (Summable.tsum_sum (f := f) ENNReal.summable ENNReal.summable).le.trans
    (add_le_add h₀ h₁)

private theorem project_sub_eq (loc : Loc) (α : Fin 2 → Fin 4)
    (hα : (α 0).val % 2 ≠ (α 1).val % 2) (q : Fin 2 → ℝ × ℝ) (K : Kernel) :
    sourceBilinearSymbol α K q - ∑' x, K zeroWord x =
      loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α K) q := by
  rw [Loc.remainder, sourceBilinearSymbol_project_eq loc α hα]
  rfl

private theorem assemble_remainder [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (K : Kernel) (loc : Loc) (α : Fin 2 → Fin 4) (hα : (α 0).val % 2 ≠ (α 1).val % 2)
    {t κ : ℝ} (ht : 0 < t) (hκ : 0 ≤ κ) (hK : Summable (fun x => ‖K zeroWord x‖))
    (B₀ B₁ : ENNReal) (hB₀ : B₀ < ⊤) (hB₁ : B₁ < ⊤)
    (h₀ : (∑' u, ENNReal.ofReal (‖carried K u‖ * outputWeight κ t u)) ≤ B₀)
    (h₁ : (∑' i, ENNReal.ofReal
      (‖taylorCoefficient D k K i‖ * outputWeight κ t (taylorOutput i))) ≤ B₁) :
    let R := sourceBilinearSpatialRemainder D k K
    (∀ a : ℝ, a ≤ JetSamplingKernel.plateau D k → a ≤ Real.pi →
        ∀ q : Fin 2 → ℝ × ℝ, (∀ i, momentumNorm (q i) ≤ a) →
        sourceBilinearSymbol α R q =
          loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α K) q) ∧
      (∑' u : Output, ENNReal.ofReal (‖R u.1 u.2‖ * outputWeight κ t u)) ≤ B₀ + B₁ := by
  intro R
  have hv := remainder_coefficient_mass D k K κ t B₀ B₁ h₀ h₁
  have hbound : B₀ + B₁ < ⊤ := ENNReal.add_lt_top.mpr ⟨hB₀, hB₁⟩
  obtain ⟨hT, hEval⟩ := sum_weighted_rows remainderOutput (remainderCoefficient D k K)
    (outputWeight κ t) (fun u => mul_pos (pow_pos ht _) (Real.exp_pos _)) (hv.trans_lt hbound)
  let T (u : Output) := R u.1 u.2
  have hm : (∑' u, ENNReal.ofReal (‖T u‖ * outputWeight κ t u)) ≤ B₀ + B₁ := hT.trans hv
  refine ⟨?_, hm⟩
  intro a hR hπ q hq
  let cap := (max 1 (a / t)) ^ 4
  have hcap : 0 ≤ cap := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  let F := symbolTest α q
  have hF := symbolTest_norm_le α q hκ ht hq
  have hTs : Summable (fun u => T u * symbolTest α q u) :=
    (eval_absSummable id T (outputWeight κ t) F hcap hF (hm.trans_lt hbound)).of_norm
  have hv₀s : Summable (fun u => carried K u * symbolTest α q u) :=
    (eval_absSummable id (carried K) (outputWeight κ t) F hcap hF (h₀.trans_lt hB₀)).of_norm
  have hv₁s : Summable (fun i => taylorCoefficient D k K i * symbolTest α q (taylorOutput i)) :=
    (eval_absSummable taylorOutput (taylorCoefficient D k K) (outputWeight κ t) F hcap hF
      (h₁.trans_lt hB₁)).of_norm
  calc
    _ = ∑' u, T u * symbolTest α q u := symbol_eq_tsum R α q hTs
    _ = ∑' i, remainderCoefficient D k K i * symbolTest α q (remainderOutput i) :=
      hEval cap F hF
    _ = sourceBilinearSymbol α K q - ∑' x, K zeroWord x :=
      remainder_coefficient_symbol D k hd K α q hq hR hπ hK hv₀s hv₁s
    _ = _ := project_sub_eq loc α hα q K

/-- A sampled representative of the common source-bilinear remainder
in the anchored output norm. The cutoff is used on the two selected
Taylor branches. Positive-order words keep their original jet labels.
The constant is uniform in the scale gap and the input. -/
theorem sourceBilinear_spatialRemainder [JetSamplingKernel] :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D k →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c → ∀ s : ℝ, 0 < s → infraredScale D k ≤ s →
      ∀ (loc : Loc) (α : Fin 2 → Fin 4), (α 0).val % 2 ≠ (α 1).val % 2 →
      ∀ (K : (Fin 2 → JetMultiIndex) → (Fin 2 → ℤ × ℤ) → ℂ),
      let wt (t : ℝ) (x : Fin 2 → ℤ × ℤ) :=
        jetPositionWeight κ t (sourceBilinearAnchor x).val
      let M := ∑' z : (Fin 2 → JetMultiIndex) × (Fin 2 → ℤ × ℤ),
        ENNReal.ofReal (‖K z.1 z.2‖ * s ^ (∑ i, (z.1 i).order) * wt s z.2 *
          (1 + s * ∑ i, momentumNorm (rgIntegerDisplacement (z.2 i))))
      M < ⊤ →
      let t := infraredScale D k
      let R := sourceBilinearSpatialRemainder D k K
      (∀ a : ℝ, a ≤ JetSamplingKernel.plateau D k → a ≤ Real.pi →
          ∀ q : Fin 2 → ℝ × ℝ, (∀ i, momentumNorm (q i) ≤ a) →
          sourceBilinearSymbol α R q =
            loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α K) q) ∧
        (∑' z : (Fin 2 → JetMultiIndex) × (Fin 2 → ℤ × ℤ),
          ENNReal.ofReal (‖R z.1 z.2‖ * t ^ (∑ i, (z.1 i).order) * wt t z.2)) ≤
          ENNReal.ofReal (C * (t / s)) * M := by
  obtain ⟨C, c, hC, hc, hrow⟩ := sourceBilinearRow_mass_le
  refine ⟨1 + 2 * C, c, by positivity, hc, ?_⟩
  intro D k hd κ hκ hκc s hs hts loc α hα K wt M hM t R
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hMass : (∑' u, inputMass K κ s u) = M := by
    apply tsum_congr
    intro u
    simp only [inputMass, outputWeight, spaceWeight, wordOrder, sourceMoment, wt, mul_assoc]
  have h₀ := carried_mass_le K hκ ht.le hs hts
  have h₁ := taylor_mass_le D k K hC hs (hrow D k hd κ hκ hκc s hs hts)
  rw [hMass] at h₀ h₁
  have hK : Summable (fun x => ‖K zeroWord x‖) :=
    zeroWord_summable K hκ hs.le (by rw [hMass]; exact hM)
  have hB₀ : ENNReal.ofReal (t / s) * M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM
  have hB₁ : ENNReal.ofReal (2 * C * (t / s)) * M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM
  obtain ⟨hR, hnorm⟩ := assemble_remainder D k hd K loc α hα ht hκ hK _ _ hB₀ hB₁ h₀ h₁
  refine ⟨hR, ?_⟩
  have he : ENNReal.ofReal (t / s) * M + ENNReal.ofReal (2 * C * (t / s)) * M =
      ENNReal.ofReal ((1 + 2 * C) * (t / s)) * M := by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring
  simpa only [outputWeight, wordOrder, spaceWeight, wt, mul_assoc] using hnorm.trans_eq he

end TiltedIsing.Impl.RG.Packet3
