-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusBasisDecay
public import TiltedIsing.Impl.RG.MultiscaleRecursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One short image and an exponentially small absolute image tail -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem sampledMixed_coset_separation
    (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ) {b N : ℝ}
    (hb : 0 ≤ b) (hN : 0 ≤ N)
    (hperiod : ∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u))
    (x : ℤ × ℤ) (γ η : Γ) (hne : γ ≠ η) :
    b * N ≤ momentumNorm (rgIntegerDisplacement (x + γ.val)) +
      momentumNorm (rgIntegerDisplacement (x + η.val)) := by
  let diff := γ - η
  have hdiff : diff.val ≠ 0 := fun h =>
    hne (sub_eq_zero.mp (Subtype.ext (show diff.val = (0 : Γ).val from h)))
  have h := P.separation b N hb hN hperiod diff hdiff
  let i (z : ℤ × ℤ) := infraredEuclideanComplex (rgIntegerDisplacement z)
  have he : i diff.val = i (x + γ.val) - i (x + η.val) := by
    apply Complex.ext <;>
      simp [i, diff, infraredEuclideanComplex, rgIntegerDisplacement, Int.cast_add, Int.cast_sub,
        add_sub_add_left_eq_sub]
  have hd (z : ℤ × ℤ) : ‖i z‖ = momentumNorm (rgIntegerDisplacement z) :=
    infraredEuclideanComplex_norm _
  have hTriangle := norm_sub_le (i (x + γ.val)) (i (x + η.val))
  rw [← he, hd, hd, hd] at hTriangle
  exact h.trans hTriangle

private theorem sampledMixed_image_two_exponents
    (a s : ℝ) (ha : 0 ≤ a) (hs : 0 ≤ s) {R l : ℝ} (hR : R ≤ l) :
    Real.exp (-a * Real.sqrt (s * l)) ≤
      Real.exp (-(a / 2) * Real.sqrt (s * R)) * Real.exp (-(a / 2) * Real.sqrt (s * l)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hR hs)) (div_nonneg ha zero_le_two)
  linarith only [h]

/-- The absolute exponential image envelope has at most one contribution
at full strength. Every other image spends a winding factor, whether
or not the coset has a short lift. The estimate is uniform in the coset,
the period basis and all admitted shell scales (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_imageEnvelope_le_one_add_winding
    (a b lo : ℝ) (ha : 0 < a) (hb : 0 < b) (hlo : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ) (N s : ℝ),
      0 < N → 0 < s → lo ≤ N * s →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (x : ℤ × ℤ),
      let L (γ : Γ) := momentumNorm (rgIntegerDisplacement (x + γ.val))
      let f (γ : Γ) := Real.exp (-a * Real.sqrt (s * L γ))
      Summable f ∧ (∑' γ, f γ) ≤ 1 + C * Real.exp (-(a / 2) * Real.sqrt (s * (b * N / 2))) := by
  obtain ⟨C, hC, hBild⟩ := infraredTorus_basis_image_bound_of_decay (a / 2) b lo (half_pos ha) hb hlo
  refine ⟨C, hC, ?_⟩
  intro Γ P N s hN hs hstop hperiod x L f
  let slow (u : ℝ × ℝ) := Real.exp (-(a / 2) * Real.sqrt (s * momentumNorm u))
  let g (γ : Γ) := slow (rgIntegerDisplacement (x + γ.val))
  obtain ⟨hG, hMass⟩ := hBild Γ P N s 1 hN hs zero_le_one hstop hperiod 1 (fun _ => by simp)
    (fun u => (slow u : ℂ)) (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]) x
  simp only [AddChar.one_apply, one_mul, mul_one] at hG hMass
  have hg : Summable g := Complex.summable_ofReal.mp hG
  have hMass' : (∑' γ, g γ) ≤ C := by
    change ‖∑' γ : Γ, (g γ : ℂ)‖ ≤ _ at hMass
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _)] at hMass
    have hExp : Real.exp (-(a / 2 / 2) * Real.sqrt
        (s * infraredTorusDistance Γ (x : (ℤ × ℤ) ⧸ Γ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos (half_pos ha)).le) (Real.sqrt_nonneg _))
    exact hMass.trans (mul_le_of_le_one_right hC.le hExp)
  have hf : Summable f := hg.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun γ =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ha]) (Real.sqrt_nonneg _)))
  let R := b * N / 2
  let short : Set Γ := {γ | L γ < R}
  have hUnique : Subsingleton short := by
    constructor
    intro γ η
    apply Subtype.ext
    by_contra hne
    have h := sampledMixed_coset_separation Γ P hb.le hN.le hperiod x γ.val η.val hne
    exact (not_lt_of_ge h) ((add_lt_add γ.property η.property).trans_eq (add_halves (b * N)))
  let hShortSubsingleton : Subsingleton short := hUnique
  let hShortFintype : Fintype short := Fintype.ofFinite _
  have hShort : (∑' γ : short, f γ.val) ≤ 1 := by
    rw [tsum_fintype]
    have hCard : Fintype.card short ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hUnique
    calc
      _ ≤ ∑ _γ : short, (1 : ℝ) := Finset.sum_le_sum (fun _ _ =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.sqrt_nonneg _)))
      _ = (Fintype.card short : ℝ) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_one]
      _ ≤ 1 := by exact_mod_cast hCard
  let decay := Real.exp (-(a / 2) * Real.sqrt (s * R))
  have hLong : (∑' γ : (shortᶜ : Set Γ), f γ.val) ≤ C * decay := by
    have hDom : ∀ γ : (shortᶜ : Set Γ), f γ.val ≤ decay * g γ.val := fun γ =>
      sampledMixed_image_two_exponents a s ha.le hs.le (le_of_not_gt γ.property)
    calc
      _ ≤ ∑' γ : (shortᶜ : Set Γ), decay * g γ.val :=
        (hf.subtype _).tsum_le_tsum hDom ((hg.subtype _).mul_left decay)
      _ = decay * (∑' γ : (shortᶜ : Set Γ), g γ.val) := tsum_mul_left
      _ ≤ decay * C := mul_le_mul_of_nonneg_left
        ((tsum_comp_le_tsum_of_inj hg (fun _ => Real.exp_nonneg _) Subtype.val_injective).trans hMass')
        (Real.exp_nonneg _)
      _ = _ := mul_comm _ _
  refine ⟨hf, ?_⟩
  rw [← hf.tsum_subtype_add_tsum_subtype_compl short]
  exact add_le_add hShort hLong

end TiltedIsing.Impl.Transfer

end
