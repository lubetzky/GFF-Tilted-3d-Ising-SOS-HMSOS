-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedGram
public import TiltedIsing.Impl.RG.FiniteWindowStagedWickExpansion
import Mathlib.Tactic
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge

/-! # The size of the Wick weights of a wedge of black and white linear forms

For a subset `s` of the legs, each leg being a black (`φ^-`-type) or a white (`φ^+`-type) linear
form with coefficient vector `x_l`, the diagonal Gaussian functional of the wedge of the forms of
the legs in `s` vanishes unless `s` has as many black as white legs, and then has modulus at most
`∏_{l ∈ s} (Σ_a |g_a| |x_l(a)|²)^{1/2}` (Hadamard's inequality for the Gram determinant,
`gramHadamardNode`; Gawedzki--Kupiainen 1985, Lesniewski 1987, Feldman--Knoerrer--Trubowitz),
without any combinatorial factor. -/

@[expose] public section

open scoped BigOperators
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- **Hadamard's inequality for the Gram determinant in coefficient form** (PROVEN). -/
theorem norm_det_gram_le {m p : ℕ} (g : Fin m → ℂ) (x y : Fin p → Fin m → ℂ) :
    ‖(Matrix.of fun s t : Fin p => ∑ a, x s a * g a * y t a).det‖ ≤
      (∏ s, Real.sqrt (∑ a, ‖g a‖ * ‖x s a‖ ^ 2)) *
        ∏ t, Real.sqrt (∑ a, ‖g a‖ * ‖y t a‖ ^ 2) := by
  classical
  let J : Fin p → Gen m := fun s => ∑ a, x s a • (Pi.single (phiIdx a false) (1 : ℂ) : Gen m)
  let J' : Fin p → Gen m := fun t => ∑ a, y t a • (Pi.single (phiIdx a true) (1 : ℂ) : Gen m)
  have hJ : ∀ s i, J s (phiIdx i false) = x s i := by
    intro s i
    simp [J, Finset.sum_apply, Pi.single_apply, phiIdx_inj]
  have hJ' : ∀ t i, J' t (phiIdx i true) = y t i := by
    intro t i
    simp [J', Finset.sum_apply, Pi.single_apply, phiIdx_inj]
  have h := norm_det_stagedCovPair_le g J J'
  have hM : (Matrix.of fun l k : Fin p => stagedCovPair g (J l) (J' k)) =
      Matrix.of fun s t : Fin p => ∑ a, x s a * g a * y t a := by
    funext s t
    simp only [Matrix.of_apply, stagedCovPair, hJ, hJ']
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hM] at h
  simpa only [hJ, hJ'] using h

/-- **The Gaussian functional of a black wedge times a white wedge** (PROVEN): zero unless the
numbers of black and white forms agree, and then at most the product of the weighted norms. -/
theorem norm_gaussian_linearWord_le {n r q : ℕ} (g : Fin n → ℂ)
    (x : Fin r → Fin n → ℂ) (y : Fin q → Fin n → ℂ) :
    ‖gaussianCovarianceFunctional (Matrix.diagonal g)
      (ExteriorAlgebra.ιMulti ℂ r (fun s => ∑ a, x s a • blackVector a) *
        ExteriorAlgebra.ιMulti ℂ q (fun t => ∑ a, y t a • whiteVector a))‖ ≤
      if r = q then
        (∏ s, Real.sqrt (∑ a, ‖g a‖ * ‖x s a‖ ^ 2)) * ∏ t, Real.sqrt (∑ a, ‖g a‖ * ‖y t a‖ ^ 2)
      else 0 := by
  by_cases hrq : r = q
  · subst hrq
    rw [if_pos rfl, gaussianCovarianceFunctional_linearWord, norm_mul]
    have hp : ‖pairNormalization r‖ = 1 := by
      simp [pairNormalization, norm_pow]
    rw [hp, one_mul]
    exact norm_det_gram_le g x y
  · rw [if_neg hrq, gaussianCovarianceFunctional_linearWord_unbalanced g x y hrq, norm_zero]

theorem prod_orderEmbOfFin_eq {α : Type*} [LinearOrder α] (t : Finset α) (F : α → ℝ) :
    ∏ k : Fin t.card, F (t.orderEmbOfFin rfl k) = ∏ k ∈ t, F k := by
  classical
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ t rfl]
  rw [Finset.prod_image (fun a _ b _ h => (t.orderEmbOfFin rfl).injective h)]

/-- **The Wick weight of a wedge of black and white forms** (PROVEN): the diagonal Gaussian
functional of the wedge of the forms of the legs in `s` (in increasing order; leg `l` is black if
`κ l`, white otherwise, with coefficient vector `x_l`) is zero unless the numbers of black and white
legs of `s` agree, and then has modulus at most `∏_{l ∈ s} (Σ_a |g_a| |x_l(a)|²)^{1/2}`. -/
theorem norm_gaussian_linearWedge_le {m f : ℕ} (g : Fin m → ℂ) (s : Finset (Fin f))
    (κ : Fin f → Bool) (x : Fin f → Fin m → ℂ) :
    ‖gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.ιMulti ℂ s.card (fun k =>
          if κ (s.orderEmbOfFin rfl k) = true then
            ∑ a, x (s.orderEmbOfFin rfl k) a • blackVector a
          else ∑ a, x (s.orderEmbOfFin rfl k) a • whiteVector a))‖ ≤
      if 2 * (Finset.univ.filter
          (fun k : Fin s.card => κ (s.orderEmbOfFin rfl k) = true)).card = s.card then
        ∏ k : Fin s.card, Real.sqrt (∑ a, ‖g a‖ * ‖x (s.orderEmbOfFin rfl k) a‖ ^ 2)
      else 0 := by
  classical
  set e := s.orderEmbOfFin (rfl : s.card = s.card) with he
  set t : Finset (Fin s.card) := Finset.univ.filter (fun k => κ (e k) = true) with ht
  set v : Fin s.card → GeneratorSpace m := fun k =>
    if κ (e k) = true then ∑ a, x (e k) a • blackVector a
    else ∑ a, x (e k) a • whiteVector a with hv
  obtain ⟨ε, hε⟩ := exists_sign_ιMulti_piecewise (R := ℂ) (M := GeneratorSpace m) s.card t
  have h0 := hε v v
  rw [Finset.piecewise_same] at h0
  change ‖gaussianCovarianceFunctional (Matrix.diagonal g) (ExteriorAlgebra.ιMulti ℂ s.card v)‖ ≤ _
  rw [h0, Units.smul_def, map_zsmul]
  have hsign : ‖((ε : ℤ) • (gaussianCovarianceFunctional (Matrix.diagonal g)
      (ExteriorAlgebra.ιMulti ℂ t.card (fun k => v (t.orderEmbOfFin rfl k)) *
        ExteriorAlgebra.ιMulti ℂ tᶜ.card (fun k => v (tᶜ.orderEmbOfFin rfl k)))))‖ =
      ‖gaussianCovarianceFunctional (Matrix.diagonal g)
        (ExteriorAlgebra.ιMulti ℂ t.card (fun k => v (t.orderEmbOfFin rfl k)) *
          ExteriorAlgebra.ιMulti ℂ tᶜ.card (fun k => v (tᶜ.orderEmbOfFin rfl k)))‖ := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  rw [hsign]
  have hA : (fun k => v (t.orderEmbOfFin rfl k)) =
      fun k => ∑ a, x (e (t.orderEmbOfFin rfl k)) a • blackVector a := by
    funext k
    have hk : κ (e (t.orderEmbOfFin rfl k)) = true :=
      (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem t rfl k)).2
    simp only [hv, hk, if_true]
  have hB : (fun k => v (tᶜ.orderEmbOfFin rfl k)) =
      fun k => ∑ a, x (e (tᶜ.orderEmbOfFin rfl k)) a • whiteVector a := by
    funext k
    have hk : ¬ κ (e (tᶜ.orderEmbOfFin rfl k)) = true := by
      have h3 := Finset.mem_compl.1 (Finset.orderEmbOfFin_mem tᶜ rfl k)
      exact fun h => h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    simp [hv, hk]
  rw [hA, hB]
  refine (norm_gaussian_linearWord_le g (fun k a => x (e (t.orderEmbOfFin rfl k)) a)
    (fun k a => x (e (tᶜ.orderEmbOfFin rfl k)) a)).trans ?_
  have hcard : t.card + tᶜ.card = s.card := by
    have := Finset.card_add_card_compl t
    simpa using this
  by_cases h2 : 2 * t.card = s.card
  · have hq : t.card = tᶜ.card := by omega
    rw [if_pos hq, if_pos h2]
    refine le_of_eq ?_
    rw [prod_orderEmbOfFin_eq t (fun k => Real.sqrt (∑ a, ‖g a‖ * ‖x (e k) a‖ ^ 2)),
      prod_orderEmbOfFin_eq tᶜ (fun k => Real.sqrt (∑ a, ‖g a‖ * ‖x (e k) a‖ ^ 2)),
      Finset.prod_mul_prod_compl t (fun k => Real.sqrt (∑ a, ‖g a‖ * ‖x (e k) a‖ ^ 2))]
  · have hq : ¬ t.card = tᶜ.card := by omega
    rw [if_neg hq, if_neg h2]

/-- The integrated part of a shifted vector (PROVEN): `xiGen (shiftGen J)` is the black/white
form with the `φ^-`, `φ^+` coordinates of `J` as coefficients. -/
theorem xiGen_shiftGen_eq {m : ℕ} (J : Gen m) :
    xiGen (shiftGen J) =
      ∑ a : Fin m, (J (phiIdx a false) • blackVector a + J (phiIdx a true) • whiteVector a) := by
  classical
  have hlin : xiGen.comp shiftGen =
      ∑ a : Fin m, ((LinearMap.proj (phiIdx a false) : Gen m →ₗ[ℂ] ℂ).smulRight (blackVector a) +
        (LinearMap.proj (phiIdx a true) : Gen m →ₗ[ℂ] ℂ).smulRight (whiteVector a)) := by
    refine (Pi.basisFun ℂ (Fin (4 * m))).ext fun i => ?_
    rw [← single_eq_basisFun]
    by_cases hi : i.val < 2 * m
    · obtain ⟨a, p, rfl⟩ : ∃ (a : Fin m) (p : Bool), phiIdx a p = i := by
        refine ⟨⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1), ?_⟩
        apply Fin.ext
        unfold phiIdx
        by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega
      rw [LinearMap.comp_apply, GMT20Parameters.shiftGen_phiIdx, map_add, xiGen_single, xiGen_single,
        xiPart_of_lt hi]
      cases p
      · rw [xiPart_xiIdx_false]
        simp [LinearMap.sum_apply, phiIdx_inj, Pi.single_apply]
      · rw [xiPart_xiIdx_true]
        simp [LinearMap.sum_apply, phiIdx_inj, Pi.single_apply]
    · rw [LinearMap.comp_apply, single_eq_basisFun, shiftGen, Module.Basis.constr_basis, dif_neg hi,
        map_zero, ← single_eq_basisFun]
      symm
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hlt : ∀ (a : Fin m) (p : Bool), (phiIdx a p).val < 2 * m := fun a p => by
        have := a.isLt; simp only [phiIdx]; split_ifs <;> omega
      have h1 : (phiIdx a false) ≠ i := fun h => hi (h ▸ hlt a false)
      have h2 : (phiIdx a true) ≠ i := fun h => hi (h ▸ hlt a true)
      simp [Pi.single_apply, h1.symm, h2.symm]
  have := LinearMap.congr_fun hlin J
  simpa [LinearMap.sum_apply] using this

/-- A jet of colour `β` has only the components `φ^{∓}` selected by the sign `β.2` (PROVEN). -/
theorem stagedJet_phiIdx_eq_zero (w : Window) (β : Bool × Bool) (dirs : List (ℝ × ℝ))
    (x : ℝ × ℝ) (i : Fin (irDim (packet7InitialRadius w.D) w.L)) (p : Bool) (hp : p ≠ !β.2) :
    stagedJet w β dirs x (phiIdx i p) = 0 := by
  classical
  simp only [stagedJet, Packet7R1.nativeOrdinaryOccurrenceJet, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun j' _ => ?_
  rw [Pi.single_eq_of_ne ?_, mul_zero, mul_zero]
  intro h
  rw [phiIdx_inj] at h
  exact hp h.2

/-- The integrated part of a jet is a black form for `β.2 = true` and a white form otherwise
(PROVEN). -/
theorem xiGen_shiftGen_stagedJet (w : Window) (β : Bool × Bool) (dirs : List (ℝ × ℝ))
    (x : ℝ × ℝ) :
    xiGen (shiftGen (stagedJet w β dirs x)) =
      if β.2 = true then
        ∑ a, stagedJet w β dirs x (phiIdx a (!β.2)) • blackVector a
      else ∑ a, stagedJet w β dirs x (phiIdx a (!β.2)) • whiteVector a := by
  rw [xiGen_shiftGen_eq]
  cases hb : β.2
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [stagedJet_phiIdx_eq_zero w β dirs x a false (by simp [hb]), zero_smul, zero_add]
  · simp only [↓reduceIte, Bool.not_true]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [stagedJet_phiIdx_eq_zero w β dirs x a true (by simp [hb]), zero_smul, add_zero]

/-- **The Wick weight of a set of jet legs** (PROVEN, premise `‖z‖ ≤ 1/2`): the Gaussian
functional of the wedge of the integrated parts of the jets of the legs in `s` vanishes unless `s`
has as many `φ^-`-type as `φ^+`-type legs, and then has modulus at most
`(A s)^{|s|/2} ∏_{l ∈ s} (2s)^{|dirs_l|}`, `s = 2^{-j}`, `A = 768/π²`, uniformly in the window,
`j`, the positions and `|s|`. -/
theorem norm_theta_stagedJets_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) {f : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (ℝ × ℝ))
    (hd : ∀ l, ∀ v ∈ dirs l, v = (1, 0) ∨ v = (0, 1)) (y : Fin f → ℝ × ℝ)
    (s : Finset (Fin f)) :
    ‖gaussianCovarianceFunctional (Matrix.diagonal (stagedShellCov w j z))
        (ExteriorAlgebra.ιMulti ℂ s.card (fun k => xiGen (shiftGen
          (stagedJet w (β (s.orderEmbOfFin rfl k)) (dirs (s.orderEmbOfFin rfl k))
            (y (s.orderEmbOfFin rfl k))))))‖ ≤
      if 2 * (Finset.univ.filter
          (fun k : Fin s.card => (β (s.orderEmbOfFin rfl k)).2 = true)).card = s.card then
        (stagedCovConst * stagedScale j) ^ (s.card / 2) *
          ∏ k : Fin s.card, (2 * stagedScale j) ^ (dirs (s.orderEmbOfFin rfl k)).length
      else 0 := by
  classical
  have hA := stagedCovConst_pos
  have hs0 := stagedScale_pos j
  have key := norm_gaussian_linearWedge_le (stagedShellCov w j z) s (fun l => (β l).2)
    (fun l a => stagedJet w (β l) (dirs l) (y l) (phiIdx a (!(β l).2)))
  have hrew : (fun k => xiGen (shiftGen (stagedJet w (β (s.orderEmbOfFin rfl k))
      (dirs (s.orderEmbOfFin rfl k)) (y (s.orderEmbOfFin rfl k))))) = fun k =>
      if (β (s.orderEmbOfFin rfl k)).2 = true then
        ∑ a, stagedJet w (β (s.orderEmbOfFin rfl k)) (dirs (s.orderEmbOfFin rfl k))
          (y (s.orderEmbOfFin rfl k)) (phiIdx a (!(β (s.orderEmbOfFin rfl k)).2)) • blackVector a
      else ∑ a, stagedJet w (β (s.orderEmbOfFin rfl k)) (dirs (s.orderEmbOfFin rfl k))
          (y (s.orderEmbOfFin rfl k)) (phiIdx a (!(β (s.orderEmbOfFin rfl k)).2)) • whiteVector a := by
    funext k
    exact xiGen_shiftGen_stagedJet w _ _ _
  rw [hrew]
  refine key.trans ?_
  by_cases hbal : 2 * (Finset.univ.filter
      (fun k : Fin s.card => (β (s.orderEmbOfFin rfl k)).2 = true)).card = s.card
  · rw [if_pos hbal, if_pos hbal]
    have hsq : ∀ k : Fin s.card, Real.sqrt (∑ a, ‖stagedShellCov w j z a‖ *
        ‖stagedJet w (β (s.orderEmbOfFin rfl k)) (dirs (s.orderEmbOfFin rfl k))
          (y (s.orderEmbOfFin rfl k)) (phiIdx a (!(β (s.orderEmbOfFin rfl k)).2))‖ ^ 2) ≤
        Real.sqrt (stagedCovConst * stagedScale j) *
          (2 * stagedScale j) ^ (dirs (s.orderEmbOfFin rfl k)).length := by
      intro k
      have h := stagedJet_normSq_le w j hz (β (s.orderEmbOfFin rfl k))
        (dirs (s.orderEmbOfFin rfl k)) (hd _) (y (s.orderEmbOfFin rfl k))
        (!(β (s.orderEmbOfFin rfl k)).2)
      calc _ ≤ Real.sqrt (stagedCovConst * stagedScale j *
            (2 * stagedScale j) ^ (2 * (dirs (s.orderEmbOfFin rfl k)).length)) :=
            Real.sqrt_le_sqrt h
        _ = _ := by
            rw [Real.sqrt_mul (by positivity), pow_mul', Real.sqrt_sq (by positivity)]
    calc _ ≤ ∏ k : Fin s.card, (Real.sqrt (stagedCovConst * stagedScale j) *
          (2 * stagedScale j) ^ (dirs (s.orderEmbOfFin rfl k)).length) :=
          Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun k _ => hsq k
      _ = (stagedCovConst * stagedScale j) ^ (s.card / 2) *
          ∏ k : Fin s.card, (2 * stagedScale j) ^ (dirs (s.orderEmbOfFin rfl k)).length := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1
          have hc : s.card = 2 * (s.card / 2) := by omega
          conv_lhs => rw [hc, pow_mul]
          rw [Real.sq_sqrt (by positivity)]
  · rw [if_neg hbal, if_neg hbal]

/-- The constant `A` to be fed to `Packet9StagedWordContraction`: `16 · 768/π² = 12288/π²`.  The
factor `16 = 2^4` absorbs the at most two coordinate derivatives on each of the two contracted legs
of a pair (`(2 s)^d ≤ 2^d s^d`, `d ≤ 4p`); then `H_0 = 20 √A ≈ 706`. -/
noncomputable def stagedWordConst : ℝ := 16 * stagedCovConst

theorem stagedWordConst_pos : 0 < stagedWordConst := by
  unfold stagedWordConst; have := stagedCovConst_pos; positivity

/-- **The mass ratio of one contraction** (PROVEN, real arithmetic): contracting the `2p` legs of
a set `B` of a term with `2n` legs and `b` derivatives, `d_B ≤ b` of them on the legs of `B`,
`d_B ≤ 4p`, leaves `2(n-p)` legs; with the Wick weight `(A s)^p (2 s)^{d_B}` of
`norm_theta_stagedJets_le`, the scale halving and the field division `(1+z)⁻¹`,
`‖z‖ ≤ 1/201`, the cost is at most `(201/400)^{n-p} (16 A/H²)^p` times the cost of the original
term, for every `n`, `p`, `d_B`. -/
theorem stagedContraction_real {H s A : ℝ} (hH : 0 < H) (hs : 0 < s) (hA : 0 ≤ A) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 201) (n p b dB : ℕ) (hpn : p ≤ n) (hdB : dB ≤ b) (hdB4 : dB ≤ 4 * p) :
    ‖((1 + z)⁻¹) ^ (n - p)‖ *
        ((H * Real.sqrt (s / 2)) ^ (2 * (n - p)) * (s / 2) ^ (b - dB)) *
        ((A * s) ^ p * (2 * s) ^ dB) ≤
      (201 / 400) ^ (n - p) * (16 * A / H ^ 2) ^ p *
        ((H * Real.sqrt s) ^ (2 * n) * s ^ b) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hpn
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hdB
  simp only [Nat.add_sub_cancel]
  have hsq : (H * Real.sqrt s) ^ 2 = H ^ 2 * s := by
    rw [mul_pow, Real.sq_sqrt hs.le]
  have hsq2 : (H * Real.sqrt (s / 2)) ^ 2 = H ^ 2 * s * 2⁻¹ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h1 : (200 / 201 : ℝ) ≤ ‖1 + z‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-z)
    simp only [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h2 : ‖(1 + z)⁻¹‖ * 2⁻¹ ≤ 201 / 400 := by
    rw [norm_inv]
    have : ‖1 + z‖⁻¹ ≤ 201 / 200 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hm0 : 0 ≤ ‖(1 + z)⁻¹‖ * 2⁻¹ := by positivity
  set X : ℝ := H ^ 2 * s with hX
  have hX0 : 0 ≤ X := by positivity
  set M : ℝ := X ^ q * s ^ e * s ^ dB * (A ^ p * s ^ p) with hM
  have hL : ‖((1 + z)⁻¹) ^ q‖ *
        ((H * Real.sqrt (s / 2)) ^ (2 * q) * (s / 2) ^ e) * ((A * s) ^ p * (2 * s) ^ dB) =
      ((‖(1 + z)⁻¹‖ * 2⁻¹) ^ q * 2⁻¹ ^ e * 2 ^ dB) * M := by
    rw [pow_mul, hsq2, norm_pow, hM, div_eq_mul_inv s 2, mul_pow, mul_pow, mul_pow, mul_pow,
      mul_pow]
    ring
  have hR : (201 / 400 : ℝ) ^ q * (16 * A / H ^ 2) ^ p *
        ((H * Real.sqrt s) ^ (2 * (q + p)) * s ^ (e + dB)) = (201 / 400) ^ q * 16 ^ p * M := by
    have e5 : (H * Real.sqrt s) ^ (2 * (q + p)) = X ^ q * X ^ p := by
      rw [pow_mul, hsq, pow_add]
    rw [e5, pow_add s e dB, hM]
    have hH2 : H ^ 2 ≠ 0 := by positivity
    have : (16 * A / H ^ 2) ^ p * X ^ p = 16 ^ p * (A ^ p * s ^ p) := by
      rw [← mul_pow, ← mul_pow, ← mul_pow, hX]; congr 1; field_simp
    calc _ = (201 / 400 : ℝ) ^ q * ((16 * A / H ^ 2) ^ p * X ^ p) * (X ^ q * (s ^ e * s ^ dB)) := by
          ring
      _ = _ := by rw [this]; ring
  have hc : ((‖(1 + z)⁻¹‖ * 2⁻¹) ^ q * 2⁻¹ ^ e * 2 ^ dB) ≤ (201 / 400) ^ q * 16 ^ p := by
    have a1 : (‖(1 + z)⁻¹‖ * 2⁻¹) ^ q ≤ (201 / 400) ^ q := pow_le_pow_left₀ hm0 h2 q
    have a2 : ((2 : ℝ)⁻¹) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have a3 : (2 : ℝ) ^ dB ≤ 16 ^ p := by
      calc (2 : ℝ) ^ dB ≤ 2 ^ (4 * p) := pow_le_pow_right₀ (by norm_num) hdB4
        _ = 16 ^ p := by rw [pow_mul]; norm_num
    calc (‖(1 + z)⁻¹‖ * 2⁻¹) ^ q * 2⁻¹ ^ e * 2 ^ dB ≤ (201 / 400) ^ q * 1 * 16 ^ p :=
          mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a3 (by positivity)
            (by positivity)
      _ = (201 / 400) ^ q * 16 ^ p := by ring
  have hM0 : 0 ≤ M := by positivity
  rw [hL, hR]
  exact mul_le_mul_of_nonneg_right hc hM0

/-- The jet of a leg is continuous in the position (PROVEN; the finite sum of exponentials of
real-linear phases). -/
theorem continuous_stagedJet (w : Window) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) :
    Continuous (stagedJet w β dirs) := by
  classical
  unfold stagedJet Packet7R1.nativeOrdinaryOccurrenceJet
  refine continuous_finsetSum _ fun p _ => ?_
  have hphase : ∀ v : ℝ × ℝ, Continuous (fun x : ℝ × ℝ =>
      referenceDensityTorusRawFourierPhase (stagedTorus w) p.1.val (if β.2 then x else -x)) := by
    intro v
    unfold referenceDensityTorusRawFourierPhase
    cases β.2 <;> simp <;> fun_prop
  by_cases hp : decide (p.2 = 1) = β.1
  · simp only [hp, ite_true]
    exact ((continuous_const.mul (Complex.continuous_exp.comp (hphase 0))).mul
      continuous_const).smul continuous_const
  · simp only [hp, ite_false, zero_smul]
    exact continuous_const

/-- **The Wick weight of a set of legs is a measurable function of the positions** (PROVEN): it is
the composition of the continuous jets with a multilinear form on a finite-dimensional space. -/
theorem measurable_theta (w : Window) (j : ℕ) (z : ℂ) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (s : Finset (Fin f)) :
    Measurable (fun y : Fin f → ℝ × ℝ =>
      gaussianCovarianceFunctional (Matrix.diagonal (stagedShellCov w j z))
        (ExteriorAlgebra.ιMulti ℂ s.card (fun k => xiGen (shiftGen
          (stagedJet w (β (s.orderEmbOfFin rfl k)) (dirs (s.orderEmbOfFin rfl k))
            (y (s.orderEmbOfFin rfl k))))))) := by
  classical
  let Ψ : MultilinearMap ℂ (fun _ : Fin s.card => GeneratorSpace (irDim (packet7InitialRadius w.D) w.L)) ℂ :=
    ((gaussianCovarianceFunctional (Matrix.diagonal (stagedShellCov w j z))).compAlternatingMap
      (ExteriorAlgebra.ιMulti ℂ s.card)).toMultilinearMap
  have hΨ : Continuous Ψ := by
    have hexp : ∀ v : Fin s.card → GeneratorSpace (irDim (packet7InitialRadius w.D) w.L),
        Ψ v = ∑ b : Fin s.card → Fin (2 * irDim (packet7InitialRadius w.D) w.L),
          (∏ k, v k (b k)) * Ψ (fun k => Pi.single (b k) (1 : ℂ)) := by
      intro v
      have h := Ψ.map_sum (fun (k : Fin s.card) (i : Fin (2 * irDim (packet7InitialRadius w.D) w.L)) =>
        v k i • (Pi.single i (1 : ℂ) : GeneratorSpace (irDim (packet7InitialRadius w.D) w.L)))
      have hv : (fun k => ∑ i, v k i • (Pi.single i (1 : ℂ) :
          GeneratorSpace (irDim (packet7InitialRadius w.D) w.L))) = v := by
        funext k i
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv] at h
      rw [h]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Ψ.map_smul_univ, smul_eq_mul]
    have : (Ψ : (Fin s.card → GeneratorSpace (irDim (packet7InitialRadius w.D) w.L)) → ℂ) =
        fun v => ∑ b : Fin s.card → Fin (2 * irDim (packet7InitialRadius w.D) w.L),
          (∏ k, v k (b k)) * Ψ (fun k => Pi.single (b k) (1 : ℂ)) := funext hexp
    rw [this]
    refine continuous_finset_sum _ fun b _ => ?_
    refine Continuous.mul ?_ continuous_const
    exact continuous_finset_prod _ fun k _ => (continuous_apply (b k)).comp (continuous_apply k)
  have hxi : Continuous (xiGen.comp shiftGen :
      Gen (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ]
        GeneratorSpace (irDim (packet7InitialRadius w.D) w.L)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hc : Continuous (fun y : Fin f → ℝ × ℝ => fun k : Fin s.card =>
      (xiGen.comp shiftGen) (stagedJet w (β (s.orderEmbOfFin rfl k)) (dirs (s.orderEmbOfFin rfl k))
        (y (s.orderEmbOfFin rfl k)))) := by
    refine continuous_pi fun k => hxi.comp ((continuous_stagedJet w _ _).comp ?_)
    exact continuous_apply _
  exact (hΨ.comp hc).measurable

/-- A jet of a leg is supported on the `φ`-block (PROVEN). -/
theorem stagedJet_eq_zero_of_not_phi (w : Window) (β : Bool × Bool) (dirs : List (ℝ × ℝ))
    (x : ℝ × ℝ) (i : Fin (4 * irDim (packet7InitialRadius w.D) w.L)) (hi : ¬ InPhiBlock i) :
    stagedJet w β dirs x i = 0 := by
  classical
  simp only [stagedJet, Packet7R1.nativeOrdinaryOccurrenceJet, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_eq_zero fun j' _ => ?_
  have hlt : (phiIdx (irEquiv (packet7InitialRadius w.D) w.L j') (!β.2)).val <
      2 * irDim (packet7InitialRadius w.D) w.L := by
    have := (irEquiv (packet7InitialRadius w.D) w.L j').isLt
    simp only [phiIdx]; split_ifs <;> omega
  rw [Pi.single_eq_of_ne ?_, mul_zero, mul_zero]
  intro h
  exact hi (h ▸ hlt)

/-- **The free step on a wedge of jets** (PROVEN): for every window, stage, scalar ratio `z`,
colours `β` and derivative directions `dirs` of `f` legs there are signs `ε_s ∈ {±1}`, depending
on the subset `s` of the legs only, such that for every tuple `y` of positions
`F_j(J_1(y_1) ∧ ⋯ ∧ J_f(y_f))`, `F_j = partialWick C_j ∘ substitute`, is the sum over `s` of `ε_s`
times the Wick weight `Θ_s(y)` (bounded by `norm_theta_stagedJets_le`, measurable by
`measurable_theta`) times the wedge of the jets of the legs in the complement of `s`. -/
theorem partialWick_substitute_stagedJets (w : Window) (j : ℕ) (z : ℂ) {f : ℕ}
    (β : Fin f → Bool × Bool) (dirs : Fin f → List (ℝ × ℝ)) :
    ∃ ε : Finset (Fin f) → ℤˣ, ε ∅ = 1 ∧ ∀ y : Fin f → ℝ × ℝ,
      partialWick (stagedShellCov w j z) (substitute (ExteriorAlgebra.ιMulti ℂ f
          (fun l => stagedJet w (β l) (dirs l) (y l)))) =
        ∑ s : Finset (Fin f), ε s •
          (gaussianCovarianceFunctional (Matrix.diagonal (stagedShellCov w j z))
            (ExteriorAlgebra.ιMulti ℂ s.card (fun k => xiGen (shiftGen
              (stagedJet w (β (s.orderEmbOfFin rfl k)) (dirs (s.orderEmbOfFin rfl k))
                (y (s.orderEmbOfFin rfl k))))))) •
            ExteriorAlgebra.ιMulti ℂ sᶜ.card (fun k =>
              stagedJet w (β (sᶜ.orderEmbOfFin rfl k)) (dirs (sᶜ.orderEmbOfFin rfl k))
                (y (sᶜ.orderEmbOfFin rfl k))) := by
  obtain ⟨ε, h0, hε⟩ := partialWick_substitute_ιMulti (stagedShellCov w j z) f
  exact ⟨ε, h0, fun y => hε _ fun l i hi => stagedJet_eq_zero_of_not_phi w _ _ _ i hi⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
