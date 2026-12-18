-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorFourierDefect

/-! # Corner readout of the actual retained Taylor word

The Fourier normalization cancels the probe normalization before the
remaining volume factor and Taylor gain are passed to the rooted
finite-size sum. This is the readout.
-/

public section

open TiltedIsing.Impl.Grassmann

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster

private theorem phiIdx'_eq_iff {m : ℕ} (a b : Fin m) (p q : Bool) :
    phiIdx' a p = phiIdx' b q ↔ a = b ∧ p = q := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    have hfin : a.val = b.val := by
      cases p <;> cases q <;> simp [phiIdx'] at he <;> omega
    have hab := Fin.ext hfin
    subst b
    exact ⟨rfl, by cases p <;> cases q <;> simp_all [phiIdx']⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem taylor_readout_entry (c0 L : ℝ) (N : ℕ)
    (s : TaylorJetSite N) (p q : Bool) (b : Fin (irDim c0 L)) :
    extSiteMap (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (if p then whiteVector (taylorJetEquiv N s) else blackVector (taylorJetEquiv N s))
      (phiIdx' b q) =
      if p = q then taylorJetProbe c0 L N p (taylorJetEquiv N s) b else 0 := by
  classical
  let B := taylorJetProbe c0 L N false
  let W := taylorJetProbe c0 L N true
  let a := taylorJetEquiv N s
  have he (f : Fin (irDim c0 L) → ℂ) (u : Bool) :
      (∑ i, f i • phiGen (Pi.single (phiIdx i u) 1 : Gen (irDim c0 L))) (phiIdx' b q) =
        if u = q then f b else 0 := by
    have hgen (i : Fin (irDim c0 L)) :
        phiGen (Pi.single (phiIdx i u) 1 : Gen (irDim c0 L)) =
          Pi.single (phiIdx' i u) 1 := by
      rw [phiGen_single, ← phiEmb_phiIdx', phiPart]
      simp [phiEmb_val, (phiIdx' i u).isLt]
    simp only [hgen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      phiIdx'_eq_iff]
    rw [Finset.sum_eq_single b]
    · by_cases h : u = q
      · subst q; simp
      · simp [h, Ne.symm h]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  cases p
  · simpa only [Bool.false_eq_true, ite_false, extSiteMap_black, B, W, a] using he (B a) false
  · simpa only [ite_true, extSiteMap_white, B, W, a] using he (W a) true

/-- At retained corner modes, the volume-normalized coefficient of the
actual jet word keeps the product of the scale-normalized derivative
factors. This applies to both the quadratic and quartic readout. -/
theorem norm_weighted_taylorCornerReadout_word_le_of_gain (c0 : ℝ) {L : ℝ} (hL : 0 < L)
    (N k : ℕ) (hsize : 2 * Real.pi * (2 : ℝ)^k ≤ L)
    (U : Finset (Fin (2 * irDim c0 L)))
    (s : Fin U.card → TaylorJetSite N) (p q : Fin U.card → Bool)
    (mode : Fin U.card → Fin (irDim c0 L))
    (hmode : ∀ j, U.orderEmbOfFin rfl j = phiIdx' (mode j) (q j))
    (hc : ∀ j, ((irEquiv c0 L).symm (mode j)).1.1 ∈
      ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)))
    (gain : ℕ) (hg : gain ≤ ∑ i, taylorJetDegree (s i).2) :
    ‖((L : ℂ)^2)^U.card / (L : ℂ)^2 *
      (basis _).coord (U.map (phiEmb _))
        (taylorJetReadout c0 L N
          ((List.ofFn fun i => taylorJetGenerator N (p i) (s i)).prod))‖ ≤
      (L^2)⁻¹ * (U.card.factorial : ℝ) *
        ((((2 : ℝ)^k)⁻¹)^(∑ i, taylorJetDegree (s i).2) * (2 * Real.pi * 2^k / L)^gain) := by
  classical
  let E := extSiteMap (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
  let w (i : Fin U.card) : GeneratorSpace (taylorJetDim N) :=
    if p i then whiteVector (taylorJetEquiv N (s i)) else blackVector (taylorJetEquiv N (s i))
  have hw : (List.ofFn fun i => taylorJetGenerator N (p i) (s i)).prod =
      ExteriorAlgebra.ιMulti ℂ U.card w := by
    rw [ExteriorAlgebra.ιMulti_apply]
    rfl
  rw [hw, taylorJetReadout, AlgHom.comp_apply, coord_phiEmbed,
    ExteriorAlgebra.map_apply_ιMulti, coord_retainedWord_eq_probeDet]
  let J : Matrix (Fin U.card) (Fin U.card) ℂ := Matrix.of fun i j =>
    if p i = q j then taylorJetProbe c0 L N (p i) (taylorJetEquiv N (s i)) (mode j) else 0
  have hJ : (Matrix.of fun i j => (E ∘ w) i (U.orderEmbOfFin rfl j)) = J := by
    ext i j
    simp only [J, Matrix.of_apply, hmode]
    exact taylor_readout_entry c0 L N (s i) (p i) (q j) (mode j)
  change ‖_ * (Matrix.of fun i j => (E ∘ w) i (U.orderEmbOfFin rfl j)).det‖ ≤ _
  rw [hJ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL.le]
  have hdet := norm_taylorCornerProbe_det_le_of_gain c0 hL N k hsize s p q mode hc gain hg
  refine (mul_le_mul_of_nonneg_left hdet (by positivity)).trans_eq ?_
  have hsq : L ^ 2 ≠ 0 := pow_ne_zero _ hL.ne'
  have hcanc : (L^2)^U.card * ((L^2)⁻¹)^U.card = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hsq, one_pow]
  calc
    _ = ((L^2)^U.card * ((L^2)⁻¹)^U.card) * ((L^2)⁻¹ * (U.card.factorial : ℝ) *
        ((((2 : ℝ)^k)⁻¹)^(∑ i, taylorJetDegree (s i).2) * (2 * Real.pi * 2^k / L)^gain)) := by
      rw [div_eq_mul_inv]
      ring
    _ = _ := by rw [hcanc, one_mul]

end TiltedIsing.Impl.Reference.GMT20Parameters
