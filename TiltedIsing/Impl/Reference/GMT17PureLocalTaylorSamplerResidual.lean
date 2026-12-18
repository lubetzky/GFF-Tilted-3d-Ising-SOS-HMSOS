-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerMass

/-! # Centered local error of the irrelevant representative

The degree-two Taylor reserve absorbs the factor of (L) in the
centered difference, and the degree-four reserve supplies one inverse
rescaled period. This bounds the exact finite local readout, GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

private theorem finiteLocalValues_grad_le_of_corners (c0 : ℝ) {L : ℝ}
    (hL : 0 < L) (V : Alg (irDim c0 L)) (w : ℤˣ) {B : ℝ}
    (h : ∀ n ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)),
      ‖twoPointKernel c0 L V n w‖ ≤ B) :
    ‖(finiteLocalValues c0 L V).nu w‖ ≤ B ∧
      ‖(finiteLocalValues c0 L V).grad w‖ ≤ L / Real.pi * B := by
  let a := twoPointKernel c0 L V (0, 0) w
  let b := twoPointKernel c0 L V (-1, 0) w
  let c := twoPointKernel c0 L V (0, -1) w
  let d := twoPointKernel c0 L V (-1, -1) w
  have ha : ‖a‖ ≤ B := h _ (by simp [a])
  have hb : ‖b‖ ≤ B := h _ (by simp [b])
  have hc : ‖c‖ ≤ B := h _ (by simp [c])
  have hd : ‖d‖ ≤ B := h _ (by simp [d])
  have hν : ‖a+b+c+d‖ ≤ 4*B := by
    linarith only [norm_add_le (a+b+c) d, norm_add_le (a+b) c, norm_add_le a b,
      ha, hb, hc, hd]
  have hgrad (x y : ℂ) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖a-x+y-d‖ ≤ 4*B := by
    linarith only [norm_sub_le (a-x+y) d, norm_add_le (a-x) y, norm_sub_le a x,
      ha, hx, hy, hd]
  change ‖(a+b+c+d) / 4‖ ≤ B ∧
    ‖(((L : ℂ)/(4*Real.pi))*(a-b+c-d), ((L : ℂ)/(4*Real.pi))*(a-c+b-d))‖ ≤ _
  constructor
  · rw [norm_div]
    norm_num
    linarith
  · rw [Prod.norm_def, max_le_iff]
    have hb' (z : ℂ) (hz : ‖z‖ ≤ 4*B) :
        ‖((L : ℂ)/(4*Real.pi))*z‖ ≤ L / Real.pi * B := by
      rw [norm_mul, norm_div, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hL.le,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 4*Real.pi)]
      exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by ring)
    exact ⟨hb' _ (hgrad b c hb hc), hb' _ (hgrad c b hc hb)⟩

/-- The irrelevant contribution is small in the engineering units of
the local polynomial. In particular the value pays its inverse
momentum scale before the uniform inverse-period estimate. -/
theorem finiteLocalValues_taylorIrrelevant_scaled_le_of_activity (c0 : ℝ)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (hsize : 2 * Real.pi * (2 : ℝ)^k ≤ L)
    {κ ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ)
    (I : Algebra (taylorJetDim N))
    (hI : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ I g ≤ ENNReal.ofReal (δ * (L/N)^2))
    (hgain : ∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
      shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) :
    let F := finiteLocalValues c0 L (taylorJetReadout c0 L N I)
    let B := 24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * δ * (2 * Real.pi * 2^k / L)
    (∀ w, (2 : ℝ)^k * ‖F.nu w‖ ≤ B) ∧ (∀ w, ‖F.grad w‖ ≤ B) ∧ ‖F.quartic‖ ≤ B := by
  classical
  intro F B
  let J := ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ))
  let V := taylorJetReadout c0 L N I
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  let s := ((2 : ℝ)^k)⁻¹
  let x := 2 * Real.pi * 2^k / L
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 := by simpa only [x, div_le_one hL] using hsize
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hB : B = 24 * D * δ * x := rfl
  have hread (U : Finset (Fin (2 * irDim c0 L))) (hU : U.Nonempty)
      (hcover : ∀ i ∈ U, ∃ m : Fin (irDim c0 L), ∃ p : Bool,
        i = phiIdx' m p ∧ ((irEquiv c0 L).symm m).1.1 ∈ J) :
      ‖((L : ℂ)^2)^U.card / (L : ℂ)^2 * (basis _).coord (U.map (phiEmb _)) V‖ ≤
        ((U.card.factorial : ℝ) * s^(2-(U.card : ℝ)/2) *
          x^(shortMemoryLocalizationGain U.card)) * D * δ := by
    choose m p hm hp using fun j : Fin U.card =>
      hcover (U.orderEmbOfFin rfl j) (U.orderEmbOfFin_mem rfl j)
    exact norm_weighted_cornerTaylorReadout_le_of_activity c0 hL hN k hsize hκ hρ hδ I hI
      U hU p m hm hp _ (fun S hS h => hS ▸ hgain S h)
  have hpair (n : ℤ × ℤ) (hnJ : n ∈ J) (w : ℤˣ) :
      ‖twoPointKernel c0 L V n w‖ ≤ 2 * s * x^2 * D * δ := by
    by_cases hn : n ∈ irModes c0 L
    · let m := irEquiv c0 L (⟨n, hn⟩, w)
      rw [twoPointKernel_eq_weighted c0 V hn, norm_neg]
      have h := hread (pairSet m) (pairSet_nonempty m) (by
        intro i hi
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨m, false, rfl, by simpa only [m, Equiv.symm_apply_apply] using hnJ⟩
        · exact ⟨m, true, rfl, by simpa only [m, Equiv.symm_apply_apply] using hnJ⟩)
      simpa only [pairSet_card, shortMemoryLocalizationGain, ite_true, Nat.factorial_two,
        Nat.cast_ofNat, show 2-(2 : ℝ)/2 = 1 by norm_num, Real.rpow_one] using h
    · simp [twoPointKernel, hn]
      positivity
  refine ⟨?_, ?_, ?_⟩
  · intro w
    refine (mul_le_mul_of_nonneg_left (finiteLocalValues_grad_le_of_corners c0 hL V w
      (fun n hn => hpair n hn w)).1 (by positivity : 0 ≤ (2 : ℝ)^k)).trans ?_
    rw [hB]
    have hscale : (2 : ℝ)^k * s = 1 := mul_inv_cancel₀ (by positivity)
    have hxx := mul_le_mul_of_nonneg_left hx1 hx
    rw [← pow_two] at hxx
    calc
      _ = 2 * x^2 * D * δ := by
        calc
          _ = ((2 : ℝ)^k*s) * (2*x^2*D*δ) := by ring
          _ = _ := by rw [hscale, one_mul]
      _ ≤ 24 * D * δ * x := by
        nlinarith only [mul_le_mul_of_nonneg_right hxx (mul_nonneg (by positivity : 0 ≤ D) hδ),
          show 0 ≤ D*δ*x by positivity]
  · intro w
    refine (finiteLocalValues_grad_le_of_corners c0 hL V w (fun n hn => hpair n hn w)).2.trans ?_
    have hscale : L / Real.pi * s * x = 2 := by
      dsimp [s, x]
      field_simp
      <;> ring
    rw [hB]
    calc
      _ = (L / Real.pi * s * x) * (2 * x * D * δ) := by ring
      _ ≤ _ := by
        rw [hscale]
        nlinarith only [show 0 ≤ D*δ*x by positivity]
  · by_cases h0 : ((0, 0) : ℤ × ℤ) ∈ irModes c0 L
    · let a := irEquiv c0 L (⟨(0, 0), h0⟩, 1)
      let b := irEquiv c0 L (⟨(0, 0), h0⟩, -1)
      have hab : a ≠ b := by
        intro hab
        have h := congrArg (fun x => (x.2 : ℤ)) ((irEquiv c0 L).injective hab)
        norm_num at h
      have ha : ((irEquiv c0 L).symm a).1.1 ∈ J := by simp [a, J]
      have hb : ((irEquiv c0 L).symm b).1.1 ∈ J := by simp [b, J]
      have h := hread (quadSet a b) (quadSet_nonempty a b) (by
        intro i hi
        simp only [quadSet, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact ⟨a, false, rfl, ha⟩
        · exact ⟨a, true, rfl, ha⟩
        · exact ⟨b, false, rfl, hb⟩
        · exact ⟨b, true, rfl, hb⟩)
      change ‖quarticKernel c0 L V‖ ≤ B
      rw [quarticKernel_eq_weighted c0 V h0, hB]
      refine h.trans_eq ?_
      norm_num [quadSet_card hab, shortMemoryLocalizationGain, Nat.factorial]
      <;> ring
    · change ‖quarticKernel c0 L V‖ ≤ B
      simp [quarticKernel, h0]
      rw [hB]
      positivity

/-- An irrelevant site polynomial with bounded rooted activity
contributes at most a constant times (2^k/L) to every local readout,
including the unscaled centered gradient. -/
theorem finiteLocalValues_taylorIrrelevant_le_of_activity (c0 : ℝ)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (hsize : 2 * Real.pi * (2 : ℝ)^k ≤ L)
    {κ ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ)
    (I : Algebra (taylorJetDim N))
    (hI : ∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ I g ≤ ENNReal.ofReal (δ * (L/N)^2))
    (hgain : ∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
      shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) :
    let F := finiteLocalValues c0 L (taylorJetReadout c0 L N I)
    let B := 24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * δ * (2 * Real.pi * 2^k / L)
    (∀ w, ‖F.nu w‖ ≤ B) ∧ (∀ w, ‖F.grad w‖ ≤ B) ∧ ‖F.quartic‖ ≤ B := by
  intro F B
  obtain ⟨hval,hgrad,hquartic⟩ :=
    finiteLocalValues_taylorIrrelevant_scaled_le_of_activity c0 hL hN k hsize hκ hρ hδ
      I hI hgain
  refine ⟨fun w => ?_,hgrad,hquartic⟩
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans (hval w)

end TiltedIsing.Impl.Reference.GMT20Parameters
