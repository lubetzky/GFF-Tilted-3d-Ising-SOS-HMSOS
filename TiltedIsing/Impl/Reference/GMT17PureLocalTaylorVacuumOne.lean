-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorInitialSplit
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerResidual
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalInputBound
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGradBound
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm

/-! # Vacuum at the second integration

The first Taylor remainder has a quadratic activity bound. At the
second integration the finite local correction is eventually small
because the first-step jets converge and the corner sampler error
vanishes. This proves the vacuum clause at (J=1).
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

private theorem finiteLocalValues_close_of_converge
    (c0 : ℝ) (V : (L : ℝ) → Alg (irDim c0 L)) (h : LocalValuesConverge c0 V)
    {e : ℝ} (he : 0 < e) :
    let s := limitLocalValues c0 V
    ∀ᶠ L : ℝ in atTop, let f := finiteLocalValues c0 L (V L)
      (∀ w, ‖f.nu w - s.nu w‖ ≤ e) ∧ (∀ w, ‖(f.grad w).1 - (s.grad w).1‖ ≤ e) ∧
      (∀ w, ‖(f.grad w).2 - (s.grad w).2‖ ≤ e) ∧ ‖f.quartic - s.quartic‖ ≤ e := by
  have close {f : ℝ → ℂ} (hf : ∃ x, Tendsto f atTop (𝓝 x)) :
      ∀ᶠ L in atTop, ‖f L - limUnder atTop f‖ ≤ e := by
    obtain ⟨x, hx⟩ := hf
    rw [hx.limUnder_eq]
    have h₀ := (hx.sub_const x).norm
    rw [sub_self, norm_zero] at h₀
    exact (h₀.eventually (gt_mem_nhds he)).mono fun _ h => h.le
  filter_upwards [eventually_all.mpr fun w => close (h.1 w),
    eventually_all.mpr fun w => close (h.2.1 w), eventually_all.mpr fun w => close (h.2.2.1 w),
    close h.2.2.2] with L hν h₁ h₂ h₄
  exact ⟨hν, h₁, h₂, h₄⟩

/-- Statement of the vacuum clause at `J = 1`.

```lean
theorem scalarPart_pureLocalStepArgument_one_ne
 (P: GMT20Parameters) (c0 : ℝ) (hc: 0 < c0):
 ∃ ε > 0, ∀ t: ℝ, |t| < ε → ∀ᶠ L: ℝ in atTop,
 scalarPart (P.pureLocalStepArgument c0 t 1 L) ≠ 0 ∧
 scalarPart (P.pureLocalPotential c0 t 2 L) = 0
```

* `P`, `c0`, and `hc` fix the reference parameters and a positive infrared radius.
* The positive `ε` serves every real coupling `t` with `|t| < ε`.
* The `atTop` clause gives eventual nonvanishing of the scalar in the exact second
 logarithm argument.
* The second conjunct gives the zero scalar of the resulting potential for the restart.
-/
theorem scalarPart_pureLocalStepArgument_one_ne
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ᶠ L : ℝ in atTop,
      scalarPart (P.pureLocalStepArgument c0 t 1 L) ≠ 0 ∧
        scalarPart (P.pureLocalPotential c0 t 2 L) = 0 := by
  obtain ⟨R, η, hR, hη, hvac⟩ := P.pureLocal_vacuum_ne_zero_of_diameterActivity c0 hc
  obtain ⟨κ, ρmin, hκ, hρmin, hstart⟩ := P.pureLocalPotential_one_taylorSplit_of_small c0 hc
  let Q := max (2*R) ρmin
  have hQ : 1 ≤ Q := hρmin.trans (le_max_right _ _)
  obtain ⟨ε₀, K, hε₀, hK, hstep⟩ := hstart κ ⟨hκ, le_rfl⟩ Q (le_max_right _ _)
  obtain ⟨ε₁, hε₁, hlimit⟩ := P.localValuesConverge_pureLocalPotential_one c0 hc
  obtain ⟨ε₂, hε₂, hratio⟩ := P.norm_pureLocalScalarRatio_one_lt c0 hc
  let a := η / (2*(4*Q^2 + Q^4))
  have ha : 0 < a := by dsimp [a]; positivity
  let ε := min (min ε₀ ε₁) (min ε₂ (min 1 (η / (2*(K + R^4)))))
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have ht₀ : |t| < ε₀ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht₁ : |t| < ε₁ := ht.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht₂ : |t| < ε₂ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htB : |t| < min 1 (η / (2*(K + R^4))) :=
    ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have htB₁ := htB.le.trans (min_le_left _ _)
  have htB₂ := (le_div_iff₀ (by positivity : 0 < 2*(K + R^4))).mp (htB.le.trans (min_le_right _ _))
  have hsmall : |t| * R^4 + K*t^2 ≤ η/2 := by
    have hsq := mul_le_mul_of_nonneg_left htB₁ (abs_nonneg t)
    rw [← pow_two, sq_abs, mul_one] at hsq
    nlinarith only [mul_le_mul_of_nonneg_left hsq hK.le, htB₂]
  let V := P.pureLocalPotential c0 t 1
  let s := limitLocalValues c0 V
  let z := P.pureLocalScalarRatio c0 t 1
  have hz : ‖z‖ ≤ 1/2 := (hratio t ht₂).le
  have hinv : ‖(1+z)⁻¹‖ ≤ 2 := by
    have hn : 1/2 ≤ ‖1+z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-z)
      rw [norm_one, norm_neg, sub_neg_eq_add] at h
      linarith
    calc
      _ = ‖1+z‖⁻¹ := norm_inv _
      _ ≤ (1/2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hn
      _ = 2 := by norm_num
  let D : ℝ := Fintype.card (Bool × (ℤˣ × TaylorJetOrder))
  let threshold := max 1 (max (c0 / Real.pi)
    (max (4*Real.pi) (max (4*Real.pi/c0) ((24 * D * (K*t^2) * (4*Real.pi))/(a/2)))))
  filter_upwards [eventually_ge_atTop threshold,
    finiteLocalValues_close_of_converge c0 V (hlimit t ht₁) (half_pos ha)] with L hL hclose
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  let N := limitGridSize c0 L
  have hN : 0 < N := limitGridSize_pos c0 L
  have hgrid := limitGridSize_modes c0 L
  have hm : L ≤ N * (Real.pi / c0) := by
    have hLc : c0 / Real.pi ≤ L :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    have ht : L / N ≤ Real.pi / c0 := (limitGridSize_mesh_le c0 hL₁).trans
      (by simpa only [one_div_div] using
        div_le_div_of_nonneg_left zero_le_one (div_pos hc Real.pi_pos) hLc)
    simpa [mul_comm] using (div_le_iff₀ (Nat.cast_pos.mpr hN)).mp ht
  let Y₀ := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L 0 0)
  let I := taylorJetGridAverage N (taylorTrimLinear c0 L 0 false (siteLogSum C Y₀))
  obtain ⟨hV, hI, hsupp, r, hsplit⟩ := hstep t ht₀ hL₁ hN hm hgrid
  have hcorner : 4 * Real.pi ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hL))
  have hsize : 4 * Real.pi / c0 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have hcut := finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hLp 1
    (by simpa only [pow_one, div_mul_eq_mul_div, show 2 * Real.pi * 2 = 4 * Real.pi by ring] using hsize)
    (V L) (taylorJetReadout c0 L N I) r hsplit
  have hIerr := finiteLocalValues_taylorIrrelevant_le_of_activity c0 hLp hN 1
    (by simpa only [pow_one, show 2 * Real.pi * 2 = 4 * Real.pi by ring] using hcorner)
    hκ.le hQ (by positivity : 0 ≤ K*t^2) I hI (fun S h => (hsupp S h).2.2)
  have hRight : 24 * D * (K*t^2) * (4*Real.pi/L) ≤ a/2 := by
    have hL' : (24*D*(K*t^2)*(4*Real.pi))/(a/2) ≤ L :=
      (le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
    rw [← mul_div_assoc, div_le_iff₀ hLp]
    simpa only [mul_comm (a/2) L] using (div_le_iff₀ (half_pos ha)).mp hL'
  have hFour : 2 * Real.pi * 2 = 4 * Real.pi := by ring
  rw [← hcut] at hIerr
  let f := finiteLocalValues c0 L (V L)
  let d := localValuesDifference r s
  have habs {u v w : ℂ} (h₁ : ‖v-u‖ ≤ a/2) (h₂ : ‖v-w‖ ≤ a/2) :
      ‖u-w‖ ≤ a := by
    rw [show u-w = (u-v)+(v-w) by ring]
    have h := norm_add_le (u-v) (v-w)
    rw [norm_sub_rev u v] at h
    linarith only [h, h₁, h₂]
  have hν w : ‖d.nu w‖ ≤ a := habs ((hIerr.1 w).trans (by simpa only [D, pow_one, hFour] using hRight)) (hclose.1 w)
  have hgrad w : ‖(f.grad w).1 - (r.grad w).1‖ ≤ a/2 ∧ ‖(f.grad w).2 - (r.grad w).2‖ ≤ a/2 := by
    have h := (hIerr.2.1 w).trans (by simpa only [D, pow_one, hFour] using hRight)
    exact max_le_iff.mp (by simpa [localValuesDifference, Prod.norm_def] using h)
  have hw₁ w : ‖(d.grad w).1‖ ≤ a := habs (hgrad w).1 (hclose.2.1 w)
  have hw₂ w : ‖(d.grad w).2‖ ≤ a := habs (hgrad w).2 (hclose.2.2.1 w)
  have hw₄ : ‖d.quartic‖ ≤ a := habs
    (hIerr.2.2.trans (by simpa only [D, pow_one, hFour] using hRight)) hclose.2.2.2
  let W := taylorJetLocalPolynomial L N d
  let U := siteRescaleEven (1+z)⁻¹ (I + W)
  let Y := Y₀ + U
  have hrep := P.splitPureLocalStepInput_eq_taylor_of_projected_decomposition c0 t 1 hLp hN hgrid I r hsplit
  have hsupport S (hh : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) : Even S.card ∧ 2 ≤ S.card := by
    by_contra! hn
    have hY₀ : (monomialBasis (taylorJetDim N)).repr Y₀ S = 0 := by
      by_contra! h
      have hq := taylorJetQuartic_card_of_repr_ne_zero N S (fun h0 => h (by simp [Y₀, h0]))
      exact (not_lt_of_ge (by omega)) (hn (by rw [hq]; decide))
    have hW : (monomialBasis (taylorJetDim N)).repr W S = 0 := by
      by_contra! h
      rcases taylorJetLocalPolynomial_card_of_repr_ne_zero L N d S h with h | h
      · exact (not_lt_of_ge (by omega)) (hn (by rw [h]; decide))
      · exact (not_lt_of_ge (by omega)) (hn (by rw [h]; decide))
    have hI0 : (monomialBasis (taylorJetDim N)).repr I S = 0 := by
      by_contra! h
      exact (not_lt_of_ge (hsupp S h).2.1) (hn (hsupp S h).1)
    apply hh
    simp only [Y, U, map_add, Finsupp.add_apply, hY₀, repr_siteRescaleEven, hW, hI0, add_zero, mul_zero]
  refine hvac R le_rfl κ hκ.le t 1 hLp hN hm hz hV Y hrep
    (by by_contra h; have := (hsupport ∅ h).2; simp at this)
    (fun S h => (hsupport S h).1) ?_
  intro g
  have hW := taylorJetDiameterPhysicalActivity_localPolynomial_le L N 1 (κ := κ) (ρ := Q)
    hκ.le (zero_le_one.trans hQ) d ha.le ha.le ha.le hν hw₁ hw₂ hw₄ g
  have hW' : taylorJetDiameterPhysicalActivity L N 1 κ Q W g ≤ ENNReal.ofReal (η/2*(L/N)^2) := by
    refine hW.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcal : Q^2 * (2^1*a+a+a) + Q^4*a = η/2 := by
      dsimp [a]
      field_simp <;> ring
    rw [hcal]
  have hQ' : R * max 1 ‖(1+z)⁻¹‖ ≤ Q :=
    (mul_le_mul_of_nonneg_left (max_le (by norm_num) hinv) (zero_le_one.trans hR)).trans
      (by simp [mul_comm, Q])
  have hU : taylorJetDiameterPhysicalActivity L N 1 κ R U g ≤
      ENNReal.ofReal (K*t^2*(L/N)^2) + ENNReal.ofReal (η/2*(L/N)^2) := by
    refine (taylorJetDiameterPhysicalActivity_rescale_le L N 1 κ (zero_le_one.trans hR) _ _ g).trans ?_
    refine (taylorJetDiameterPhysicalActivity_mono_valence L N 1 κ (by positivity) hQ' _ g).trans ?_
    exact (taylorJetDiameterPhysicalActivity_add_le L N 1 κ Q I W g).trans (add_le_add (hI g) hW')
  refine (taylorJetDiameterPhysicalActivity_add_le L N 1 κ R Y₀ U g).trans
    ((add_le_add (taylorJetDiameterPhysicalActivity_quartic_le L N 1 t hκ.le
      (zero_le_one.trans hR) g) hU).trans ?_)
  rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (L / N))
  nlinarith only [h]

/-- Statement of the construction clauses, restricted to the prefix through scale one.

```lean
theorem pureLocalConstruction_clauses_through_one
 (P: GMT20Parameters) (c0 : ℝ) (hc: 0 < c0):
 ∃ ε > 0, ∀ t: ℝ, |t| < ε → ∀ J: ℕ, J ≤ 1 →
 LocalValuesConverge c0 (P.pureLocalPotential c0 t J) ∧
 ‖P.pureLocalScalarRatio c0 t J‖ < 1/2 ∧
 ∀ᶠ L in atTop, scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0
```

* `P`, `c0`, and `hc` fix the parameters and a positive radius.
* One positive `ε` covers all real `t` in the interval and both prefix indices.
* The three conjuncts are local limits, the ratio bound, and eventual nonvanishing.
-/
theorem pureLocalConstruction_clauses_through_one
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ∀ J : ℕ, J ≤ 1 →
      LocalValuesConverge c0 (P.pureLocalPotential c0 t J) ∧
      ‖P.pureLocalScalarRatio c0 t J‖ < 1/2 ∧
      ∀ᶠ L in atTop, scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 := by
  obtain ⟨ε₀, hε₀, hbase⟩ := P.pureLocalConstruction_clauses_zero_one c0 hc
  obtain ⟨ε₁, hε₁, hvac⟩ := P.scalarPart_pureLocalStepArgument_one_ne c0 hc
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun t ht J hJ => ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := hbase t (ht.trans_le (min_le_left _ _))
  have h : J = 0 ∨ J = 1 := by omega
  rcases h with rfl | rfl
  · exact h₀
  · exact ⟨h₁, h₂, (hvac t (ht.trans_le (min_le_right _ _))).mono fun _ h => h.1⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
