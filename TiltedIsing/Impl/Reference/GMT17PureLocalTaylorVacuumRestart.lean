-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalInputBound
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorVacuumOne
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import Mathlib.Tactic

/-! # Vacuum restart from local convergence and the Taylor norm

At any fixed shell the finite local correction is eventually as
small as needed. The norm threshold and the valence reserve are
chosen before the shell index. This is the vacuum implication used
in the induction.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

/-- If the actual jets converge and the retained decomposition has a
bounded irrelevant activity, its anchored correction tends to zero.
The tolerance can include the inverse scale of the quadratic value. -/
theorem anchoredCorrection_small_of_taylorActivity
    (c0 : ℝ) (hc : 0 < c0) (J : ℕ)
    (V : (L : ℝ) → Alg (irDim c0 L)) (hconv : LocalValuesConverge c0 V)
    {κ ρ δ : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hδ : 0 ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ}, 0 < N → ∀ (I : Algebra (taylorJetDim N)) (r : LocalValues),
      projectPureLocalModes (lowShellModes c0 L J) (V L) =
        projectPureLocalModes (lowShellModes c0 L J)
          (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) →
      (∀ g, taylorJetDiameterPhysicalActivity L N J κ ρ I g ≤
        ENNReal.ofReal (δ * (L/N)^2)) →
      (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
        shortMemoryLocalizationGain S.card ≤
          ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
      ∀ g, taylorJetDiameterPhysicalActivity L N J κ ρ
        (taylorJetLocalPolynomial L N (localValuesDifference r (limitLocalValues c0 V))) g ≤
        ENNReal.ofReal (ε * (L/N)^2) := by
  let A := ρ^2 * ((2 : ℝ)^J + 2) + ρ^4
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  have hA : 0 < A := by dsimp [A]; positivity
  let a := ε / A
  have ha : 0 < a := div_pos hε hA
  let D := (Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) : ℝ)
  let S := 2 * Real.pi * (2 : ℝ)^J
  let L₀ := max (max S ((2 * Real.pi / c0) * (2 : ℝ)^J)) ((24 * D * δ * S) / (a/2))
  filter_upwards [eventually_ge_atTop L₀,
    finiteLocalValues_close_of_converge c0 V hconv (half_pos ha)] with L hL hclose
  intro N hN I r hsplit hI hgain g
  have hS : S ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL' : 0 < L := (by dsimp [S]; positivity : 0 < S).trans_le hS
  have hcut := finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hL' J
    ((le_max_right _ _).trans ((le_max_left _ _).trans hL)) _ _ r hsplit
  have hbound := finiteLocalValues_taylorIrrelevant_le_of_activity c0 hL' hN J hS hκ hρ hδ I hI hgain
  dsimp only at hbound hclose
  rw [← hcut] at hbound
  have hsmall : 24 * D * δ * (S/L) ≤ a/2 := by
    rw [← mul_div_assoc, div_le_iff₀ hL']
    have hx : (24 * D * δ * S) / (a/2) ≤ L := (le_max_right _ _).trans hL
    have h := (div_le_iff₀ (half_pos ha)).mp hx
    simpa only [mul_comm L] using h
  let v := finiteLocalValues c0 L (V L)
  let u := limitLocalValues c0 V
  let d := localValuesDifference r u
  have hν w : ‖v.nu w - r.nu w‖ ≤ a/2 := (hbound.1 w).trans hsmall
  have hg w : ‖(v.grad w).1 - (r.grad w).1‖ ≤ a/2 ∧
      ‖(v.grad w).2 - (r.grad w).2‖ ≤ a/2 := by
    have h := (hbound.2.1 w).trans hsmall
    exact max_le_iff.mp (by simpa [v, localValuesDifference, Prod.norm_def] using h)
  have h4 : ‖v.quartic - r.quartic‖ ≤ a/2 := hbound.2.2.trans hsmall
  have htriangle {x y z : ℂ} (hxy : ‖x-y‖ ≤ a/2) (hxz : ‖x-z‖ ≤ a/2) : ‖y-z‖ ≤ a := by
    rw [show y-z = (y-x)+(x-z) by ring]
    have h := norm_add_le (y-x) (x-z)
    rw [norm_sub_rev y x] at h
    linarith only [h, hxy, hxz]
  have hzν w : ‖d.nu w‖ ≤ a := htriangle (hν w) (hclose.1 w)
  have hz₁ w : ‖(d.grad w).1‖ ≤ a := htriangle (hg w).1 (hclose.2.1 w)
  have hz₂ w : ‖(d.grad w).2‖ ≤ a := htriangle (hg w).2 (hclose.2.2.1 w)
  have hz₄ : ‖d.quartic‖ ≤ a := htriangle h4 hclose.2.2.2
  refine (taylorJetDiameterPhysicalActivity_localPolynomial_le L N J hκ hρ0.le d
    ha.le ha.le ha.le hzν hz₁ hz₂ hz₄ g).trans_eq ?_
  have hcalc : ρ^2 * ((2 : ℝ)^J*a+a+a) + ρ^4*a = ε := by
    calc
      _ = a * A := by dsimp only [A]; ring
      _ = ε := div_mul_cancel₀ _ hA.ne'
  rw [hcalc]

/-- The vacuum clause and the zero scalar needed at the following step
follow from a sufficiently small projected irrelevant representative,
local convergence, and the ratio bound at the current shell. -/
theorem pureLocal_vacuum_ne_zero_of_projected_taylorRestart
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ R ε : ℝ, 1 ≤ R ∧ 0 < ε ∧ ∀ {ρ κ : ℝ}, 2*R ≤ ρ → 0 ≤ κ →
      ∀ (t : ℝ) (J : ℕ) {δ : ℝ}, 0 ≤ δ → δ + |t| * R^4 ≤ ε →
        ‖P.pureLocalScalarRatio c0 t J‖ ≤ 1/2 →
        LocalValuesConverge c0 (P.pureLocalPotential c0 t J) →
        (∀ᶠ L : ℝ in atTop, scalarPart (P.pureLocalPotential c0 t J L) = 0 ∧
          ∃ N : ℕ, 0 < N ∧ L ≤ N * (Real.pi / c0) ∧
            (∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) ∧
            ∃ (I : Algebra (taylorJetDim N)) (r : LocalValues),
              projectPureLocalModes (lowShellModes c0 L J) (P.pureLocalPotential c0 t J L) =
                projectPureLocalModes (lowShellModes c0 L J)
                  (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) ∧
              (∀ g, taylorJetDiameterPhysicalActivity L N J κ ρ I g ≤ ENNReal.ofReal (δ * (L/N)^2)) ∧
              (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 → Even S.card ∧ 2 ≤ S.card ∧
                shortMemoryLocalizationGain S.card ≤
                  ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)) →
        ∀ᶠ L : ℝ in atTop, scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 ∧
          scalarPart (P.pureLocalPotential c0 t (J+1) L) = 0 := by
  obtain ⟨R, η, hR, hη, hvac⟩ := P.pureLocal_vacuum_ne_zero_of_diameterActivity c0 hc
  refine ⟨R, η/2, hR, half_pos hη, ?_⟩
  intro ρ κ hρ hκ t J δ hδ hsmall hz hconv hrep
  have hρ' : 1 ≤ ρ := (show 1 ≤ 2 * R by linarith).trans hρ
  have hcor := anchoredCorrection_small_of_taylorActivity c0 hc J _ hconv hκ hρ' hδ (half_pos hη)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrep, hcor] with L hL hrep hcor
  obtain ⟨hV, N, hN, hm, hgrid, I, r, hsplit, hI, hsupp⟩ := hrep
  let z := P.pureLocalScalarRatio c0 t J
  let W := taylorJetLocalPolynomial L N (localValuesDifference r
    (limitLocalValues c0 (P.pureLocalPotential c0 t J)))
  let Q := ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N
  let U := siteRescaleEven (1+z)⁻¹ (I+W)
  let Y := Q+U
  have hW := hcor hN I r hsplit hI (fun S h => (hsupp S h).2.2)
  have hYrep := P.splitPureLocalStepInput_eq_taylor_of_projected_decomposition
    c0 t J hL hN hgrid I r hsplit
  have hsupport (S) (hh : (monomialBasis (taylorJetDim N)).repr Y S ≠ 0) :
      Even S.card ∧ 2 ≤ S.card := by
    by_contra! hn
    have hQ : (monomialBasis (taylorJetDim N)).repr Q S = 0 := by
      by_contra hQ
      have h := taylorJetQuartic_card_of_repr_ne_zero N S (fun h => hQ (by simp [Q, h]))
      exact (not_lt_of_ge (by omega)) (hn (by rw [h]; decide))
    have hW : (monomialBasis (taylorJetDim N)).repr W S = 0 := by
      by_contra hW
      rcases taylorJetLocalPolynomial_card_of_repr_ne_zero L N _ S hW with h | h
      · exact (not_lt_of_ge (by omega)) (hn (by rw [h]; decide))
      · exact (not_lt_of_ge (by omega)) (hn (by rw [h]; decide))
    have hI₀ : (monomialBasis (taylorJetDim N)).repr I S = 0 := by
      by_contra hI₀
      exact (not_lt_of_ge (hsupp S hI₀).2.1) (hn (hsupp S hI₀).1)
    apply hh
    simp only [Y, U, map_add, Finsupp.add_apply, hQ, repr_siteRescaleEven, hW, hI₀, add_zero, mul_zero]
  refine hvac R le_rfl κ hκ t J hL hN hm hz hV Y hYrep
    (by by_contra h; have := (hsupport ∅ h).2; simp at this)
    (fun S h => (hsupport S h).1) ?_
  intro g
  have hnorm : (1/2 : ℝ) ≤ ‖1+z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-z)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    linarith
  have hinv : ‖(1+z)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) hnorm).trans_eq (by norm_num)
  have hval : R*max 1 ‖(1+z)⁻¹‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_left (max_le (by norm_num) hinv) (zero_le_one.trans hR)).trans
      (by simpa only [mul_comm] using hρ)
  have hU : taylorJetDiameterPhysicalActivity L N J κ R U g ≤
      ENNReal.ofReal (δ*(L/N)^2) + ENNReal.ofReal (η/2*(L/N)^2) := by
    refine (taylorJetDiameterPhysicalActivity_rescale_le L N J κ (zero_le_one.trans hR) _ _ g).trans ?_
    refine (taylorJetDiameterPhysicalActivity_mono_valence L N J κ (by positivity) hval _ g).trans ?_
    exact (taylorJetDiameterPhysicalActivity_add_le L N J κ ρ I W g).trans (add_le_add (hI g) (hW g))
  refine (taylorJetDiameterPhysicalActivity_add_le L N J κ R Q U g).trans
    ((add_le_add (taylorJetDiameterPhysicalActivity_quartic_le L N J t hκ
      (zero_le_one.trans hR) g) hU).trans ?_)
  rw [← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (L/N))
  nlinarith only [h]

/-- A uniform quadratic budget for the actual projected remainders
suffices for the vacuum clause on the same coupling interval as the
local limits and ratio bounds, after shrinking that interval once. -/
theorem pureLocalConstruction_of_projected_taylorRemainders
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {ρ κ A ε : ℝ}, 2*R ≤ ρ → 0 ≤ κ → 0 ≤ A → 0 < ε →
      (∀ t : ℝ, |t| < ε → ∀ J : ℕ,
        LocalValuesConverge c0 (P.pureLocalPotential c0 t J) ∧
        ‖P.pureLocalScalarRatio c0 t J‖ < 1/2) →
      (∀ t : ℝ, |t| < ε → ∀ J : ℕ, ∀ᶠ L : ℝ in atTop,
        ∃ N : ℕ, 0 < N ∧ L ≤ N * (Real.pi / c0) ∧
          (∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) ∧
          ∃ (I : Algebra (taylorJetDim N)) (r : LocalValues),
            projectPureLocalModes (lowShellModes c0 L J) (P.pureLocalPotential c0 t J L) =
              projectPureLocalModes (lowShellModes c0 L J)
                (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) ∧
            (∀ g, taylorJetDiameterPhysicalActivity L N J κ ρ I g ≤
              ENNReal.ofReal (A*t^2*(L/N)^2)) ∧
            (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 → Even S.card ∧ 2 ≤ S.card ∧
              shortMemoryLocalizationGain S.card ≤
                ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)) →
      P.PureLocalConstruction c0 := by
  obtain ⟨R, η, hR, hη, hvac⟩ := P.pureLocal_vacuum_ne_zero_of_projected_taylorRestart c0 hc
  refine ⟨R, hR, ?_⟩
  intro ρ κ A ε hρ hκ hA hε hlimits hrep
  let e := min ε (min 1 (η / (A + R^4)))
  have hden : 0 < A + R^4 := add_pos_of_nonneg_of_pos hA (by positivity)
  have he : 0 < e := lt_min hε (lt_min one_pos (div_pos hη hden))
  refine ⟨e, he, fun t ht J => ?_⟩
  have htε : |t| < ε := ht.trans_le (min_le_left _ _)
  have ht' := ht.trans_le (min_le_right _ _)
  have hsmall : A*t^2 + |t| * R^4 ≤ η := by
    have hsq := mul_le_mul_of_nonneg_left (ht'.le.trans (min_le_left _ _)) (abs_nonneg t)
    rw [← pow_two, sq_abs, mul_one] at hsq
    have hlin := (le_div_iff₀ hden).mp (ht'.le.trans (min_le_right _ _))
    nlinarith only [mul_le_mul_of_nonneg_left hsq hA, hlin]
  have hnext (j : ℕ)
      (hscalar : ∀ᶠ L : ℝ in atTop, scalarPart (P.pureLocalPotential c0 t j L) = 0) :
      ∀ᶠ L : ℝ in atTop, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0 ∧
        scalarPart (P.pureLocalPotential c0 t (j+1) L) = 0 :=
    hvac hρ hκ t j (mul_nonneg hA (sq_nonneg t)) hsmall
      (hlimits t htε j).2.le (hlimits t htε j).1 (hscalar.and (hrep t htε j))
  have hscalar (j : ℕ) :
      ∀ᶠ L : ℝ in atTop, scalarPart (P.pureLocalPotential c0 t j L) = 0 := by
    induction j with
    | zero => exact Eventually.of_forall fun _ => map_zero _
    | succ j hj => exact (hnext j hj).mono fun _ h => h.2
  exact ⟨(hlimits t htε J).1, (hlimits t htε J).2, (hnext J (hscalar J)).mono fun _ h => h.1⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
