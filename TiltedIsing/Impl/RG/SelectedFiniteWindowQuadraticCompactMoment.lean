-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLiftProjectedMass
public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticMomentDilation
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopDisplacementMoment
public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticLowOrders
import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticDilation
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceBudget
import Mathlib.Tactic

/-! # The compact-width quadratic quotient moment before both limits -/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters

private theorem quadraticQuotientWeight_le_steiner
    (T : ℝ) [Fact (0 < T)] (κ : ℝ) (hκ : 0 ≤ κ) (x : Pos 2 0) :
    1 + ENNReal.ofReal (2 * ‖referenceUV_toSquareTorus T (x (.inl 1) - x (.inl 0))‖^2) ≤
      2 * referenceUV_torusSteinerWeight T κ x := by
  classical
  let Q := referenceUV_toSquareTorus T
  let X := Finset.univ.image (Q ∘ x)
  have hX : X.Nonempty := Finset.univ_nonempty.image _
  have hd : ‖Q (x (.inl 1) - x (.inl 0))‖ ≤ Metric.diam (X : Set (ReferenceUVSquareTorus T)) := by
    change ‖Q (x (.inl 1)) - Q (x (.inl 0))‖ ≤ _
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
      (Finset.mem_image_of_mem _ (Finset.mem_univ (.inl 1 : Slots 2 0)))
      (Finset.mem_image_of_mem _ (Finset.mem_univ (.inl 0 : Slots 2 0)))
  have hpoly : 1 + 2 * ‖Q (x (.inl 1) - x (.inl 0))‖^2 ≤
      2 * (1 + Metric.diam (X : Set (ReferenceUVSquareTorus T)))^2 := by
    have hn := norm_nonneg (Q (x (.inl 1) - x (.inl 0)))
    have hs := pow_le_pow_left₀ hn hd 2
    nlinarith only [hn, hd, hs]
  have hExp : 1 ≤ Real.exp (2*κ*referenceUV_steinerLength X) :=
    Real.one_le_exp (by positivity [referenceUV_steinerLength_nonneg X hX])
  change 1 + ENNReal.ofReal _ ≤ 2 * ENNReal.ofReal (referenceUV_steinerWeight κ X)
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerWeight
  exact hpoly.trans (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hExp)

/-- The projected two-field C.3 coefficients admit one geometric majorant
for their quadratic quotient moment, on the compact-width family and
at either pin. The constants precede both cutoff and period. -/
theorem nativeUVC3Top_quadraticQuotientMoment_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (s : K) (T : ℝ) [Fact (0 < T)] (hT : 0 < T), 1 ≤ T →
      ∀ (top : NativeUVC3TopDilation) (M r : ℕ) (_hr : 0 < r)
        (β : Fin 2 → Bool × Bool) (o : Slots 2 0),
      let μ := nativeUVC3TopCoefficient T s hT (hpos s.property) top 0 M r Fin.elim0 β o
      (∫⁻ x, 1 + ENNReal.ofReal (2 * ‖referenceUV_toSquareTorus T
        (x (.inl 1) - x (.inl 0))‖^2) ∂μ.variation) ≤ ENNReal.ofReal (C / γ^r) := by
  obtain ⟨κ, hκ, b, hb, γ, hγ, C, hC, H⟩ :=
    nativeUVC3Top_nativeEndpoint_on_compact K hK hpos 1 zero_lt_one
  refine ⟨γ, hγ, 2*C, by positivity, ?_⟩
  intro s T _ hT hSide top M r hr β o μ
  let hs := hpos s.property
  let : Nonempty (Fin (r+0)) := ⟨⟨0, by simpa only [Nat.add_zero] using hr⟩⟩
  obtain ⟨_, _, _, _, _, _, Hν⟩ := nativeUVTorusPotential_uniformBounds s.val 0 hs le_rfl
  have hv := (Hν T hT hSide).continuous
  let V := nativeUVC3TopEndpointMass T s hT hs top M κ
  have hEnd := (H s.val s.property T hT hSide top M).1
  change (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal ((1 : ℝ)^f*b^m) *
    ∑' n : ℕ, ENNReal.ofReal (γ^n) * V f m n) ≤ ENNReal.ofReal C at hEnd
  have hTerm : ENNReal.ofReal (γ^r) * V 2 0 r ≤ ENNReal.ofReal C := by
    have hf := (ENNReal.le_tsum 2).trans hEnd
    have hm := (ENNReal.le_tsum 0).trans hf
    simp only [one_pow, pow_zero, mul_one, ENNReal.ofReal_one, one_mul] at hm
    exact (ENNReal.le_tsum r).trans hm
  have hγr := pow_pos hγ r
  have hBound : V 2 0 r ≤ ENNReal.ofReal (C / γ^r) := by
    let a := ENNReal.ofReal (γ^r)
    have hh := mul_le_mul' (a := a⁻¹) le_rfl hTerm
    rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hγr).ne'
      ENNReal.ofReal_ne_top, one_mul, mul_comm] at hh
    exact hh.trans_eq (ENNReal.ofReal_div_of_pos hγr).symm
  have hAtPin :
      (∫⁻ x, referenceUV_torusSteinerWeight T (κ/2) x ∂(nativeUVC3TopCoefficient
        T s hT hs top 0 M r Fin.elim0 β (.inl 0)).variation) ≤ V 2 0 r := by
    unfold V nativeUVC3TopEndpointMass
    rw [dite_eq_left (le_refl 2)]
    unfold nativeUVFamilyMass
    let F (χ : Fin 0 → Bool) (α : Fin 2 → Bool × Bool) :=
      ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x) ∂
        (nativeUVC3TopCoefficient T s hT hs top 0 M r χ α (.inl 0)).variation
    refine (lintegral_mono fun x => ?_).trans (show F Fin.elim0 β ≤ ∑ χ, ∑ α, F χ α from ?_)
    · simpa only [show 2*(κ/2) = κ by ring] using
        referenceUV_torusSteinerWeight_le_nativeUVWeight T (κ/2) (by positivity) x
    · exact (Finset.single_le_sum (f := F Fin.elim0) (fun _ _ => zero_le) (Finset.mem_univ β)).trans
        (Finset.single_le_sum (f := fun χ => ∑ α, F χ α) (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0))
  calc
    _ ≤ ∫⁻ x, 2 * referenceUV_torusSteinerWeight T (κ/2) x ∂μ.variation :=
      lintegral_mono (quadraticQuotientWeight_le_steiner T (κ/2) (by positivity))
    _ ≤ 2 * ENNReal.ofReal (C / γ^r) := by
      rw [lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable T (κ/2))]
      apply mul_le_mul' le_rfl
      rw [topCoefficient_steinerMass_reanchor T s hT hs top 0 M hv (κ/2) even_two
        Fin.elim0 β o (.inl 0)]
      exact hAtPin.trans hBound
    _ = _ := by rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc]

/-- The actual finite-window quadratic lift has a common coupling-order
moment majorant on the cutoff-first cofinal tail. The radius is in the
coupling divided by the chart discriminant. -/
theorem finiteWindow_liftQuadraticMoment_tail_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∃ M : ℕ → ℝ, (∀ r, 0 ≤ M r) ∧
        (∀ g : ℝ, ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
          Summable (fun r => ‖(g : ℂ)‖^r * M r)) ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          ∀ r (β : Fin 2 → Bool × Bool) (o : Slots 2 0),
            let w : Window := ⟨D,L,hL,N⟩
            let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β o).plane.map
              (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
            (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal (M r) := by
  obtain ⟨γ, hγ, C, hC, H⟩ := nativeUVC3Top_quadraticQuotientMoment_on_compact K hK hpos
  refine ⟨γ, hγ, ?_⟩
  intro D hWidth
  let s := packet7InitialRadius D / 2
  let P := packet7C3Parameters D
  let b := P.sqrtDisc
  have hs : 0 < s := hpos hWidth
  have hb : 0 < b := P.sqrtDisc_pos
  let A := max 1 ((s⁻¹)^2)
  have hA : 0 ≤ A := (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)
  let M (r : ℕ) := A * (s*b) * C / (γ * b^2)^r
  refine ⟨M, fun r => by dsimp [M]; positivity, ?_, ?_⟩
  · intro g hg
    have hDisp : ‖(g : ℂ) / (P.discriminant : ℂ)‖ = ‖(g : ℂ)‖ / (b^2) := by
      simp only [norm_div, Complex.norm_real,
        show b^2 = P.discriminant from P.sqrtDisc_sq]
      exact congrArg (‖g‖ / ·) (Real.norm_of_nonneg P.discriminant_pos.le)
    have hsmall : ‖(g : ℂ)‖ / (γ * b^2) < 1 := by
      rw [hDisp] at hg
      rw [div_lt_one (by positivity)]
      exact (div_lt_iff₀ (by positivity : 0 < b^2)).mp hg
    refine ((summable_geometric_of_lt_one (by positivity : 0 ≤ ‖(g : ℂ)‖ / (γ*b^2))
      hsmall).mul_left (A*(s*b)*C)).congr ?_
    intro r
    rw [div_pow]
    simp only [M, div_eq_mul_inv]
    ring
  obtain ⟨_, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  filter_upwards [eventually_ge_atTop (max 1 s⁻¹)] with L hLarge
  intro hL
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hLarge
  have hT₁ : 1 ≤ s*L := by
    have h := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hLarge) hs.le
    rwa [mul_inv_cancel₀ hs.ne'] at h
  filter_upwards [eventually_ge_atTop ((k+2).toNat)] with N hN r β o
  let w : Window := ⟨D,L,hL,N⟩
  let n := ((N : ℤ)-k-1).toNat
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hcut : (N : ℤ) = (n : ℤ) + k + 1 := by dsimp [n]; omega
  let : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  refine quadraticWindowLift_displacementMass_le_of_projected w r hL₁ β o
    (ENNReal.ofReal (M r)) (fun q => ?_)
  by_cases hr : r = 0
  · subst r
    have hz (η : Fin 0 → Bool) (γ : Fin 2 → Bool × Bool) (p : Slots 2 0) :
        ordered w 0 η γ p = 0 := by
      rw [Subsingleton.elim η (Fin.elim0 : Fin 0 → Bool)]
      exact finiteWindow_orderedQuadratic_zero w γ p
    have hμ : (lift w 0 (Fin.elim0 : Fin 0 → Bool) β q).torus = 0 := by
      simp only [lift, referenceUV_symmetrizeCoefficient, hz, map_zero,
        VectorMeasure.map_zero, smul_zero, Finset.sum_const_zero]
    rw [hμ, VectorMeasure.variation_zero, lintegral_zero_measure]
    exact zero_le
  · have hr' := Nat.pos_of_ne_zero hr
    have hTop (v : ℤ × ℤ) : P.uvCutoff L (N : ℤ) v = nativeUVC3TopCutoff (s*L) top n v := by
      rw [hcut]
      exact htop L hL n v
    have hD := finiteWindow_quadraticTorus_map_smul w r hr' β q k top n hn hL₁ hT₁ hcut hk hTop
    dsimp only at hD
    rw [finiteWindow_quadraticDilationFactor_eq s b hs.ne' hb.ne' r hr'] at hD
    have h := quadraticWindowMoment_le_of_dilation L s (-(s*b)/(b^2)^r) hL hs _ _ hD
    refine h.trans ((mul_le_mul' le_rfl (H ⟨s,hWidth⟩ (s*L) (mul_pos hs hL) hT₁ top n r hr' β q)).trans_eq ?_)
    rw [← ofReal_norm, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < s*b),
      abs_of_pos (by positivity : 0 < (b^2)^r), ← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ A * (s*b/(b^2)^r))]
    congr 1
    unfold M
    rw [mul_pow]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
