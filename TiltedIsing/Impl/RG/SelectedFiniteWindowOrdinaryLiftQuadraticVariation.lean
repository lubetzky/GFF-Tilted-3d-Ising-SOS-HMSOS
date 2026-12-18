-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftWeightedLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftWeightedLimit
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuadraticMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftMinimizerBound
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftWeightedTests
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftProjection
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticMomentDilation
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySeedMass
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftTuplePeriod

/-! # The quadratic weighted variation of the ordinary minimizing lift -/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem planarSteinerWeight_zero_exact {f m : ℕ} (x : Pos f m) :
    referencePlanar_steinerWeight 0 x =
      ENNReal.ofReal ((1+diam ((Finset.univ.image x : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))^2) := by
  simp only [referencePlanar_steinerWeight,referenceUV_steinerTupleWeight,
    referenceUV_steinerWeight,mul_zero,zero_mul,Real.exp_zero,mul_one]

private theorem liftDiameter_fourth_le_of_best
    {f : ℕ} (L s : ℝ) [Fact (0 < L)] [Fact (0 < s*L)]
    (hs : 0 < s) (o p : Slots f 0)
    (κ : ℝ) (hκ : 0 < κ) (x : Pos f 0) (a : Slots f 0 → ℤ × ℤ)
    (ha : a ∈ best L o (referenceUV_wrapReanchor L o x)) :
    let A := 1 + 4*(f : ℝ)^2*s⁻¹
    let C := A^4*(2*(1+((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ)))
    let y := referenceUV_reanchor p (moved L a (referenceUV_wrapReanchor L o x))
    (referencePlanar_steinerWeight 0 y)^2 ≤
      ENNReal.ofReal C * referenceUV_torusSteinerWeight (s*L) κ (s • x) := by
  classical
  intro A C y
  let : Nonempty (Slots f 0) := ⟨o⟩
  let q (l : Slots f 0) := referenceUV_toSquareTorus (s*L) (s • x l)
  let X := Finset.univ.image q
  let d := diam (X : Set (ReferenceUVSquareTorus (s*L)))
  have hd : 0 ≤ d := diam_nonneg
  have hRadius (l : Slots f 0) : ‖referenceUV_wrapReanchor L o x l‖ ≤ s⁻¹*d := by
    change ‖referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x l-x o))‖ ≤ _
    rw [referenceUV_squareCellLift_norm L (Fact.out : 0 < L)]
    refine (torusNorm_le_dilated L s (Fact.out : 0 < L) hs (x l-x o)).trans ?_
    have hq : referenceUV_toSquareTorus (s*L) (s • (x l-x o)) = q l-q o := by
      rw [smul_sub]
      exact Prod.ext (AddCircle.coe_sub _ _ _) (AddCircle.coe_sub _ _ _)
    rw [hq,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem X.finite_toSet.isBounded
      (Finset.mem_image_of_mem q (Finset.mem_univ l))
      (Finset.mem_image_of_mem q (Finset.mem_univ o))) (inv_nonneg.mpr hs.le)
  have hy : diam ((Finset.univ.image y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ≤ A*d := by
    apply diam_le_of_forall_dist_le (by positivity)
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    rw [dist_eq_norm]
    simp only [y,referenceUV_reanchor,sub_sub_sub_cancel_right]
    have h := finiteWindowBest_displacement_le_of_wrappedRadius L o i j
      (referenceUV_wrapReanchor L o x) (s⁻¹*d) (mul_nonneg (inv_nonneg.mpr hs.le) hd) hRadius a ha
    have hAdd : 0 ≤ 4*(f : ℝ)^2*s⁻¹ := by positivity
    simp only [Nat.cast_zero,add_zero] at h
    calc
      _ ≤ (4*(f : ℝ)^2)*(s⁻¹*d) := h
      _ = (4*(f : ℝ)^2*s⁻¹)*d := by ring
      _ ≤ A*d := mul_le_mul_of_nonneg_right (by unfold A; linarith) hd
  have hLen : Real.sqrt d ≤ referenceUV_steinerLength X := by
    have hX : X.Nonempty := ⟨q o,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hS : 0 ≤ referenceUV_steinerLength X := referenceUV_steinerLength_nonneg _ hX
    apply Real.sqrt_le_iff.mpr
    refine ⟨hS, diam_le_of_forall_dist_le (sq_nonneg _) ?_⟩
    intro u hu v hv
    exact (Real.sqrt_le_iff.mp (referenceUV_sqrt_dist_le_steinerLength hu hv)).2
  let E := Real.exp (2*κ*referenceUV_steinerLength X)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity [hLen.trans' (Real.sqrt_nonneg d)])
  let F := ((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ)
  have hF : 0 ≤ F := by unfold F; positivity
  have hD : d^2 ≤ F*E := (displacement_pow_le_exp hκ hd 2).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul (by linarith) hLen (Real.sqrt_nonneg _) (by positivity))) hF)
  have hP : (1+d)^2 ≤ 2*(1+F)*E := calc
    _ ≤ 2*(1+d^2) := by nlinarith [sq_nonneg (d-1)]
    _ ≤ 2*(E+F*E) := mul_le_mul_of_nonneg_left (add_le_add hE hD) (by norm_num)
    _ = _ := by ring
  rw [planarSteinerWeight_zero_exact,← ENNReal.ofReal_pow (sq_nonneg _),
    ← pow_mul, referenceUV_torusSteinerWeight,referenceUV_steinerTupleWeight,
    referenceUV_steinerWeight,← ENNReal.ofReal_mul (by unfold C A; positivity)]
  apply ENNReal.ofReal_le_ofReal
  change (1 + diam ((Finset.univ.image y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)))^4 ≤ C*((1+d)^2*E)
  have hY : 1 + diam ((Finset.univ.image y : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ≤ A*(1+d) := by
    have hA : 1 ≤ A := by unfold A; exact le_add_of_nonneg_right (by positivity)
    simpa only [mul_add,mul_one] using add_le_add hA hy
  calc
    _ ≤ A^4*(1+d)^4 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (add_nonneg zero_le_one diam_nonneg) hY _
    _ = A^4*((1+d)^2*(1+d)^2) := by ring
    _ ≤ A^4*((1+d)^2*(2*(1+F)*E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP (sq_nonneg _)) (by positivity)
    _ = _ := by change _ = (A^4*(2*(1+F)))*((1+d)^2*E); ring

/-- The minimizing lift spends a positive torus spatial reserve to pay the
square of the quadratic planar weight. Its prefactor is independent of
both periods and of the UV cutoff. -/
theorem finiteWindow_ordinaryLift_quadraticWeight_sq_le
    (s κ : ℝ) (hs : 0 < s) (hκ : 0 < κ) (f : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Window) (r : ℕ) (hL : 1 ≤ w.L)
      (β : Fin f → Bool × Bool) (hf : Even f) (o : Slots f 0) (M : ℝ≥0∞),
      letI : Fact (0 < w.L) := ⟨w.pos⟩
      letI : Fact (0 < s*w.L) := ⟨mul_pos hs w.pos⟩
      letI : Nonempty (Slots f 0) := ⟨o⟩
      (∀ p : Slots f 0, (∫⁻ x, referenceUV_torusSteinerWeight (s*w.L) κ x
        ∂((lift w r Fin.elim0 β p).torus.map (fun x => s • x)).variation) ≤ M) →
      (∫⁻ x, (referencePlanar_steinerWeight 0 x)^2
        ∂(lift w r Fin.elim0 β o).plane.variation) ≤ ENNReal.ofReal C * M := by
  classical
  let A := 1 + 4*(f : ℝ)^2*s⁻¹
  let C := A^4*(2*(1+((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ)))
  refine ⟨C,by unfold C A; positivity,?_⟩
  intro w r hL β hf o M hM
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let : Fact (0 < s*w.L) := ⟨mul_pos hs w.pos⟩
  let : Nonempty (Slots f 0) := ⟨o⟩
  let S (x : Pos f 0) := s • x
  let W (x : Pos f 0) := referenceUV_torusSteinerWeight (s*w.L) κ x
  have hS : Measurable S := measurable_const_smul _
  have hW : Measurable W := referenceUV_torusSteinerWeight_measurable _ _
  let μ (p : Slots f 0) := (lift w r Fin.elim0 β p).torus
  let U (p : Slots f 0) := (treeLift w.L p (μ p)).map (referenceUV_reanchor o)
  let : Nonempty (Slots f 0) := ⟨o⟩
  let Q (x : Pos f 0) := (referencePlanar_steinerWeight 0 x)^2
  have hQ : Measurable Q := (referencePlanar_steinerWeight_measurable 0).pow_const _
  have hp (p : Slots f 0) : (∫⁻ x, Q x ∂(U p).variation) ≤ ENNReal.ofReal C*M := by
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
    rw [lintegral_map hQ (referenceUV_reanchor_measurable o)]
    have hWrap : referenceUV_wrappedCoefficientReanchor w.L p (μ p) = μ p := by
      simp only [μ,lift,referenceUV_symmetrizeCoefficient,
        referenceUV_wrappedCoefficientReanchor_smul,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
      rw [referenceUV_wrappedMeasure_map_permutations w.L p q t,
        referenceUV_wrappedCoefficientReanchor_comp_of_even w.L hf]
    rw [← hWrap]
    refine (finiteWindowTreeLift_weightedVariation_le_of_best w.L p (μ p)
      (fun x => ENNReal.ofReal C * W (S x))
      (Q ∘ referenceUV_reanchor o)
      (measurable_const.mul (hW.comp hS))
      (hQ.comp (referenceUV_reanchor_measurable o))
      (fun x a ha => liftDiameter_fourth_le_of_best w.L s hs p o κ hκ x a ha)).trans ?_
    change (∫⁻ x, ENNReal.ofReal C * (W ∘ S) x ∂(μ p).variation) ≤ _
    rw [lintegral_const_mul _ (hW.comp hS)]
    apply mul_le_mul' le_rfl
    let T (x : Pos f 0) := s⁻¹ • x
    have hT : Measurable T := measurable_const_smul _
    have hTS : T ∘ S = id := by
      funext x
      change s⁻¹ • s • x = x
      rw [← mul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have hST (x : Pos f 0) : S (T x) = x := by
      change s • s⁻¹ • x = x
      rw [← mul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hμ : μ p = ((μ p).map S).map T := by
      rw [vmap_map _ hS hT, hTS, VectorMeasure.map_id]
    calc
      _ ≤ ∫⁻ x, W (S x) ∂((μ p).map S).variation.map T := by
        apply lintegral_mono' _ le_rfl
        exact (congrArg VectorMeasure.variation hμ).le.trans VectorMeasure.variation_map_le
      _ = ∫⁻ x, W x ∂((μ p).map S).variation := by
        calc
          (∫⁻ x, (W ∘ S) x ∂((μ p).map S).variation.map T) =
              ∫⁻ x, (W ∘ S) (T x) ∂((μ p).map S).variation :=
            lintegral_map (hW.comp hS) hT
          _ = _ := by simp only [Function.comp_apply,hST]
      _ ≤ M := hM p
  have hf₀ : f ≠ 0 := by
    rcases o with i | i
    · exact Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
    · exact i.elim0
  have hfC : (f : ℂ) ≠ 0 := by exact_mod_cast hf₀
  rw [finiteWindowLift_plane_eq_lift_wrapped w r hL Fin.elim0 β o,
    VectorMeasure.variation_smul,lintegral_smul_measure]
  change ‖((f : ℂ)⁻¹)‖ₑ * (∫⁻ x, Q x ∂(∑ p, U p).variation) ≤ _
  rw [enorm_inv hfC]
  simp only [enorm_eq_nnnorm, Complex.nnnorm_natCast, ENNReal.coe_natCast]
  refine (mul_le_mul' le_rfl ((referenceUV_weightedVariation_finsetSum_le Finset.univ U Q).trans
    (Finset.sum_le_sum fun p _ => hp p))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Slots,nsmul_eq_mul,
    Nat.add_zero]
  rw [← mul_assoc,ENNReal.inv_mul_cancel (by exact_mod_cast hf₀) (ENNReal.natCast_ne_top _),one_mul]

private theorem planarQuadraticVariation_tendsto_of_fourthMoment
    {I : Type*} {l : Filter I} [l.NeBot] {f : ℕ} [Nonempty (Slots f 0)]
    (μ : I → VM f 0) (ν : VM f 0) (B : ℝ≥0∞) (hBT : B ≠ ⊤)
    (hconv : Tendsto (fun p => VectorMeasure.etvDist (μ p) ν) l (𝓝 0))
    (hBudget : ∀ᶠ p in l, (∫⁻ x, (referencePlanar_steinerWeight 0 x)^2 ∂(μ p).variation) ≤ B) :
    (∫⁻ x, referencePlanar_steinerWeight 0 x ∂ν.variation) < ⊤ ∧
    Tendsto (fun p => ∫⁻ x, referencePlanar_steinerWeight 0 x ∂(μ p - ν).variation) l (𝓝 0) := by
  let Q (x : Pos f 0) := (referencePlanar_steinerWeight 0 x).toReal
  have hQ : Measurable Q := ENNReal.measurable_toReal.comp (referencePlanar_steinerWeight_measurable 0)
  have hQeq (x : Pos f 0) : ENNReal.ofReal (Q x) = referencePlanar_steinerWeight 0 x := by
    unfold Q
    rw [planarSteinerWeight_zero_exact]
    exact ENNReal.ofReal_toReal ENNReal.ofReal_ne_top
  have hB : ∀ᶠ p in l, (∫⁻ x, ENNReal.ofReal (Q x)^2 ∂(μ p).variation) ≤ B := by
    simpa only [hQeq] using hBudget
  have hν := displacementSq_lintegral_le_of_etvDist μ ν Q hQ B hconv hB
  have hWeighted : Tendsto (fun p => ∫⁻ x, ENNReal.ofReal (Q x) ∂(μ p - ν).variation) l (𝓝 0) := by
    apply packet7C3_weightedVariation_tendsto_of_secondMoment
      (fun p => (μ p - ν).variation) Q hQ (fun _ => ENNReal.toReal_nonneg) (B+B)
      (ENNReal.add_ne_top.mpr ⟨hBT,hBT⟩) hconv
    filter_upwards [hB] with p hp
    exact (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans
      ((lintegral_add_measure _ _ _).trans_le (add_le_add hp hν))
  refine ⟨(lintegral_mono fun x => ?_).trans_lt (lt_of_le_of_lt hν hBT.lt_top), ?_⟩
  · rw [hQeq]
    exact le_self_pow₀ (referencePlanar_steinerWeight_one_le 0 le_rfl x) (by norm_num)
  · simpa only [hQeq] using hWeighted

/-- The ordinary signed seed converges on the cutoff-first physical period
filter in variation against the quadratic diameter weight. -/
theorem finiteWindow_ordinaryLift_quadraticVariation_tendsto
    (D : AdaptedInfraredCutoffData) (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
    (β : Fin f → Bool × Bool) :
    let s := packet7InitialRadius D / 2
    let Side := {L : ℝ // max 1 s⁻¹ ≤ L}
    let l := (atTop : Filter Side).curry (atTop : Filter ℕ)
    let w (p : Side × ℕ) : Window :=
      ⟨D,p.1.val,zero_lt_one.trans_le ((le_max_left _ _).trans p.1.property),p.2⟩
    ∃ V : Slots f 0 → VM f 0, (∀ o, IsFiniteMeasure (V o).variation) ∧
      ∀ o : Slots f 0,
        let ν := ((f : ℕ) : ℂ)⁻¹ • ∑ k, (V k).map (referenceUV_reanchor o)
        let μ (p : Side × ℕ) := (lift (w p) r Fin.elim0 β o).plane
        (∫⁻ x, referencePlanar_steinerWeight 0 x ∂ν.variation) < ⊤ ∧
        Tendsto (fun p => ∫⁻ x, referencePlanar_steinerWeight 0 x ∂(μ p - ν).variation) l (𝓝 0) := by
  classical
  intro s Side l w
  obtain ⟨V,hFin,H⟩ := finiteWindow_ordinaryLift_tendsto_etvDist D r f hr hf he β
  refine ⟨V,hFin,fun o => ?_⟩
  dsimp only
  let ν : VM f 0 := ((f : ℕ) : ℂ)⁻¹ • ∑ k, (V k).map (referenceUV_reanchor o)
  let μ (p : Side × ℕ) := (lift (w p) r Fin.elim0 β o).plane
  let : Nonempty (Slots f 0) := ⟨o⟩
  have hs : 0 < s := packet7InitialRadius_half_pos D
  obtain ⟨κ,hκ,γ,hγ,C,_,hMass⟩ := finiteWindow_ordinarySeedMass_tail_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs) 1 one_pos
  obtain ⟨A,_,hLift⟩ := finiteWindow_ordinaryLift_quadraticWeight_sq_le s κ hs hκ f
  let e := ENNReal.ofReal (γ^r)
  let b := (packet7C3Parameters D).sqrtDisc
  let M := ‖(-(s / b)) ^ ((4*r-f)/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))‖ₑ * ENNReal.ofReal C / e
  let B := ENNReal.ofReal A * M
  have he₀ : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hγ r)).ne'
  have heT : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBT : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.div_ne_top (ENNReal.mul_ne_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) he₀)
  have hSide : Tendsto (fun L : Side => L.val) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro a
    let L₀ : Side := ⟨max (max 1 s⁻¹) a, le_max_left _ _⟩
    exact (eventually_ge_atTop L₀).mono fun _ h => (le_max_right _ _).trans h
  let : Nonempty Side := ⟨⟨_,le_rfl⟩⟩
  have : IsDirectedOrder Side := ⟨fun a b =>
    ⟨⟨max a.val b.val,a.property.trans (le_max_left _ _)⟩,le_max_left _ _,le_max_right _ _⟩⟩
  let : l.NeBot := by
    apply Filter.neBot_iff.2
    intro h
    have hh : ∀ᶠ _ : Side × ℕ in l, False := by rw [h]; simp
    exact (eventually_curry_iff.mp hh).exists.choose_spec.exists.choose_spec
  have hBudget : ∀ᶠ p in l, (∫⁻ x, (referencePlanar_steinerWeight 0 x)^2 ∂(μ p).variation) ≤ B := by
    refine eventually_curry_iff.mpr ?_
    filter_upwards [hSide.eventually (hMass D (mem_singleton s))] with L hL
    filter_upwards [hL (w (L,0)).pos] with N hN
    apply hLift (w (L,N)) r ((le_max_left _ _).trans L.property) β he o M
    intro p
    apply (ENNReal.le_div_iff_mul_le (Or.inl he₀) (Or.inl heT)).mpr
    rw [mul_comm]
    simpa only [one_pow,one_mul] using hN r f hr hf he β p
  exact planarQuadraticVariation_tendsto_of_fourthMoment μ ν B hBT (H o) hBudget

/-- On each sufficiently large fixed physical period, one cutoff limit
has finite dilated Steiner mass and quadratic weighted convergence. -/
theorem finiteWindow_ordinaryLift_cutoff_quadraticVariation_tail
    (D : AdaptedInfraredCutoffData) :
    ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L)
      (hSize : 1 ≤ (packet7InitialRadius D/2)*L)
      (r f : ℕ) (hr : 0 < r) (hf : 2 ≤ f) (he : Even f)
      (β : Fin f → Bool × Bool) (o : Slots f 0),
      let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
      ∃ ν : VM f 0, (∀ κ a : ℝ, (∫⁻ x, referencePlanar_steinerWeight κ (a • x)
        ∂ν.variation) < ⊤) ∧
        Tendsto (fun N => ∫⁻ x, referencePlanar_steinerWeight 0 x
          ∂((lift (w N) r Fin.elim0 β o).plane - ν).variation) atTop (𝓝 0) := by
  let s := packet7InitialRadius D/2
  have hs : 0 < s := packet7InitialRadius_half_pos D
  obtain ⟨κ,hκ,γ,hγ,C,_,hMass⟩ := finiteWindow_ordinarySeedMass_tail_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs) 1 one_pos
  filter_upwards [hMass D (mem_singleton s)] with L hMassL
  intro hL hSize r f hr hf he β o w
  let : Nonempty (Slots f 0) := ⟨o⟩
  obtain ⟨ν,hν,hCut⟩ := finiteWindow_ordinaryLift_cutoff_tendsto_with_planarMass
    D hL hSize r f hr hf he β o
  obtain ⟨A,_,hLift⟩ := finiteWindow_ordinaryLift_quadraticWeight_sq_le s κ hs hκ f
  refine ⟨ν,hν,?_⟩
  let μ (N : ℕ) := (lift (w N) r Fin.elim0 β o).plane
  let e := ENNReal.ofReal (γ^r)
  let b := (packet7C3Parameters D).sqrtDisc
  let M := ‖(-(s / b)) ^ ((4*r-f)/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))‖ₑ * ENNReal.ofReal C / e
  have he₀ : e ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hγ r)).ne'
  have heT : e ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (planarQuadraticVariation_tendsto_of_fourthMoment μ ν (ENNReal.ofReal A * M)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.div_ne_top (ENNReal.mul_ne_top (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top) he₀)) hCut ?_).2
  filter_upwards [hMassL (zero_lt_one.trans_le hL)] with N hN
  apply hLift (w N) r hL β he o M
  intro p
  apply (ENNReal.le_div_iff_mul_le (Or.inl he₀) (Or.inl heT)).mpr
  rw [mul_comm]
  simpa only [one_pow,one_mul] using hN r f hr hf he β p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
