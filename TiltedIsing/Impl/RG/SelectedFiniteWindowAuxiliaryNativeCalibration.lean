-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryDilation
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBalance
import TiltedIsing.Impl.RG.SelectedFiniteWindowWrappedDilation
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftReadout
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftTuplePeriod
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftPrice
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticBudget
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Exact native normalization of a positive auxiliary word -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- On a balanced bare row, the fast covariance and exterior probe
dilation signs cancel. The surviving scalar is the native normalized
coupling monomial and the single incoming field divisor. -/
theorem auxiliaryPositiveBareWordFactor_mul_dilation
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ) (k n : ℕ)
    (β : Fin (2*(k+1)) → Bool × Bool) (hβ : ReferenceUVColourBalanced β)
    (hdeg : k+1 ≤ 2*(n+1)) :
    let s := packet7InitialRadius D/2
    let Q := packet7C3Parameters D
    let r := n+1
    let d : ℝ := (-(s/Q.sqrtDisc))^((4*r-2*(k+1))/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))
    auxiliaryPositiveBareWordFactor D g z k n β * (d : ℂ) =
      (1+z)⁻¹^(k+1) * ((g : ℂ) / (Q.discriminant : ℂ))^r := by
  classical
  intro s Q r d
  let m := k+1
  let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
  let S := (s : ℂ)
  let B := (Q.sqrtDisc : ℂ)
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hB : B ≠ 0 := Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne'
  have hArea : a^2 * S^3 = B⁻¹ := fieldAreaNormalization Q hs
  have hnt : (Finset.univ.filter (fun i => ¬ (β i).2 = true)).card =
      referenceUV_colourCount β false := by
    unfold referenceUV_colourCount
    rfl
  have hCard : referenceUV_colourCount β true + referenceUV_colourCount β false = 2*m := by
    rw [← hnt]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i => (β i).2 = true)).trans (by simp [m])
  have hT : referenceUV_colourCount β true = m := by
    have h : referenceUV_colourCount β true = referenceUV_colourCount β false := hβ
    omega
  have hF : referenceUV_colourCount β false = m := by omega
  have hProduct :
      (∏ i, (S^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹)) =
        (-((S^2)⁻¹ * a⁻¹))^m * ((S^2)⁻¹*a⁻¹)^m := by
    simp only [mul_ite, mul_neg]
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
    change (-((S^2)⁻¹*a⁻¹))^(referenceUV_colourCount β true) *
      ((S^2)⁻¹*a⁻¹)^((Finset.univ.filter (fun i => ¬ (β i).2 = true)).card) = _
    rw [hT,hnt,hF]
  have hPair : (-((S^2)⁻¹ * a⁻¹) * ((S^2)⁻¹*a⁻¹))⁻¹ = -(S/B) := by
    rw [neg_mul,inv_neg,←pow_two,←inv_pow,mul_inv_rev,inv_inv,inv_inv,mul_pow,←pow_mul]
    have he : a^2 * S^4 = S/B := by
      rw [show (4 : ℕ) = 3+1 by decide,pow_add,pow_one,← mul_assoc,hArea,div_eq_mul_inv,mul_comm]
    exact congrArg Neg.neg he
  have hPrice : (∏ i, (S^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹))⁻¹ = (-(S/B))^m := by
    rw [hProduct,←mul_pow,←inv_pow,hPair]
  have hfast : (4*r-2*m)/2 = 2*r-m := by dsimp [r,m]; omega
  have hpow : m+(2*r-m) = 2*r := Nat.add_sub_of_le hdeg
  have hLast : 2*r-1+1 = 2*r := by dsimp [r]; omega
  have hDisc : B^2 = (Q.discriminant : ℂ) := by
    change ((Q.sqrtDisc : ℝ) : ℂ)^2 = (Q.discriminant : ℂ)
    exact_mod_cast Q.sqrtDisc_sq
  have he : (S^2)⁻¹ * (-(S/B))^m *
      ((-(S/B))^(2*r-m) * ((S^2)^r * (S⁻¹^2)^(2*r-1))) = (B^2)⁻¹^r := by
    rw [show (S^2)⁻¹ * (-(S/B))^m *
        ((-(S/B))^(2*r-m) * ((S^2)^r * (S⁻¹^2)^(2*r-1))) =
        (-(S/B))^(m+(2*r-m)) * ((S^2)⁻¹ * ((S^2)^r * (S⁻¹^2)^(2*r-1))) by
      rw [pow_add]; ring, hpow, pow_mul, neg_sq, div_pow]
    have hsPow : (S^2)^(2*r-1) * S^2 = (S^2)^(2*r) := by
      rw [← pow_succ,hLast]
    rw [show (S⁻¹^2)^(2*r-1) = ((S^2)^(2*r-1))⁻¹ by rw [inv_pow,inv_pow]]
    rw [div_eq_mul_inv, ← inv_pow]
    have hScale : (S^2)^r * (S^2)^r * (S^2)⁻¹ * ((S^2)^(2*r-1))⁻¹ = 1 := by
      rw [← pow_add,← two_mul, mul_assoc, ← mul_inv_rev, hsPow,
        mul_inv_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hS))]
    calc
      _ = (B^2)⁻¹^r * ((S^2)^r * (S^2)^r * (S^2)⁻¹ * ((S^2)^(2*r-1))⁻¹) := by ring
      _ = _ := by rw [hScale,mul_one,inv_pow B 2]
  change ((S^2)⁻¹ * (∏ i, (S^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹))⁻¹ *
    (1+z)⁻¹^m * (g : ℂ)^r) * (d : ℂ) = _
  rw [hPrice, div_pow, ← hDisc]
  have hd : (d : ℂ) = (-(S/B))^(2*r-m) * ((S^2)^r * (S⁻¹^2)^(2*r-1)) := by
    unfold d
    push_cast
    rw [hfast]
  rw [hd, show ∀ A C F G K : ℂ, (A*C*F*G)*K = F*G*(A*C*K) by
    intro _ _ _ _ _; ring, he, inv_pow (B^2), div_eq_mul_inv]
  ring

private theorem nativeUVC3TopCoefficient_eq_zero_of_unbalanced
    {f : ℕ} (T s : ℝ) [Fact (0 < T)] (hT : 0 < T) (hs : 0 < s)
    (top : NativeUVC3TopDilation) (M r : ℕ)
    (β : Fin f → Bool × Bool) (hb : ¬ ReferenceUVColourBalanced β) (o : Slots f 0) :
    nativeUVC3TopCoefficient T s hT hs top 0 M r Fin.elim0 β o = 0 := by
  classical
  have hOrd (π : Equiv.Perm (Fin f)) (χ : Fin 0 → Bool) (j : Slots f 0) :
      nativeUVC3TopOrderedCoefficient (r := r) T hT (nativeUVTorusPotential T s hT hs)
        top 0 M χ (β ∘ π) j = 0 := by
    have he : Finset.univ.filter (fun S : {S // S ∈ referenceUV_bareSelections r 0 f} =>
        referenceUV_bareRetainedWord χ S = β ∘ π) = ∅ := by
      apply Finset.filter_false_of_mem
      intro S _ hS
      have hBal := referenceUV_bareRetainedWord_balanced χ S
      rw [hS, referenceUV_colourBalanced_comp_perm] at hBal
      exact hb hBal
    simp only [nativeUVC3TopOrderedCoefficient,he,Finset.sum_empty,smul_zero]
  unfold nativeUVC3TopCoefficient referenceUV_symmetrizeCoefficient
  simp only [Nat.cast_zero,hOrd,VectorMeasure.map_zero,smul_zero,
    Finset.sum_const_zero]

/-- Before minimizing lifts, the calibrated positive auxiliary word on the
physical torus is the literal native C.3 cutoff coefficient in the same
incoming units. The signed identity includes colours outside the balanced
support, where the native coefficient vanishes. -/
theorem finiteWindow_auxiliaryPositiveTorusWord_eq_nativeCutoff
    (w : Window) (g : ℝ) (z : ℂ) (k n : ℕ) (hdeg : k+1 ≤ 2*(n+1))
    (β : Fin (2*(k+1)) → Bool × Bool) (o : Slots (2*(k+1)) 0)
    (j : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hSize : 1 ≤ (packet7InitialRadius w.D/2)*w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + j + 1)
    (hj : (2 : ℝ)^j ≤ packet7InitialRadius w.D/2)
    (htop : ∀ l, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) l =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D/2)*w.L) top M l) :
    let s := packet7InitialRadius w.D/2
    let T := s*w.L
    let hs := packet7InitialRadius_half_pos w.D
    let hT := mul_pos hs w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    auxiliaryPositiveBareWordFactor w.D g z k n β •
      ((lift w (n+1) Fin.elim0 β o).torus.map (fun x => s • x)) =
      ((1+z)⁻¹^(k+1) * ((g : ℂ) / ((packet7C3Parameters w.D).discriminant : ℂ))^(n+1)) •
        nativeUVC3TopCoefficient T s hT hs top 0 M (n+1) Fin.elim0 β o := by
  classical
  intro s T hs hT
  letI : Fact (0 < T) := ⟨hT⟩
  rw [finiteWindow_ordinaryTorus_map_smul w (n+1) (Nat.succ_pos _) (even_two_mul _) β o j top M
    hM hL hSize hN hj htop]
  by_cases hb : ReferenceUVColourBalanced β
  · rw [vreal_smul_eq, smul_smul]
    congr 1
    exact auxiliaryPositiveBareWordFactor_mul_dilation w.D g z k n β hb hdeg
  · rw [nativeUVC3TopCoefficient_eq_zero_of_unbalanced T s hT hs top M (n+1) β hb o,
      smul_zero,smul_zero,smul_zero]

/-- At equal physical and auxiliary periods the actual signed planar
word wraps to the calibrated native word at the selected cutoff. -/
theorem finiteWindow_auxiliaryPositiveWord_wrapped_eq_nativeCutoff
    (w : Window) (g : ℝ) (z : ℂ) (k n : ℕ)
    (β : Fin (2*(k+1)) → Bool × Bool)
    (j : ℤ) (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (hL : 1 ≤ w.L) (hSize : 1 ≤ (packet7InitialRadius w.D/2)*w.L)
    (hN : (w.M : ℤ) = (M : ℤ) + j + 1)
    (hj : (2 : ℝ)^j ≤ packet7InitialRadius w.D/2)
    (htop : ∀ l, (packet7C3Parameters w.D).uvCutoff w.L (w.M : ℤ) l =
      nativeUVC3TopCutoff ((packet7InitialRadius w.D/2)*w.L) top M l) :
    let s := packet7InitialRadius w.D/2
    let T := s*w.L
    let hs := packet7InitialRadius_half_pos w.D
    let hT := mul_pos hs w.pos
    letI : Fact (0 < T) := ⟨hT⟩
    let o : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
    referenceUV_wrappedCoefficientReanchor T o
      (auxiliaryCompensatedMeasure w g T z (.inl ⟨k,n,β⟩)) =
      ((1+z)⁻¹^(k+1) * ((g : ℂ) / ((packet7C3Parameters w.D).discriminant : ℂ))^(n+1)) •
        nativeUVC3TopCoefficient T s hT hs top 0 M (n+1) Fin.elim0 β o := by
  intro s T hs hT o
  let : Fact (0 < w.L) := ⟨w.pos⟩
  let : Fact (0 < T) := ⟨hT⟩
  let V := (lift w (n+1) Fin.elim0 β o).plane
  change referenceUV_wrappedCoefficientReanchor T o
    (auxiliaryPositiveBareWordFactor w.D g z k n β • V.map (fun x => s • x)) = _
  by_cases hdeg : k+1 ≤ 2*(n+1)
  · rw [referenceUV_wrappedCoefficientReanchor_smul,
      ← finiteWindow_wrappedCoefficient_map_smul w.L s hs o V]
    rw [show referenceUV_wrappedCoefficientReanchor w.L o V =
      (lift w (n+1) Fin.elim0 β o).torus from
      finiteWindow_lift_wrappedProjection w (n+1) Fin.elim0 β o hL (even_two_mul _)]
    exact finiteWindow_auxiliaryPositiveTorusWord_eq_nativeCutoff w g z k n hdeg β o
      j top M hM hL hSize hN hj htop
  · have hV : V = 0 := finiteWindow_ordinaryLift_eq_zero_of_degree_gt w (n+1) (by omega) β o
    have hNative := nativeUVC3TopCoefficient_eq_zero_of_bareDegree_lt
      (show 4*(n+1)+2*0 < 2*(k+1) by omega) T s hT hs top 0 M Fin.elim0 β o
    simp [hV,hNative]

private theorem etvDist_wrap_smul_le {f q : ℕ} (T : ℝ) [Fact (0 < T)]
    (o : Slots f q) (a : ℂ) (U V : VM f q) :
    VectorMeasure.etvDist (referenceUV_wrappedCoefficientReanchor T o (a • U))
      (referenceUV_wrappedCoefficientReanchor T o (a • V)) ≤ ‖a‖ₑ * VectorMeasure.etvDist U V := by
  unfold VectorMeasure.etvDist
  rw [← map_sub, ← smul_sub, referenceUV_wrappedCoefficientReanchor_smul, VectorMeasure.variation_smul]
  change ‖a‖ₑ * (referenceUV_wrappedCoefficientReanchor T o (U-V)).variation univ ≤ _
  apply mul_le_mul' le_rfl
  refine (referenceUV_wrappedCoefficientReanchor_variation_le T o (U-V) univ).trans_eq ?_
  rw [Measure.map_apply (referenceUV_wrapReanchor_measurable T o) MeasurableSet.univ,preimage_univ]

/-- At a fixed physical period, the signed cutoff limit of the lifted
bare word wraps to the cutoff limit of the calibrated native word. -/
theorem finiteWindow_auxiliaryPositiveWord_cutoff_wrap_eq_of_nativeOrderLimit
    (D : AdaptedInfraredCutoffData) {L : ℝ}
    (hL : 1 ≤ L) (hSize : 1 ≤ (packet7InitialRadius D/2)*L)
    (g : ℝ) (z : ℂ) (k n : ℕ)
    (β : Fin (2*(k+1)) → Bool × Bool)
    (U : VM (2*(k+1)) 0) :
    let s := packet7InitialRadius D/2
    let T := s*L
    let hs := packet7InitialRadius_half_pos D
    let hT := zero_lt_one.trans_le hSize
    letI : Fact (0 < T) := ⟨hT⟩
    let o : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
    (∀ top, Tendsto (fun M => VectorMeasure.etvDist
      (nativeUVC3TopCoefficient T s hT hs top 0 M (n+1) Fin.elim0 β o) U)
      atTop (𝓝 0)) →
    ∃ ν : VM (2*(k+1)) 0,
      (∀ κ u : ℝ, (∫⁻ x, referencePlanar_steinerWeight κ (u • x) ∂ν.variation) < ⊤) ∧
      Tendsto (fun N => VectorMeasure.etvDist
        (lift ⟨D,L,zero_lt_one.trans_le hL,N⟩ (n+1) Fin.elim0 β o).plane ν) atTop (𝓝 0) ∧
      referenceUV_wrappedCoefficientReanchor T o
        (auxiliaryPositiveBareWordFactor D g z k n β • ν.map (fun x => s • x)) =
        ((1+z)⁻¹^(k+1) * ((g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))^(n+1)) • U := by
  intro s T hs hT o hNative
  let : Fact (0 < T) := ⟨hT⟩
  let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
  let μ (N : ℕ) := (lift (w N) (n+1) Fin.elim0 β o).plane
  obtain ⟨ν,hν,hνLimit⟩ := finiteWindow_ordinaryLift_cutoff_tendsto_with_planarMass
    D hL hSize (n+1) (2*(k+1)) (Nat.succ_pos _) (by omega) (even_two_mul _) β o
  refine ⟨ν,hν,hνLimit,?_⟩
  let S (x : Pos (2*(k+1)) 0) := s • x
  have hS : Measurable S := measurable_const_smul _
  let a := auxiliaryPositiveBareWordFactor D g z k n β
  let b := (1+z)⁻¹^(k+1) * ((g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))^(n+1)
  let F (V : VM (2*(k+1)) 0) := referenceUV_wrappedCoefficientReanchor T o (a • V.map S)
  obtain ⟨_,j,hj,top,htop⟩ := packet7C3_selectedTopCarrier D
  let N (M : ℕ) := ((M : ℤ)-j-1).toNat
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [eventually_ge_atTop ((M:ℤ)+j+1).toNat] with R hR
    dsimp [N]
    omega
  let C (M : ℕ) := nativeUVC3TopCoefficient T s hT hs top 0 M (n+1) Fin.elim0 β o
  have hExact : ∀ᶠ M in atTop, F (μ M) = b • C (N M) := by
    filter_upwards [eventually_ge_atTop (j+2).toNat] with M hM
    have hN₀ : 1 ≤ N M := by dsimp [N]; omega
    have hN₁ : (M : ℤ) = (N M : ℤ)+j+1 := by dsimp [N]; omega
    change referenceUV_wrappedCoefficientReanchor T o
      (a • (lift (w M) (n+1) Fin.elim0 β o).plane.map S) = _
    change referenceUV_wrappedCoefficientReanchor T o
      (auxiliaryCompensatedMeasure (w M) g T z (.inl ⟨k,n,β⟩)) = _
    exact finiteWindow_auxiliaryPositiveWord_wrapped_eq_nativeCutoff (w M) g z k n β
      j top (N M) hN₀ hL hSize hN₁ hj (fun l => by
        change (packet7C3Parameters D).uvCutoff L (M : ℤ) l = _
        rw [hN₁]
        exact htop L (w M).pos (N M) l)
  have hA : Tendsto (fun M => VectorMeasure.etvDist (F (μ M)) (F ν)) atTop (𝓝 0) := by
    have hBound := ENNReal.Tendsto.const_mul hνLimit (a := ‖a‖ₑ) (Or.inr enorm_lt_top.ne)
    rw [mul_zero] at hBound
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hBound (fun _ => zero_le) fun M => ?_
    exact (etvDist_wrap_smul_le T o a ((μ M).map S) (ν.map S)).trans
      (mul_le_mul' le_rfl (etvDist_map_le_of_measurable S hS (μ M) ν))
  have hB : Tendsto (fun M => VectorMeasure.etvDist (F (μ M)) (b • U)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul ((hNative top).comp hN) (a := ‖b‖ₑ) (Or.inr enorm_lt_top.ne)
    rw [mul_zero] at h
    refine h.congr' (hExact.mono fun M hM => ?_)
    change ‖b‖ₑ * VectorMeasure.etvDist (C (N M)) U = VectorMeasure.etvDist (F (μ M)) (b • U)
    rw [hM,VectorMeasure.etvDist, VectorMeasure.etvDist, ← smul_sub,
      VectorMeasure.variation_smul]
    rfl
  have h := hA.add hB
  rw [zero_add] at h
  apply (VectorMeasure.etvDist_eq_zero_iff _ _).mp
  exact le_antisymm (ge_of_tendsto h (Eventually.of_forall fun M => by
    rw [VectorMeasure.etvDist_comm (F (μ M)) (F ν)]
    exact VectorMeasure.etvDist_triangle _ _ _)) zero_le

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
