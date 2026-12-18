-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticContinuation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedPeriod
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCompensation
import all TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients

/-! # Auxiliary period removal before varying the physical seed -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem weightedVariation_smul_sub_le
    {X : Type*} [MeasurableSpace X] (W : X → ℝ≥0∞)
    (U V : VectorMeasure X ℂ) (a b : ℂ) :
    (∫⁻ x, W x ∂(a • U - b • V).variation) ≤
      ‖a‖ₑ * (∫⁻ x, W x ∂(U-V).variation) + ‖a-b‖ₑ * (∫⁻ x, W x ∂V.variation) := by
  have he : a • U - b • V = a • (U-V) + (a-b) • V := by rw [smul_sub, sub_smul]; abel
  rw [he]
  refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq ?_
  rw [lintegral_add_measure, VectorMeasure.variation_smul, VectorMeasure.variation_smul,
    lintegral_smul_measure, lintegral_smul_measure]
  rfl

private theorem disk_one_add_ne_zero {z : ℂ} (hz : ‖z‖ < 1/4) : 1+z ≠ 0 := by
  intro h
  have h₁ := congrArg norm (eq_neg_of_add_eq_zero_right h)
  simp only [norm_neg,norm_one] at h₁
  linarith

private theorem compensatedWord_weightedPerturbation
    (D : AdaptedInfraredCutoffData) (g : ℝ) {I : Type*} (l : Filter I)
    (Z : I → ℂ) (z : ℂ) (hz : ‖z‖ < 1/4) (hZ : Tendsto Z l (𝓝 z))
    (U : I → ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0)
    (V : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0)
    (q : AuxiliaryCompensatedWord)
    (hV : ∀ k n β, (∫⁻ x, referencePlanar_steinerWeight 0 x ∂(V k n β).variation) < ⊤)
    (hCut : ∀ k n β, Tendsto (fun i => ∫⁻ x, referencePlanar_steinerWeight 0 x
      ∂(U i k n β - V k n β).variation) l (𝓝 0)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∃ e : I → ℝ≥0∞, Tendsto e l (𝓝 0) ∧
      ∀ i T, ∀ [Fact (0 < T)],
      let α := auxiliaryCompensatedLimitMeasure D g T (Z i) (U i) q
      let ω := auxiliaryCompensatedLimitMeasure D g T z V q
      (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂ω.variation) ≤ C ∧
        (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂(α-ω).variation) ≤ e i := by
  have hζ := disk_one_add_ne_zero hz
  cases q with
  | inl q =>
    obtain ⟨k,n,β⟩ := q
    let : Nonempty (Slots (2*(k+1)) 0) := ⟨.inl ⟨0,by omega⟩⟩
    let a (i : I) := auxiliaryPositiveBareWordFactor D g (Z i) k n β
    let b := auxiliaryPositiveBareWordFactor D g z k n β
    let M := ∫⁻ x, referencePlanar_steinerWeight 0 x ∂(V k n β).variation
    let E (i : I) := ∫⁻ x, referencePlanar_steinerWeight 0 x ∂(U i k n β - V k n β).variation
    have ha : Tendsto a l (𝓝 b) := by
      unfold a b auxiliaryPositiveBareWordFactor
      exact (tendsto_const_nhds.mul (((tendsto_const_nhds.add hZ).inv₀ hζ).pow _)).mul
        tendsto_const_nhds
    have hM := hV k n β
    have hd : Tendsto (fun i => ‖a i-b‖ₑ) l (𝓝 0) := by
      simpa only [sub_self,enorm_zero] using (ha.sub (tendsto_const_nhds : Tendsto (fun _ : I => b) l (𝓝 b))).enorm
    have hA : Tendsto (fun i => ‖a i‖ₑ * E i) l (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.mul
        ha.enorm (Or.inr ENNReal.zero_ne_top) (hCut k n β) (Or.inr enorm_lt_top.ne)
    have hB : Tendsto (fun i => ‖a i-b‖ₑ * M) l (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hd (Or.inr hM.ne)
    refine ⟨‖b‖ₑ*M,ENNReal.mul_lt_top enorm_lt_top hM,_,by simpa only [zero_add] using hA.add hB,?_⟩
    intro i T _
    let W (x : Pos (2*(k+1)) 0) := referenceUV_torusSteinerWeight T 0 x
    have hW (x : Pos (2*(k+1)) 0) : W x ≤ referencePlanar_steinerWeight 0 x :=
      referencePlanar_torusSteinerWeight_le_planar T 0 le_rfl x
    change (∫⁻ x, W x ∂(b • V k n β).variation) ≤ _ ∧
      (∫⁻ x, W x ∂(a i • U i k n β - b • V k n β).variation) ≤ _
    refine ⟨?_, (weightedVariation_smul_sub_le W _ _ _ _).trans ?_⟩
    · rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      exact mul_le_mul' le_rfl (lintegral_mono hW)
    · exact add_le_add (mul_le_mul' le_rfl (lintegral_mono hW))
        (mul_le_mul' le_rfl (lintegral_mono hW))
  | inr v =>
    let s := packet7InitialRadius D/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
    let K (T : ℝ) := nativeCenteredC3KineticCoefficient Q s T 0 1 a v
    let b (t : ℂ) := (-(1+t)⁻¹)*t
    obtain ⟨C,κ,_,hκ,H⟩ := nativeCenteredC3KineticCoefficient_weightedMass Q
    let M := ENNReal.ofReal (C*2)
    have hM : M < ⊤ := ENNReal.ofReal_lt_top
    have hM' (T : ℝ) [Fact (0 < T)] :
        (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂(K T).variation) ≤ M := by
      refine (lintegral_mono (torusZeroSteinerWeight_twoSlot_le_edge T κ hκ.le)).trans ?_
      simpa only [K,M,pow_zero,div_one,norm_one,mul_one] using
        H Q rfl s T (packet7InitialRadius_half_pos D) Fact.out 0 1 v
    have hb : Tendsto (fun i => b (Z i)) l (𝓝 (b z)) :=
      ((tendsto_const_nhds.add hZ).inv₀ hζ).neg.mul hZ
    have hd : Tendsto (fun i => ‖b (Z i)-b z‖ₑ) l (𝓝 0) := by
      simpa only [sub_self,enorm_zero] using (hb.sub (tendsto_const_nhds : Tendsto (fun _ : I => b z) l (𝓝 (b z)))).enorm
    have hE : Tendsto (fun i => ‖b (Z i)-b z‖ₑ * M) l (𝓝 0) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hd (Or.inr hM.ne)
    refine ⟨‖b z‖ₑ*M,ENNReal.mul_lt_top enorm_lt_top hM,_,hE,?_⟩
    intro i T _
    let W (x : Pos 2 0) := referenceUV_torusSteinerWeight T 0 x
    have hEq (t : ℂ) : auxiliaryCompensatedLimitMeasure D g T t V (.inr v) = b t • K T := by
      change (-(1+t)⁻¹) • nativeCenteredC3KineticCoefficient Q s T 0 t a v = _
      rw [centeredC3KineticCoefficient_linear,smul_smul]
    have hEqU : auxiliaryCompensatedLimitMeasure D g T (Z i) (U i) (.inr v) =
        auxiliaryCompensatedLimitMeasure D g T (Z i) V (.inr v) := rfl
    dsimp only
    rw [hEqU,hEq (Z i),hEq z]
    constructor
    · change (∫⁻ x, W x ∂(b z • K T).variation) ≤ _
      rw [VectorMeasure.variation_smul,lintegral_smul_measure]
      exact mul_le_mul' le_rfl (hM' T)
    · change (∫⁻ x, W x ∂(b (Z i) • K T - b z • K T).variation) ≤ _
      rw [← sub_smul,VectorMeasure.variation_smul,lintegral_smul_measure]
      exact mul_le_mul' le_rfl (hM' T)

/-- Removing the auxiliary period gives a signed tuple limit that
continues through the physical seed limit in quadratic variation. -/
theorem selectedAuxiliaryCompensatedTuple_periodFirst_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ)
    {I : Type*} (l : Filter I) [l.NeBot] (Z : I → ℂ) (z : ℂ)
    (hz : ‖z‖ < 1/4) (hZ : Tendsto Z l (𝓝 z))
    (U : I → ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0)
    (V : ∀ k : ℕ, ℕ → (Fin (2*(k+1)) → Bool × Bool) → VM (2*(k+1)) 0)
    (hU : ∀ᶠ a in l, ∀ k n β κ, (∫⁻ x, referencePlanar_steinerWeight κ x
      ∂(U a k n β).variation) < ⊤)
    (hV : ∀ k n β, (∫⁻ x, referencePlanar_steinerWeight 0 x ∂(V k n β).variation) < ⊤)
    (hCut : ∀ k n β, Tendsto (fun i => ∫⁻ x, referencePlanar_steinerWeight 0 x
      ∂(U i k n β - V k n β).variation) l (𝓝 0))
    (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let BSide := {B : ℝ // 0 < B}
    let m : Filter BSide := comap Subtype.val atTop
    let β k := auxiliaryCompensatedColors (p k)
    let F (a : I) (B : BSide) := selectedAuxiliaryBareWordKineticRead D B (Z a) β
      (fun k => auxiliaryCompensatedLimitMeasure D g (c/2*B.val) (Z a) (U a) (p k))
    let F₀ (B : BSide) := selectedAuxiliaryBareWordKineticRead D B z β
      (fun k => auxiliaryCompensatedLimitMeasure D g (c/2*B.val) z V (p k))
    ∃ L : I → ℂ, ∃ v : ℂ, (∀ᶠ a in l, Tendsto (F a) m (𝓝 (L a))) ∧
      Tendsto F₀ m (𝓝 v) ∧ Tendsto L l (𝓝 v) := by
  classical
  intro D c BSide m β F F₀
  let : m.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨R,hR⟩ := mem_atTop_sets.mp ht
    exact ⟨⟨max 1 R,zero_lt_one.trans_le (le_max_left _ _)⟩,hR _ (le_max_right _ _)⟩
  let L (a : I) := limUnder m (F a)
  have hAux : ∀ᶠ a in l, Tendsto (F a) m (𝓝 (L a)) := by
    filter_upwards [hU,hZ.norm.eventually (gt_mem_nhds hz)] with a ha hza
    obtain ⟨v,hv⟩ := selectedAuxiliaryCompensatedTuple_period_tendsto P i g (Z a) hza (U a) ha r p
    change Tendsto (F a) m (𝓝 v) at hv
    rw [show L a = v from hv.limUnder_eq]
    exact hv
  choose C hC e he H using fun k => compensatedWord_weightedPerturbation D g l Z z hz hZ
    U V (p k) hV hCut
  let A := 1+∑ k, C k
  have hA : A < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
    ENNReal.sum_lt_top.mpr (fun k _ => hC k)⟩
  let f k := auxiliaryCompensatedDegree (p k)
  have hf k : Even (f k) := by
    change Even (auxiliaryCompensatedDegree (p k))
    cases p k <;> simp [auxiliaryCompensatedDegree,even_two_mul]
  have hp k : 0 < f k := by
    change 0 < auxiliaryCompensatedDegree (p k)
    cases p k <;> simp [auxiliaryCompensatedDegree]
  let X (a : I) (B : BSide) k :=
    auxiliaryCompensatedLimitMeasure D g (c/2*B.val) (Z a) (U a) (p k)
  let Y (B : BSide) k := auxiliaryCompensatedLimitMeasure D g (c/2*B.val) z V (p k)
  let price (B : BSide) {d : ℕ} (X : VM d 0) :=
    letI : Fact (0 < c/2*B.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
    ∫⁻ x, referenceUV_torusSteinerWeight (c/2*B.val) 0 x ∂X.variation
  have hSmall : ∀ᶠ a in l, ∀ k, e k a ≤ 1 := by
    refine eventually_all.mpr fun k => ?_
    exact ((he k).eventually_lt_const (show 0 < (1 : ℝ≥0∞) by norm_num)).mono fun _ h => h.le
  have hMass : ∀ᶠ q : I × BSide in l.curry m,
      ∀ k, price q.2 (X q.1 q.2 k) ≤ A ∧ price q.2 (Y q.2 k) ≤ A := by
    refine eventually_curry_iff.mpr (hSmall.mono fun a ha => Eventually.of_forall fun B k => ?_)
    let : Fact (0 < c/2*B.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
    have h := H k a (c/2*B.val)
    have hCA : C k ≤ ∑ j, C j := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ k)
    refine ⟨?_,h.1.trans (hCA.trans (le_add_of_nonneg_left zero_le))⟩
    have hsplit : X a B k = (X a B k-Y B k)+Y B k := by abel
    have hStep : price B (X a B k) ≤ price B (X a B k-Y B k)+price B (Y B k) := by
      unfold price
      conv_lhs => rw [hsplit]
      exact (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq
        (lintegral_add_measure _ _ _)
    exact hStep.trans (add_le_add (h.2.trans (ha k)) (h.1.trans hCA))
  have hErr (k : Fin (r+1)) :
      Tendsto (fun q : I × BSide => price q.2 (X q.1 q.2 k-Y q.2 k)) (l.curry m) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((he k).comp (tendsto_fst.mono_left curry_le_prod)) (fun _ => zero_le) fun q => ?_
    let : Fact (0 < c/2*q.2.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) q.2.property⟩
    exact (H k q.1 (c/2*q.2.val)).2
  obtain ⟨v,hv,hL⟩ := selectedAuxiliaryBareKinetic_periodLimit_tendsto_of_weightedVariation
    P i hf hp β l Z z hz hZ X Y L A hA hMass hErr hAux
  exact ⟨L,v,hAux,hv,hL⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
