-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedArity
public import TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneInput
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
public import TiltedIsing.Impl.Reference.NativeUVInputStatement
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import Mathlib.Tactic

/-! # The first-moment bound on the selected shell-zero plane input -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters

/-- Unit-discriminant parameters with the same C.3 radial cutoff as the
selected native run. -/
@[expose] noncomputable def nativeCenteredCanonicalParameters : GMT20Parameters :=
  { nativeUVParameters with chi := GMT17Native.chartProfile }

private theorem nativeCenteredCanonicalParameters_sqrtDisc : nativeCenteredCanonicalParameters.sqrtDisc = 1 := by
  norm_num [nativeCenteredCanonicalParameters, nativeUVParameters, gmt20ProjectParameters, sqrtDisc, discriminant]

/-- In the restored length and field units, the selected dressed
covariance has the unit-discriminant symbol and radius two. The
square-root discriminant and length prefactors cancel exactly. -/
theorem selectedCentered_restoredPlanarCovariance_eq
    (D : AdaptedInfraredCutoffData) (j : ℕ) (z : ℂ) {q : ℕ}
    (b w : Fin q → ℤˣ × (ℝ × ℝ)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let t := c/2
    ((P.sqrtDisc / t : ℝ) : ℂ) • absorbedPlanarShellCovariance P c j z
        (fun i => ((b i).1, t⁻¹ • (b i).2)) (fun i => ((w i).1, t⁻¹ • (w i).2)) =
      absorbedPlanarShellCovariance nativeCenteredCanonicalParameters 2 j z b w := by
  intro P c t
  have hc : 0 < c := packet7Radius_pos D
  have ht : 0 < t := half_pos hc
  have hχ : P.chi = nativeCenteredCanonicalParameters.chi := rfl
  apply Matrix.ext
  intro i k
  simp only [absorbedPlanarShellCovariance, Matrix.smul_apply, Matrix.of_apply,
    absorbedPlanarShellEntry]
  by_cases h : (b i).1 = (w k).1
  · simp only [ite_eq_left h, smul_eq_mul, mul_neg, neg_inj]
    rw [← smul_sub, absorbedPlanarShell_change_parameters P nativeCenteredCanonicalParameters hχ hc,
      absorbedPlanarShell_change_parameters nativeCenteredCanonicalParameters nativeCenteredCanonicalParameters rfl
        (c := 2) (by norm_num),
      smul_smul, nativeCenteredCanonicalParameters_sqrtDisc, mul_one]
    have hscale : c * t⁻¹ = 2 := by dsimp only [t]; field_simp
    have hcoef : P.sqrtDisc / t * (c / P.sqrtDisc) = 2 := by
      rw [show (2 : ℝ) = c * t⁻¹ from hscale.symm]
      field_simp [P.sqrtDisc_pos.ne', ht.ne']
    rw [hscale, ← mul_assoc, ← Complex.ofReal_mul, hcoef]
    norm_num
  · simp [h]

private theorem selectedCenteredSourceWeight_dilate_le (κ : ℝ) (hκ : 0 ≤ κ)
    {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    continuumSourceJetWeight κ 1 (t • x) ≤ continuumSourceJetWeight κ 1 x := by
  let y : Fin 2 ⊕ Fin 1 → ℝ × ℝ :=
    Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => 0)
  have hy : (Sum.elim (Fin.cons (t • x).1 (Fin.cons (t • x).2 Fin.elim0))
      (fun _ : Fin 1 => 0)) = fun i => t • y i := by
    funext i
    rcases i with i | i
    · fin_cases i <;> rfl
    · simp [y]
  simp only [continuumSourceJetWeight, one_smul, hy]
  exact referencePlanar_p115_steinerWeight_smul_le t κ ht ht₁ hκ y

private theorem nativeCenteredZeroDegree_pos (l : NativeCenteredZeroIndex) :
    0 < nativeCenteredZeroDegree l := by
  rcases l with l | l
  · exact (by norm_num : 0 < (2 : ℕ)).trans_le l.1.property.1
  · change 0 < (2 : ℕ)
    decide

private theorem stripEmptySlots_steinerWeight {f : ℕ}
    (κ : ℝ) (y : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
    referencePlanar_steinerWeight κ (y ∘ Sum.inl) = referencePlanar_steinerWeight κ y := by
  classical
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
  congr 2
  ext p
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨.inl i,hi⟩
  · rintro ⟨i,hi⟩
    cases i with
    | inl i => exact ⟨i,hi⟩
    | inr i => exact i.elim0

/-- The absolute sum over ordinary orders, input words and positive
retained degrees has the first-moment bound on the actual selected
signed shell-zero plane input. The normalized source uses its
transported separation and its one factor `(t√Δ)⁻¹`. -/
theorem selectedCenteredZero_projectedPlaneMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ d C κ L₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let t := c/2
      let z := nativeStepRatio D g 0
      let Q := packet7C3Parameters D
      let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 0 ≠ 0 ∧
      (∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop,
        TwoBlock.scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
      (∀ L > 0, 1 ≤ t*L → ((0 : ℤ),(0 : ℤ)) ∈ irModes c L →
        nativeReceivingVacuum D g L 0 ≠ 0) ∧
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        (∀ l, IsFiniteMeasure (V l).variation) ∧
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let B l := nativeCenteredPairedWord c L T A (nativeCenteredZeroColors l) (U L l)
          (∀ u, Summable (fun l => ‖(TwoBlock.basis _).coord u (B l)‖)) ∧
          (∀ u, HasSum (fun l => (TwoBlock.basis _).coord u (B l))
            ((TwoBlock.basis _).coord u (nativeCenteredPositionInput D g L 0)))) ∧
        ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ)),
          let V' (l : NativeCenteredZeroIndex) : VectorMeasure
              (Fin (nativeCenteredZeroDegree l) → ℝ × ℝ) ℂ :=
            (V l).map (fun y => y ∘ Sum.inl)
          let F (m : ℕ) := ENNReal.ofReal ((↑(m+1).factorial : ℝ)⁻¹) *
            (∑' p : Fin (m+1) → NativeCenteredZeroIndex,
              nativeCenteredProjectedTupleMass nativeCenteredCanonicalParameters 2 z κ a w (t • x)
                nativeCenteredZeroDegree nativeCenteredZeroColors V' p)
          ENNReal.ofReal ((t * (packet7C3Parameters D).sqrtDisc)⁻¹) * (∑' m, F m) ≤
            ENNReal.ofReal (C * ‖g‖ * (‖x.1‖ + ‖x.2‖)) * continuumSourceJetWeight κ 1 x := by
  classical
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := nativeCenteredProjectedTupleMass_tsum_le nativeCenteredCanonicalParameters
    (by norm_num : 0 < (2 : ℝ))
  let ρ := a + 4 * Real.sqrt Γ
  have hρ : 1 ≤ ρ := ha.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨d,C₁,κ₁,L₀,hd,hC₁,hκ₁,H₁⟩ := selectedCenteredZero_planeInputMass P ρ hρ
  let κ := min κ₁ κ₀
  let θ := B / Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  let C := (2 * ρ^2 * θ * C₁) / s.val
  refine ⟨min d (2*θ*C₁)⁻¹, C, κ,L₀, lt_min hd (inv_pos.mpr (by positivity)),
    by positivity [s.property], lt_min hκ₁ hκ₀, ?_⟩
  intro i g hg D c t z Q A
  obtain ⟨hz,hdiv,hUV,hVac,U,V,hU,hV,hLim,hRead,_,hOrd⟩ := H₁ i g (hg.trans_le (min_le_left _ _))
  refine ⟨hz,hdiv,hUV,hVac,U,V,hU,hV,hLim,hRead,?_⟩
  intro w x V' F
  letI finiteV' (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V' l).variation := by
    haveI : IsFiniteMeasure (V l).variation := hV l
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let M (l : NativeCenteredZeroIndex) :=
    ∫⁻ v, referencePlanar_steinerWeight κ v ∂(V' l).variation
  let m := ∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * M l
  have hm : m ≤ ENNReal.ofReal (C₁*‖g‖) := by
    refine (ENNReal.tsum_le_tsum fun l => mul_le_mul' le_rfl ?_).trans hOrd
    haveI : Nonempty (Fin (nativeCenteredZeroDegree l)) := ⟨⟨0,nativeCenteredZeroDegree_pos l⟩⟩
    have hmeas : Measurable (fun y : (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ =>
        y ∘ Sum.inl) := Measurable.of_eval fun _ => measurable_pi_apply _
    calc
      M l ≤ ∫⁻ v, referencePlanar_steinerWeight κ v ∂((V l).variation.map (fun y => y ∘ Sum.inl)) :=
        lintegral_mono' VectorMeasure.variation_map_le le_rfl
      _ = ∫⁻ y, referencePlanar_steinerWeight κ y ∂(V l).variation := by
        rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) hmeas]
        exact lintegral_congr (stripEmptySlots_steinerWeight κ)
      _ ≤ _ := lintegral_mono (referencePlanar_steinerWeight_mono_parameter κ₁ κ (min_le_left _ _))
  have hsmall : ENNReal.ofReal θ * m ≤ (2 : ℝ≥0∞)⁻¹ := by
    refine (mul_le_mul' le_rfl hm).trans ?_
    have hhalf : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_mul hθ.le, ← hhalf]
    apply ENNReal.ofReal_le_ofReal
    have hh := hg.trans_le (min_le_right _ _)
    rw [inv_eq_one_div, lt_div_iff₀ (by positivity : 0 < 2*θ*C₁)] at hh
    nlinarith [hh]
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have ht₁ : t ≤ 1 := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2.trans (by norm_num)
  have hsum := (H z hz κ (le_min hκ₁.le hκ₀.le) (min_le_right _ _) w (t • x) _
    nativeCenteredZeroDegree_pos nativeCenteredZeroColors V' a ρ (zero_le_one.trans ha) le_rfl hsmall).2
  have hΔ : 0 < (packet7C3Parameters D).sqrtDisc := (packet7C3Parameters D).sqrtDisc_pos
  have hΔ' : s.val ≤ (packet7C3Parameters D).sqrtDisc := packet7C3SelectedChart_sqrtDisc_ge P i
  have hdisp : ‖(t • x).1‖ + ‖(t • x).2‖ = t * (‖x.1‖ + ‖x.2‖) := by
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht.le, mul_add]
  have hcoeff : (t * (packet7C3Parameters D).sqrtDisc)⁻¹ *
      (2 * (t * (‖x.1‖ + ‖x.2‖)) * ρ^2 * θ * (C₁*‖g‖)) ≤ C * ‖g‖ * (‖x.1‖ + ‖x.2‖) := by
    have hh : (0 : ℝ) ≤ (2 * ρ^2 * θ * C₁) * ‖g‖ * (‖x.1‖ + ‖x.2‖) := by positivity
    calc
      _ = ((2 * ρ^2 * θ * C₁) * ‖g‖ * (‖x.1‖ + ‖x.2‖)) /
          (packet7C3Parameters D).sqrtDisc := by field_simp [ht.ne', hΔ.ne']
      _ ≤ ((2 * ρ^2 * θ * C₁) * ‖g‖ * (‖x.1‖ + ‖x.2‖)) / s.val :=
        div_le_div_of_nonneg_left hh s.property hΔ'
      _ = _ := by dsimp only [C]; ring
  calc
    _ ≤ ENNReal.ofReal ((t * (packet7C3Parameters D).sqrtDisc)⁻¹) *
        (2 * (continuumSourceJetWeight κ 1 (t • x) *
          ENNReal.ofReal (‖(t • x).1‖ + ‖(t • x).2‖) * ENNReal.ofReal (ρ^2)) *
          (ENNReal.ofReal θ * m)) := mul_le_mul' le_rfl hsum
    _ ≤ ENNReal.ofReal ((t * (packet7C3Parameters D).sqrtDisc)⁻¹) *
        (2 * (continuumSourceJetWeight κ 1 x *
          ENNReal.ofReal (t * (‖x.1‖ + ‖x.2‖)) * ENNReal.ofReal (ρ^2)) *
          (ENNReal.ofReal θ * ENNReal.ofReal (C₁*‖g‖))) := by
      rw [hdisp]
      exact mul_le_mul' le_rfl (mul_le_mul'
        (mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul'
          (selectedCenteredSourceWeight_dilate_le κ (le_min hκ₁.le hκ₀.le) ht.le ht₁ x) le_rfl) le_rfl))
        (mul_le_mul' le_rfl hm))
    _ = ENNReal.ofReal ((t * (packet7C3Parameters D).sqrtDisc)⁻¹ *
          (2 * (t * (‖x.1‖ + ‖x.2‖)) * ρ^2 * θ * (C₁*‖g‖))) *
        continuumSourceJetWeight κ 1 x := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num]
      simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (t * (packet7C3Parameters D).sqrtDisc)⁻¹),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * (t * (‖x.1‖ + ‖x.2‖)) * ρ^2 * θ)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * (t * (‖x.1‖ + ‖x.2‖)) * ρ^2)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (2 * (t * (‖x.1‖ + ‖x.2‖)))),
        ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      ac_rfl
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hcoeff) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
