-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedWindingBudget
public import TiltedIsing.Impl.Reference.LabelledTorusDomination
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.Reference.PlanePrescribedDilation
import TiltedIsing.Impl.RG.SelectedMovingRatioWickEntry
import TiltedIsing.Impl.Reference.PlaneWickTerm
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusImageTail
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopRealPeriod
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import Mathlib.Tactic

/-! # Differentiated winding at the prescribed finite-window ratio -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters

/-- On the short part of the placed history, the signed torus-minus-plane
line consists of the nonprincipal images. The quantitative bound holds
for all contracted derivative orders and through the volume horizon. -/
private theorem selectedDifferentiatedLine_short_winding
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L → ∀ (u v : ℕ), u+v ≤ 4 →
        ∀ (w : ℤˣ) (x : ℝ × ℝ), ‖x‖ ≤ L/4 →
          ‖absorbedTorusShellCoordinate Q c L j z w u v x -
            shellMultiPartial (shellInverseFourierInterpolation
              (Q.shellMultiplier c j z w)) (u,v) x‖ ≤
            C * R^(1+(u+v)) * Real.exp (-a * Real.sqrt (R*L)) := by
  obtain ⟨M, δ, hM, hδ, hDom⟩ := selectedOrdinary_torusCoordinate_domination P
  obtain ⟨K, a, hK, ha, hTail⟩ := referenceTorus_image_tail_bound (E := ℝ × ℝ)
    δ (1/2) 1 hδ (by norm_num) zero_lt_one
  refine ⟨K*M, a, mul_pos hK hM, ha, ?_⟩
  intro i z j D Q c R hz L hrL u v huv w x hx
  have hR : 0 < R := by dsimp only [R]; positivity
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let G := shellMultiPartial (shellInverseFourierInterpolation
    (Q.shellMultiplier c j z w)) (u,v)
  let p (n : ℤ × ℤ) : ℝ × ℝ := -(L * (n.1 : ℝ), L * (n.2 : ℝ))
  let F (n : ℤ × ℤ) := imageSign n * G (x+p n)
  have hP (n : ℤ × ℤ) : (1/2 : ℝ)*L*momentumNorm (n.1,n.2) ≤ ‖p n‖ := by
    simpa only [p, norm_neg] using squarePeriod_spacing L hL.le n
  have hx' : ‖x‖ ≤ (1/2 : ℝ)*L/2 := by linarith
  have hrL' : 1 ≤ L*R := by rwa [mul_comm]
  have hPlanar := (hDom i j z hz w u v huv).1
  obtain ⟨hSumm, hDiff⟩ := hTail p L R (M * R^(1+(u+v))) hL hR (by positivity) hrL'
    hP x hx' imageSign G norm_imageSign hPlanar
  have h0 : F 0 = G x := by
    have hSign : imageSign (0 : ℤ × ℤ) = 1 := by simp [imageSign]
    have hp : p 0 = 0 := by simp [p, show ((0, 0) : ℝ × ℝ) = 0 from rfl]
    simp only [F, hp, hSign, add_zero, one_mul]
  rw [absorbedTorusShellCoordinate_eq_imageSeries Q (packet7Radius_pos D) j hz w u v hL x]
  simp only [sub_eq_add_neg] at ⊢
  change ‖(∑' n, F n) - G x‖ ≤ _
  rw [← h0, imageSeries_sub_zero_eq F hSumm]
  exact hDiff.trans_eq (by ring)

/-- The signed differentiated defect on the centered cell keeps both
the spatial decay needed for Haar integration and a volume-scale
winding factor at any supplied guarded incoming ratio. -/
theorem selectedDifferentiatedLine_weighted_winding_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C A a κ₀ : ℝ, 0 < C ∧ 0 < A ∧ 0 < a ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L → ∀ (u v : ℕ), u+v ≤ 4 →
        ∀ (w : ℤˣ) (κ t : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 ≤ t → t ≤ R →
        let G := shellMultiPartial (shellInverseFourierInterpolation
          (Q.shellMultiplier c j z w)) (u,v)
        let T := absorbedTorusShellCoordinate Q c L j z w u v
        (∀ x : ℝ × ℝ, ‖x‖ ≤ L/2 →
          ‖T x - G x‖ ≤ A * R^(1+(u+v)) * Real.exp (-a * Real.sqrt (R*‖x‖)) *
            Real.exp (-a * Real.sqrt (R*L))) ∧
        (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L/2),
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) * ‖T x - G x‖ₑ) ≤
          ENNReal.ofReal (C * R^(1+(u+v)) / R^2 * Real.exp (-a * Real.sqrt (R*L))) := by
  obtain ⟨B, d, hB, hd, hShort⟩ := selectedDifferentiatedLine_short_winding P
  obtain ⟨M, δ, hM, hδ, hDom⟩ := selectedOrdinary_torusCoordinate_domination P
  let a := min (d/2) (3*δ/16)
  let A := max B (2*M)
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hA : 0 < A := hB.trans_le (le_max_left _ _)
  obtain ⟨I, hI, hMass⟩ := weightedShellMass_of_decay (d := a) ha
  refine ⟨A*I, A, a, a/4, mul_pos hA hI, hA, ha, by positivity, ?_⟩
  intro i z j D Q c R hz L hrL u v huv w κ t hκ hcap ht htR G T
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  let H := A * R^(1+(u+v))
  let η := Real.exp (-a * Real.sqrt (R*L))
  let F (x : ℝ × ℝ) := ENNReal.ofReal (H * Real.exp (-a * Real.sqrt (R*‖x‖)))
  let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hInd := hMass hR hH.le hκ hcap ht htR F (fun _ => le_rfl)
  have hPoint (x : ℝ × ℝ) (hx : ‖x‖ ≤ L/2) :
      ‖T x - G x‖ ≤ H * Real.exp (-a * Real.sqrt (R*‖x‖)) * η := by
    let X := Real.sqrt (R*‖x‖)
    let Y := Real.sqrt (R*L)
    have hX : 0 ≤ X := Real.sqrt_nonneg _
    have hY : 0 ≤ Y := Real.sqrt_nonneg _
    have hXY : X ≤ Y := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) hR.le)
    have haδ : a ≤ 3*δ/16 := min_le_right _ _
    have had : a ≤ d/2 := min_le_left _ _
    have hDecay : ‖T x - G x‖ ≤ H * Real.exp (-(3*δ/4)*X) := by
      have h1 : |x.1| ≤ L/2 := (Real.norm_eq_abs x.1) ▸ (norm_fst_le x).trans hx
      have h2 : |x.2| ≤ L/2 := (Real.norm_eq_abs x.2) ▸ (norm_snd_le x).trans hx
      have h := hDom i j z hz w u v huv
      let envelope := M * R^(1+(u+v)) * Real.exp (-(3*δ/4)*X)
      have hPlane : ‖G x‖ ≤ envelope := by
        have he : Real.exp (-δ*X) ≤ Real.exp (-(3*δ/4)*X) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hδ.le hX])
        exact (h.1 x).trans (mul_le_mul_of_nonneg_left he (by positivity))
      have hTorus : ‖T x‖ ≤ envelope := h.2 hrL x h1 h2
      calc
        _ ≤ envelope + envelope := (norm_sub_le _ _).trans (add_le_add hTorus hPlane)
        _ = (2*M) * R^(1+(u+v)) * Real.exp (-(3*δ/4)*X) := by dsimp only [envelope]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right B (2*M)) (by positivity)) (by positivity)
    rw [mul_assoc, ← Real.exp_add]
    by_cases hshort : ‖x‖ ≤ L/4
    · refine (hShort i z j hz L hrL u v huv w x hshort).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left B (2*M)) (by positivity))
        (Real.exp_le_exp.mpr (by
          change -d*Y ≤ -a*X + -a*Y
          linarith [mul_le_mul_of_nonneg_left hXY ha.le, mul_le_mul_of_nonneg_right had hY]))
        (Real.exp_pos _).le hH.le
    · have hYX : Y ≤ 2*X := by
        have hf := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hshort)) hR.le
        calc
          Y ≤ Real.sqrt (4*(R*‖x‖)) := Real.sqrt_le_sqrt (by linarith)
          _ = 2*X := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num [X]
      exact hDecay.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by
          change -(3*δ/4)*X ≤ -a*X + -a*Y
          linarith [mul_le_mul_of_nonneg_left hYX ha.le, mul_le_mul_of_nonneg_right haδ hX,
            mul_nonneg ha.le hX]))
        hH.le)
  refine ⟨hPoint, ?_⟩
  calc
    _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L/2), W x * F x * ENNReal.ofReal η := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) measurableSet_closedBall] with x hx
      have hx' : ‖x‖ ≤ L/2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hPoint x hx'))
    _ ≤ ∫⁻ x, W x * F x * ENNReal.ofReal η := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = (∫⁻ x, W x * F x) * ENNReal.ofReal η := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := (mul_le_mul' hInd le_rfl).trans_eq (by
      rw [← ENNReal.ofReal_mul (by positivity)]
      dsimp only [H, η]
      ring_nf)

/-- The actual placed covariance entries have a signed winding defect at
the same incoming ratio. The bound applies to all derivative labels of
total degree at most four on the centered cell. -/
theorem selectedPlacedCovariance_winding_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B a : ℝ, 0 < B ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let σ := packet7InitialRadius D / 2
        let R := ((2 : ℝ)^j)⁻¹
        ‖z‖ ≤ 1/2 → ∀ (L : ℝ) (hL : 0 < L), 1 ≤ R*L →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
          (d e : Fin q → List (Fin 2)) (h k : Fin q),
        letI : Fact (0 < σ*L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
        let n := (d h).length + (e k).length
        n ≤ 4 → ‖v k - u h‖ ≤ σ*L/2 →
        ‖(selectedTorusGeometryAtRatio D z j L).covariance χ ψ u v d e h k -
          nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v d e h k‖ ≤
          B * R^(1+n) * Real.exp (-a * Real.sqrt (R*‖v k-u h‖)) *
            Real.exp (-a * Real.sqrt (R*(σ*L))) := by
  obtain ⟨C,A,a,κ₀,_,hA,ha,hκ₀,hDefect⟩ := selectedDifferentiatedLine_weighted_winding_atRatio P
  let width := s.val / (4*(1+b*s.val))
  have hw : 0 < width := by dsimp only [width]; positivity [s.property, P.hb]
  let K := max 1 width⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨(s.val/2)*K^6*A,a,by positivity [s.property, zero_lt_one.trans_le hK],ha,?_⟩
  intro i z j D σ R hz L hL hLarge q χ ψ u v d e h k n hn hx
  let Q := packet7C3Parameters D
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
  let : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨mul_pos hσ hL⟩
  have hWidth : width ≤ σ ∧ σ ≤ 1/2 := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hσK : σ⁻¹ ≤ K := ((inv_le_inv₀ hσ hw).mpr hWidth.1).trans (le_max_right _ _)
  have hDstar : D.shell.dStar.val = s.val/2 :=
    congrArg (fun t => t.val/2) (P.chart i.1 i.2).1
  have hσΔ : σ * Q.sqrtDisc = s.val/2 := by
    dsimp only [σ, packet7InitialRadius]
    rw [hDstar, ← packet7C3_discriminant_eq]
    change (2*(s.val/2)/Q.sqrtDisc/2) * Q.sqrtDisc = s.val/2
    field_simp [Q.sqrtDisc_pos.ne']
  have hTorus := nativeOrdinaryOccurrenceJet_contract_units_atRatio D z hL j
    (χ h) (ψ k) (u h) (v k) (d h) (e k)
  change (selectedTorusGeometryAtRatio D z j L).covariance χ ψ u v d e h k = _ at hTorus
  rw [hTorus]
  simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply]
  by_cases hEq : χ h = ψ k
  · simp only [hEq, ite_true, ← mul_sub, norm_mul]
    let α := (d h).count 0 + (e k).count 0
    let β := (d h).count 1 + (e k).count 1
    let y := σ⁻¹ • (v k-u h)
    have hOrder : α+β = n := by
      dsimp only [α, β, n]
      have h₁ := list_count_fin_two (d h)
      have h₂ := list_count_fin_two (e k)
      omega
    have hNorm : ‖y‖ = σ⁻¹ * ‖v k-u h‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le]
    have hy : ‖y‖ ≤ L/2 := by
      rw [hNorm, inv_mul_le_iff₀ hσ]
      linarith only [hx]
    have hLine := (hDefect i z j hz L hLarge α β (hOrder.trans_le hn)
      (if χ h then 1 else -1) 0 0 le_rfl hκ₀.le le_rfl (by positivity)).1 y hy
    rw [hOrder, hEq] at hLine
    have hσ₁ : σ ≤ 1 := hWidth.2.trans (by norm_num)
    have hDisp : ‖v k-u h‖ ≤ ‖y‖ := by
      rw [hNorm]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_inv₀ hσ |>.2 hσ₁)
    have hVol : σ*L ≤ L := mul_le_of_le_one_left hL.le hσ₁
    have hR : 0 ≤ R := by dsimp only [R]; positivity
    have hExp (x y : ℝ) (hxy : x ≤ y) :
        Real.exp (-a * Real.sqrt (R*y)) ≤ Real.exp (-a * Real.sqrt (R*x)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxy hR)) (neg_nonpos.mpr ha.le))
    have hFactor : Q.sqrtDisc / σ * (σ⁻¹)^n ≤ (s.val/2)*K^6 := by
      have hCoeff : Q.sqrtDisc / σ = (s.val/2)*(σ⁻¹)^2 := by rw [← hσΔ]; field_simp
      rw [hCoeff, mul_assoc, ← pow_add]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (inv_nonneg.mpr hσ.le) hσK _).trans
          (pow_le_pow_right₀ hK (by omega))) (half_pos s.property).le
    have hNormFactor :
        ‖(-(Q.sqrtDisc : ℂ) / (σ : ℂ))‖ *
          (‖((σ : ℂ)⁻¹)^n‖ * ‖(-1 : ℂ)^(d h).length‖) =
          Q.sqrtDisc / σ * (σ⁻¹)^n := by
      rw [norm_div,norm_neg,Complex.norm_of_nonneg Q.sqrtDisc_pos.le,
        Complex.norm_of_nonneg hσ.le,norm_pow,norm_inv,Complex.norm_of_nonneg hσ.le]
      simp
    change (‖(-(Q.sqrtDisc : ℂ) / (σ : ℂ))‖ *
        (‖((σ : ℂ)⁻¹)^n‖ * ‖(-1 : ℂ)^(d h).length‖)) * _ ≤ _
    rw [hNormFactor]
    calc
      _ ≤ ((s.val/2)*K^6) * (A * R^(1+n) *
          Real.exp (-a * Real.sqrt (R*‖v k-u h‖)) *
          Real.exp (-a * Real.sqrt (R*(σ*L)))) := by
        apply mul_le_mul hFactor _ (norm_nonneg _) (by positivity [s.property])
        exact hLine.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hExp _ _ hDisp) (by positivity))
          (hExp _ _ hVol) (by positivity) (by positivity))
      _ = _ := by ring
  · simp only [hEq, ite_false, sub_self, norm_zero]
    positivity [s.property, zero_lt_one.trans_le hK]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
