-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryShellForcing
public import TiltedIsing.Impl.RG.WardOrdinaryPretrimBudget
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- At small ordinary activity the full signed same-input shell defect
has a uniform volume tail, including its normalized contact atoms. -/
theorem selectedWardOrdinaryVolume_forcing_le_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ η κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < η ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ L : ℝ, 1 ≤ R*L →
      let T := (packet7InitialRadius D/2)*L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
        (ρ A : ℝ), 0 < ρ → 0 < A →
      let ζ := nativeDivisor D g (j+1)
      ζ ≠ 0 →
      let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
      a+A/4 ≤ A → Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
      (∀ l k, (labels.directions 0 l k).length ≤ 2) →
      let W (l : I 0) := ∫⁻ x, referencePlanar_steinerWeight (κ+η) (R • x) ∂(U 0 l).variation
      (∀ l, W l < ⊤) →
      let E := ∑' l, ENNReal.ofReal (A^(labels.degree 0 l)*(Real.sqrt R)^(labels.degree 0 l)*
        R^(ordinaryJetOrder (labels.directions 0 l))/R^2)*W l
      ENNReal.ofReal θ*E ≤ 1/2 →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let p m l := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) ζ U m l -
          nativePositionKineticContacts D g (j+1) m l
      nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0)
        (nativePositionShellRowsT_withContacts labels D g j L U 0 -
          nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U p 0) ≤
        C*ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))*E := by
  obtain ⟨θ, Γ, η, κ₀, hθ, hΓ, hη, hκ₀, hBudget⟩ := selectedWardOrdinaryPretrimBudget_of_activity P
  refine ⟨θ, Γ, η, κ₀, hθ, hΓ, hη, hκ₀, ?_⟩
  intro κ hκ hcap
  obtain ⟨κ', c₀, hκ', _, hc₀, C₀, hC₀, hRaw⟩ := hBudget κ hκ hcap
  obtain ⟨C₁, hC₁, hForce⟩ := wardOrdinaryShell_windingMass_le_of_pretrimMass κ κ' hκ hκ'
  let σ₀ := s.val/(4*(1+b*s.val))
  let d := κ'-κ
  let c := min c₀ (d*Real.sqrt σ₀)
  let B := 1+ENNReal.ofReal (Real.exp (2*d))
  have hd : 0 < d := sub_pos.mpr hκ'
  have hσ₀ : 0 < σ₀ := by dsimp only [σ₀]; positivity [s.property, P.hb]
  have hB : B < ⊤ := by dsimp only [B]; finiteness
  refine ⟨C₁*C₀*(1+3*B), ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₁ hC₀) (by finiteness),
    c, lt_min hc₀ (mul_pos hd (Real.sqrt_pos.mpr hσ₀)), ?_⟩
  intro i g j D R hz L hRL T _ _ _ I labels U ρ A hρ hA ζ hζ a hRes hGram hTree hDirs W hW E hSmall out p
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hE : E < ⊤ := by
    by_contra! h
    rw [top_unique h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hθ).ne'] at hSmall
    exact (not_le_of_gt (by norm_num : (1/2 : ℝ≥0∞) < ⊤)) hSmall
  let w (l : WardOrdinaryPretrimLabel labels) := ENNReal.ofReal
    ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels l)*R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels l)))
  let tor := wardOrdinaryPretrimRow labels (nativePositionShellGeometryT D g j L) U
  let pla := wardOrdinaryPretrimRow labels (nativePositionShellGeometryP D g j) U
  let Δ := ∑' l, w l*∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor l-pla l).variation
  let F := ∑' l, w l*∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(pla l).variation
  let t := ENNReal.ofReal (4/R^2)
  let tail := ENNReal.ofReal (Real.exp (-c*Real.sqrt (R*L)))
  obtain ⟨hΔ, hF⟩ : t*Δ ≤ C₀*ENNReal.ofReal (Real.exp (-c₀*Real.sqrt (R*L)))*E ∧ t*F ≤ C₀*E :=
    hRaw i g j hz L hRL labels U a A ha hA hRes hGram hTree hDirs hW hSmall
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 4/R^2)).ne'
  have hΔfin : Δ < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    (hΔ.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC₀ ENNReal.ofReal_lt_top) hE)).ne ht
  have hFfin : F < ⊤ := ENNReal.lt_top_of_mul_ne_top_right (hF.trans_lt (ENNReal.mul_lt_top hC₀ hE)).ne ht
  have hTail₀ : ENNReal.ofReal (Real.exp (-c₀*Real.sqrt (R*L))) ≤ tail :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _)))
  let wind := ENNReal.ofReal (Real.exp (-2*d*Real.sqrt (R*(T/4)))) +
    ENNReal.ofReal (Real.exp (-2*d*(Real.sqrt (R*T/2)-1)))
  have hσ : σ₀ ≤ packet7InitialRadius D/2 := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have hSide : Real.sqrt σ₀*Real.sqrt (R*L) ≤ Real.sqrt (R*T) := by
    change _ ≤ Real.sqrt (R*((packet7InitialRadius D/2)*L))
    rw [show R*((packet7InitialRadius D/2)*L) = (packet7InitialRadius D/2)*(R*L) by ring,
      Real.sqrt_mul (hσ₀.le.trans hσ)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hσ) (Real.sqrt_nonneg _)
  have hExp : c*Real.sqrt (R*L) ≤ d*Real.sqrt (R*T) := by
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hSide hd.le)
  have hQuarter : 2*Real.sqrt (R*(T/4)) = Real.sqrt (R*T) := by
    rw [show R*(T/4) = R*T/4 by ring, Real.sqrt_div (Fact.out : 0 < R*T).le]
    rw [show Real.sqrt 4 = 2 by norm_num]
    ring
  have hHalf : Real.sqrt (R*T) ≤ 2*Real.sqrt (R*T/2) := by
    have h := Real.sqrt_le_sqrt (show R*T/4 ≤ R*T/2 by linarith [(Fact.out : 0 < R*T).le])
    rw [← hQuarter]
    exact mul_le_mul_of_nonneg_left (by simpa only [show R*(T/4) = R*T/4 by ring] using h) (by norm_num)
  have hW₁ : ENNReal.ofReal (Real.exp (-2*d*Real.sqrt (R*(T/4)))) ≤ tail := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [show -2*d*Real.sqrt (R*(T/4)) = -d*Real.sqrt (R*T) by rw [← hQuarter]; ring]
    linarith
  have hW₂ : ENNReal.ofReal (Real.exp (-2*d*(Real.sqrt (R*T/2)-1))) ≤
      ENNReal.ofReal (Real.exp (2*d))*tail := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    nlinarith [hExp, mul_le_mul_of_nonneg_left hHalf hd.le]
  have hWvol : wind ≤ B*tail := by
    dsimp only [wind, B]
    rw [add_mul, one_mul]
    exact add_le_add hW₁ hW₂
  refine (hForce labels D g j L ρ hρ U hζ hΔfin hFfin).trans ?_
  change C₁*t*(Δ+3*(wind*F)) ≤ (C₁*C₀*(1+3*B))*tail*E
  have aΔ : t*Δ ≤ C₀*tail*E := hΔ.trans (mul_le_mul' (mul_le_mul' le_rfl hTail₀) le_rfl)
  calc
    _ = C₁*((t*Δ)+3*(wind*(t*F))) := by rw [mul_assoc C₁ t, mul_add t]; congr 1; ac_rfl
    _ ≤ C₁*((C₀*tail*E)+3*((B*tail)*(C₀*E))) :=
      mul_le_mul' le_rfl (add_le_add aΔ (mul_le_mul' le_rfl (mul_le_mul' hWvol hF)))
    _ = _ := by simp only [mul_add, add_mul, one_mul, mul_one]; ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
