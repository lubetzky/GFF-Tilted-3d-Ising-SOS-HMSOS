-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardIntegratedJetWinding
public import TiltedIsing.Impl.RG.WardPlacementWinding
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- On each selected line displacement, the actual placed covariance
and its principal plane term have a common spatial envelope. The
signed difference has the same envelope times the volume winding factor. -/
theorem selectedWardPlacedLine_windingEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 1 ≤ R*L →
        ∀ {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
          (d e : Fin q → List (Fin 2)) (h k : Fin q),
          let n := (d h).length + (e k).length
          n ≤ 4 →
          let x := v k - u h
          let T := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e h k
          let Q := nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e h k
          let B := C * R^(1+n) * Real.exp (-a*Real.sqrt (R*‖x‖))
          ‖Q‖ ≤ B ∧ (‖x‖ ≤ σ*L/2 → ‖T‖ ≤ B ∧
            ‖T-Q‖ ≤ B * Real.exp (-a*Real.sqrt (R*L))) := by
  obtain ⟨_, A, a₀, κ₀, _, hA, ha₀, hκ₀, hWind⟩ := selectedWardDifferentiatedLine_weighted_winding P
  obtain ⟨M, δ, hM, hδ, hDom⟩ := selectedOrdinary_torusCoordinate_domination P
  let a := min a₀ (3*δ/4)
  let B₀ := max A M
  let C₀ := s.val / (4 * (1 + b*s.val))
  let K := max 1 C₀⁻¹
  let D₀ := (s.val/2)*K^6
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity [s.property, P.hb]
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hD₀ : 0 < D₀ := by dsimp only [D₀]; positivity [s.property]
  have hB₀ : 0 < B₀ := hA.trans_le (le_max_left _ _)
  have ha : 0 < a := lt_min ha₀ (by positivity)
  refine ⟨D₀*B₀, a, mul_pos hD₀ hB₀, ha, ?_⟩
  intro i g j D R σ hz L hrL q χ ψ u v d e h k n hDeg x T Q B
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hwidth := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hσ : 0 < σ := hC₀.trans_le hwidth.1
  let c := packet7InitialRadius D
  let G := packet7C3Parameters D
  let p : ℂ := (-(G.sqrtDisc : ℂ) / (σ : ℂ)) * (((σ : ℂ)⁻¹)^n * (-1 : ℂ)^(d h).length)
  have hσK : σ⁻¹ ≤ K := ((inv_le_inv₀ hσ hC₀).mpr hwidth.1).trans (le_max_right _ _)
  have hDstar : D.shell.dStar.val = s.val/2 :=
    congrArg (fun a => a.val/2) (P.chart i.1 i.2).1
  have hσΔ : σ * G.sqrtDisc = s.val/2 := by
    dsimp only [σ, c, packet7InitialRadius]
    rw [hDstar, ← packet7C3_discriminant_eq]
    change (2*(s.val/2)/G.sqrtDisc/2) * G.sqrtDisc = s.val/2
    field_simp [G.sqrtDisc_pos.ne']
  have hp : ‖p‖ ≤ D₀ := by
    dsimp only [p, D₀]
    rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Complex.norm_real, norm_mul, norm_pow,
      norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg G.sqrtDisc_pos.le, Real.norm_of_nonneg hσ.le]
    have hΔ : G.sqrtDisc / σ = (s.val/2) * (σ⁻¹)^2 := by rw [← hσΔ]; field_simp
    rw [hΔ, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hσK _).trans (pow_le_pow_right₀ hK (by omega))) (by positivity [s.property])
  let U := (d h).count 0 + (e k).count 0
  let V := (d h).count 1 + (e k).count 1
  have hCount (l : List (Fin 2)) : l.count 0 + l.count 1 = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => fin_cases a <;> simp [List.count_cons] <;> omega
  have hUV : U+V = n := by
    have hd := hCount (d h)
    have he := hCount (e k)
    dsimp only [U, V, n]
    omega
  let X := σ⁻¹ • x
  have hX : ‖x‖ ≤ ‖X‖ := by
    rw [show ‖X‖ = σ⁻¹*‖x‖ by dsimp only [X]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le]]
    have h₁ : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ).mpr (hwidth.2.trans (by norm_num))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (norm_nonneg x)
  have hCompare (d : ℝ) (hd : a ≤ d) :
      Real.exp (-d*Real.sqrt (R*‖X‖)) ≤ Real.exp (-a*Real.sqrt (R*‖x‖)) := by
    apply Real.exp_le_exp.mpr
    have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hX hR.le)
    simpa only [neg_mul] using neg_le_neg (mul_le_mul hd h (Real.sqrt_nonneg _) (ha.le.trans hd))
  have hT := nativeOrdinaryOccurrenceJet_contract_units D g hL j (χ h) (ψ k) (u h) (v k) (d h) (e k)
  change T = _ at hT
  by_cases hχ : χ h = ψ k
  · let w : ℤˣ := if χ h then 1 else -1
    let P₁ := shellMultiPartial (shellInverseFourierInterpolation (G.shellMultiplier c j (nativeStepRatio D g j) w)) (U,V)
    let T₁ := absorbedTorusShellCoordinate G c L j (nativeStepRatio D g j) w U V
    have hpRead : Q = p * P₁ X := by
      dsimp only [Q, nativeSquarePlanarPlacementCovariance, Matrix.of_apply]
      rw [if_pos hχ]
    have htRead : T = p * T₁ X := by rw [hT, if_pos hχ]
    obtain ⟨hPlane, hTorus⟩ := hDom i j (nativeStepRatio D g j) hz w U V (hUV.le.trans hDeg)
    have hSize {v₀ : ℂ} {d : ℝ} (hd : a ≤ d)
        (hv : ‖v₀‖ ≤ M*R^(1+n)*Real.exp (-d*Real.sqrt (R*‖X‖))) : ‖p*v₀‖ ≤ B := by
      rw [norm_mul]
      refine (mul_le_mul hp hv (norm_nonneg _) hD₀.le).trans ?_
      calc
        _ = (D₀*M)*R^(1+n)*Real.exp (-d*Real.sqrt (R*‖X‖)) := by ring
        _ ≤ _ := mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right A M) hD₀.le) (by positivity))
          (hCompare d hd) (Real.exp_pos _).le (by positivity)
    refine ⟨?_, fun hx => ⟨?_, ?_⟩⟩
    · rw [hpRead]
      exact hSize (show a ≤ δ from (min_le_right _ _).trans (by linarith))
        (by simpa only [hUV] using hPlane X)
    · rw [htRead]
      have hXL : ‖X‖ ≤ L/2 := by
        dsimp only [X]
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le, ← div_eq_inv_mul, div_le_iff₀ hσ]
        linarith
      have h1 : |X.1| ≤ L/2 := (Real.norm_eq_abs X.1) ▸ (norm_fst_le X).trans hXL
      have h2 : |X.2| ≤ L/2 := (Real.norm_eq_abs X.2) ▸ (norm_snd_le X).trans hXL
      exact hSize (min_le_right _ _) (by simpa only [hUV] using hTorus hrL X h1 h2)
    · have hXL : ‖X‖ ≤ L/2 := by
        dsimp only [X]
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hσ).le, ← div_eq_inv_mul, div_le_iff₀ hσ]
        linarith
      have hh := (hWind i g j hz L hrL U V (hUV.le.trans hDeg) w 0 0 le_rfl hκ₀.le le_rfl hR.le).1 X hXL
      rw [htRead, hpRead, ← mul_sub, norm_mul]
      have hδvol : Real.exp (-a₀*Real.sqrt (R*L)) ≤ Real.exp (-a*Real.sqrt (R*L)) := by
        apply Real.exp_le_exp.mpr
        simpa only [neg_mul] using
          neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left a₀ (3*δ/4)) (Real.sqrt_nonneg (R*L)))
      have hδspace := hCompare a₀ (min_le_left _ _)
      rw [hUV] at hh
      calc
        _ ≤ D₀*(A*R^(1+n)*Real.exp (-a₀*Real.sqrt (R*‖X‖))*Real.exp (-a₀*Real.sqrt (R*L))) :=
          mul_le_mul hp hh (norm_nonneg _) hD₀.le
        _ = (D₀*A)*R^(1+n)*Real.exp (-a₀*Real.sqrt (R*‖X‖))*Real.exp (-a₀*Real.sqrt (R*L)) := by ring
        _ ≤ _ := by
          apply mul_le_mul _ hδvol (Real.exp_pos _).le (by positivity)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left A M) hD₀.le) (by positivity))
            hδspace (Real.exp_pos _).le (by positivity)
  · rw [hT, if_neg hχ]
    simp only [Q, nativeSquarePlanarPlacementCovariance, Matrix.of_apply, hχ, ite_false,
      norm_zero, sub_self]
    exact ⟨by positivity, fun _ => ⟨by positivity, by positivity⟩⟩

end TiltedIsing.Impl.RG.Weak51.WardMerger
