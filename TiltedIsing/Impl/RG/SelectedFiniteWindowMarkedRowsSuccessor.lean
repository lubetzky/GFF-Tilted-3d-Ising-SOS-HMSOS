-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorOnSelected
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorOnIncoming
import all TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorOnIncoming
import all TiltedIsing.Impl.RG.UVPositiveFieldCoefficientLimit
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary

/-! # The fixed-depth induction step for the physical occurrence rows -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- From the incoming ordered rows, propagate the three physical sector
tables with one price on the same cutoff tail. The ordinary table is the
staged physical table. The read uses the ordinary-history
identification, profile regularity, and the zero-source vacuum logarithm. -/
theorem selectedP267MarkedRowsAt_succ_of_ordinaryTable_and_readGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Bmin Γ κ₀ : ℝ, 0 < Bmin ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (B : ℝ), Bmin ≤ B →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ κ' ρ : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') (hκ₀ : κ' ≤ κ₀)
      (hρ : 0 < ρ) (hρΓ : 16*Real.sqrt Γ ≤ ρ) (a : Fin 3 → Bool → ℂ)
      (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      (∀ k, ‖nativeStepRatio D (g : ℂ) k‖ ≤ 1/201) →
      (∀ k, Tendsto (Z k) atTop (𝓝 (nativeStepRatio D (g : ℂ) k))) →
      (∀ k, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g k) atTop (𝓝 (Z k L))) →
      P267MarkedRowsAt D g κ κ' ρ B j a →
      ∀ O : FiniteWindowOrdinarySuccessorTable D g κ κ' ρ (j+1),
      (∑' p, envelopeActivity ρ 0 (j+1) O.price p) < ENNReal.ofReal (1/(2*B)) →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let z := zAt w g j
        (∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
          logNormalized (packet9PilotAmplitudeHistory w g J 0 (j+1)) = ordinary w g (j+1) L) ∧
        (∀ (F : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
          ScalarHistoryRegularity w g (packet9BareProfileFourier
            (fun i χ => a (col i) χ • ((L : ℂ) • F)) (packet9InitialDensity D g)) (jointStop w)) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z)
          (substitute (gmt20NativeShellInput Q c L z (logNormalized (packet9PilotAmplitudeHistory w g
            (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖)) →
      P267MarkedRowsAt D g κ κ' ρ B (j+1) a := by
  classical
  obtain ⟨C,Γ,K,hC,hΓ,hK,H⟩ := selectedFiniteWindow_markedSuccessorPassages_of_incomingWords P
  have hC₈ : 0 < 8*C := by positivity
  refine ⟨8*C,Γ,K,hC₈,hΓ,hK,?_⟩
  intro B hBC i g j κ κ' ρ hκ hκ' hκ₀ hρ hρΓ a Z D hNative hPeriod hCut hRows O hOrd hFinite
  have hB : 0 < B := hC₈.trans_le hBC
  obtain ⟨I⟩ := hRows.exists_incomingWordPassages
  let cap := ENNReal.ofReal B⁻¹
  have hInOrd : (∑' p, envelopeActivity ρ 0 j I.price p) < cap := by
    change _ < ENNReal.ofReal B⁻¹
    rw [ENNReal.ofReal_inv_of_pos hB,← one_div]
    exact (ENNReal.lt_div_iff_mul_lt
      (.inl (ENNReal.ofReal_pos.mpr hB).ne') (.inl ENNReal.ofReal_ne_top)).mpr
        (by simpa only [mul_comm] using I.ordinary_small)
  have hSmall : ENNReal.ofReal (2*C)*(2*cap) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have he : (2*C)*(2*B⁻¹) ≤ (2 : ℝ)⁻¹ := by
      field_simp
      linarith
    calc
      _ = ENNReal.ofReal ((2*C)*(2*B⁻¹)) := by
        simp only [cap, ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (2 : ℝ)⁻¹ := ENNReal.ofReal_le_ofReal he
      _ = _ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),ENNReal.ofReal_ofNat]
  obtain ⟨H₁,H₂⟩ := H i g j κ κ' ρ B hκ hκ' hκ₀ hρ hρΓ a Z I cap
    ENNReal.ofReal_lt_top hSmall hInOrd hNative hPeriod hCut
  let S₁ := fun col => Classical.choice (H₁ col)
  let S₂ := fun col => Classical.choice (H₂ col)
  have hout : ENNReal.ofReal B * ENNReal.ofReal (1/(2*B)) < 1 := by
    rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_one]
    apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    have hEq : B * (1/(2*B)) = (1:ℝ)/2 := by field_simp
    rw [hEq]
    norm_num
  refine P267MarkedRowsAt.succ_of_pricedSectorPassages D g κ κ' ρ B j a hκ hκ' hρ hB O _
    ENNReal.ofReal_lt_top hout hOrd I.cutoff S₁ S₂ ?_
  have hRat := MarkedSuccessor.cutoff_guards_of_ratioPassages D g j Z hNative hPeriod hCut
  filter_upwards [eventually_comap.mp I.cutoff_rows,hFinite,hRat,packet8_fixedShell_eventually_lt_jointStop D (j+1)]
    with L hI hF hRat hJ hL
  have hModes := (tendsto_natCast_atTop_atTop (R := ℤ)).eventually (eventually_initialRadius_le_uvRadius D)
  filter_upwards [(hI ⟨L,hL⟩ rfl).1,hF hL,(hRat hL).2.2.2.2,hModes] with N hN hF hRat hMode
  have hIR : irModes (packet7InitialRadius D) L ⊆ irModes (gmt20NativeUVRadius N) L := by
    intro n hn
    by_contra hm
    exact (not_lt_of_ge (hMode.trans
      (le_planeNorm_of_not_mem_irModes ((packet7InitialRadius_pos D).trans_le hMode) hL hm)))
      (Finset.mem_filter.mp hn).2
  refine ⟨hJ hL N,hRat.2,hIR,?_,hN.2,hF.1,hF.2.1,hF.2.2⟩
  intro f m β col he hf hm
  let R := ((2 : ℝ)^j)⁻¹
  let T := packet7InitialRadius D/2*L
  letI : Fact (0 < R*T) := ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
  exact wordFinite_of_torusMass T R κ' (hκ.trans hκ').le hf _
    ((hN.1 ⟨f,m,β,col⟩ he hf hm).trans_lt (I.price_lt_top ⟨f,m,β,col⟩))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
