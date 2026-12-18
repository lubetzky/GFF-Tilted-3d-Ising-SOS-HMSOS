-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryPretrimRows
public import TiltedIsing.Impl.RG.WardOrdinaryContactSeriesWinding
import all TiltedIsing.Impl.RG.WardOrdinaryShellForcing
import TiltedIsing.Impl.Reference.PositionTorusTrimDifference
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- A signed pretrim difference between two inputs of the same native
ordinary shell supplies a depth-uniform bound on its actual normalized
output. The local contact bound uses its own derivative unit. -/
theorem wardOrdinaryShell_amplification_le_of_pretrimMass
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
      (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L ρ : ℝ), 0 < ρ →
    let T := (packet7InitialRadius D/2)*L
    let R := ((2 : ℝ)^j)⁻¹
    ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
      (U V : NativePositionWords labels),
    let ζ := nativeDivisor D g (j+1)
    ‖ζ⁻¹‖ ≤ 9/8 →
    let tor (Y : NativePositionWords labels) :=
      wardOrdinaryPretrimRow labels (nativePositionShellGeometryT D g j L) Y
    let deg := wardOrdinaryPretrimDegree labels
    let dirs := wardOrdinaryPretrimDirs labels
    let M := nativeJetFamilyMass deg T κ (3/4*ρ) R R dirs
    M (tor U) < ⊤ → M (tor V) < ⊤ →
    let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let F (Y : NativePositionWords labels) := nativePositionShellRowsT_withContacts labels D g j L Y 0
    nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0) (F U-F V) ≤
      C * M (tor U-tor V) := by
  classical
  let N : ℝ≥0∞ := Fintype.card (NativePositionLocalLabel 0)
  let K := (32 : ℝ≥0∞)*ENNReal.ofReal (nativePositionTorusTrimCost κ)
  refine ⟨K+N*6144, by dsimp only [K,N]; finiteness, ?_⟩
  intro I labels D g j L ρ hρ T R _ _ _ U V ζ hζ tor deg dirs M hU hV out F
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let a := (3/4:ℝ)*ρ
  have ha : 0 < a := mul_pos (by norm_num) hρ
  have ha₀ : ρ * Real.sqrt (‖ζ⁻¹‖/2) ≤ a := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show ‖ζ⁻¹‖/2 ≤ (3/4:ℝ)^2 by linarith)) hρ.le).trans_eq ?_
    rw [Real.sqrt_sq (by norm_num : 0 ≤ (3/4 : ℝ))]
    exact mul_comm _ _
  let tr := wardOrdinaryPretrimTrim labels
  let col := wardOrdinaryPretrimColors labels
  let G := nativePositionTrimGeometryT T R hR
  let A (l : WardOrdinaryPretrimLabel labels) (Y : NativePositionWords labels) :=
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor Y l).variation
  have hSlots l : Nonempty (Fin (deg l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, (wardOrdinaryPretrimDegree_pos_even labels l).1⟩⟩
  have hWeight (l : WardOrdinaryPretrimLabel labels) :
      ENNReal.ofReal (a^(deg l)*(Real.sqrt R)^(deg l)*R^(ordinaryJetOrder (dirs l)+0)/R^2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfA (Y : NativePositionWords labels) (hY : M (tor Y) < ⊤) (l : WardOrdinaryPretrimLabel labels) :
      A l Y < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun l => nativeJetMass T κ a R R (dirs l) (tor Y l)) l).trans_lt hY).ne
    (hWeight l)
  have hMeasure (Y : NativePositionWords labels) (hY : M (tor Y) < ⊤)
      (l : WardOrdinaryPretrimLabel labels) : IsFiniteMeasure (tor Y l).variation := by
    letI := hSlots l
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le _).trans_lt (hfA Y hY l)
  letI := hMeasure U hU
  letI := hMeasure V hV
  let diff := M (tor U-tor V)
  have hPretrim : nativeJetFamilyMass deg T κ ρ (R/2) R dirs
      (fun l => ζ⁻¹^(deg l/2) • (tor U l-tor V l)) ≤ 4*diff := by
    simp only [diff, M, nativeJetFamilyMass, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [nativeJetMass_smul_eq]
    simp only [nativeJetMass, Nat.add_zero, Pi.sub_apply, ← mul_assoc]
    have hLeft : ‖ζ⁻¹^(deg l/2)‖ₑ * ENNReal.ofReal
        (ρ^(deg l)*(Real.sqrt (R/2))^(deg l)*(R/2)^(ordinaryJetOrder (dirs l))/(R/2)^2) =
        ENNReal.ofReal (‖ζ⁻¹‖^(deg l/2)*
          (ρ^(deg l)*(Real.sqrt (R/2))^(deg l)*(R/2)^(ordinaryJetOrder (dirs l))/(R/2)^2)) := by
      rw [← ofReal_norm, norm_pow, ENNReal.ofReal_mul (by positivity)]
    have hRight : 4 * ENNReal.ofReal
        (a^(deg l)*(Real.sqrt R)^(deg l)*R^(ordinaryJetOrder (dirs l))/R^2) =
        ENNReal.ofReal (4*(a^(deg l)*(Real.sqrt R)^(deg l)*R^(ordinaryJetOrder (dirs l))/R^2)) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [hLeft, hRight]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hf := (wardOrdinaryPretrimDegree_pos_even labels l).2
    refine ((mul_comm _ _).le.trans
      (nativePositionPretrim_weight_le (deg l) 0 (ordinaryJetOrder (dirs l)) hf ρ R hρ.le hR ζ⁻¹)).trans ?_
    simp only [pow_zero, mul_one]
    calc
      _ ≤ (4/R^2)*((a*Real.sqrt R)^(deg l)*R^(ordinaryJetOrder (dirs l))) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  let tw (Y : NativePositionWords labels) := nativePositionTrimFamily tr G ζ (tor Y)
  let m (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0) :=
    nativeJetMass T κ ρ (R/2) (R/2) (out.directions 0 l) (F U l-F V l)
  let S₁ := ∑' i : I 0, ∑' b, m (.carry i b)
  let S₂ := ∑' r : ℕ, ∑' p : NativePositionShellTuple I 0 r,
    ∑' b : NativePositionWickBranch labels 0 p, m (.wick r p b.1.val b.1.property b.2)
  have hNonlocal : S₁+S₂ ≤ K*diff := by
    calc
      _ = nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel tr => deg b.1)
          T κ ρ (R/2) (R/2) (fun b => (tr b.1).directions b.2) (tw U-tw V) := by
        rw [← ordinary_pretrimBranch_tsum labels m, nativeJetFamilyMass]
        refine tsum_congr ?_
        rintro ⟨l,e⟩
        rcases l with i | ⟨r,p,K⟩
        · simp only [m, F, nativePositionShellRowsT_withContacts, nativePositionShellRowsT_of_kineticContacts,
            nativePositionShellRowsT, nativePositionShellCoefficients, ite_true, one_pow, one_smul]
          rfl
        · simp only [m, F, nativePositionShellRowsT_withContacts, nativePositionShellRowsT_of_kineticContacts,
            nativePositionShellRowsT, nativePositionShellCoefficients, nativePositionTupleSector_zero, ite_true]
          rfl
      _ ≤ _ := by
        have h := nativePositionTrimFamily_torus_difference_mass_le tr
          (fun l => (wardOrdinaryPretrimDegree_pos_even labels l).1) T κ ρ R hR hκ hρ.le ζ
          (tor U) (tor V) (hfA U hU) (hfA V hV)
        refine h.trans ((mul_le_mul' le_rfl hPretrim).trans_eq ?_)
        dsimp only [K]
        rw [show (32 : ℝ≥0∞) = 8*4 by norm_num]
        ac_rfl
  let amp (Y : NativePositionWords labels) (n : NativePositionLocalLabel 0) (l : WardOrdinaryPretrimLabel labels) :=
    nativePositionContactAmplitude (m := 0) (tr l) G (col l) ζ (tor Y l) n
  let q (Y : NativePositionWords labels) :=
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L) G
      (nativeDivisor D g j) ζ Y
  have hSum (Y : NativePositionWords labels) (hY : M (tor Y) < ⊤) (n : NativePositionLocalLabel 0) :
      Summable (amp Y n) := by
    let pref := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹^(2 : ℕ)‖ₑ * (24*(1+2*ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a*Real.sqrt R)^2) ((a*Real.sqrt R)^4)*min 1 R)⁻¹)
    apply Summable.of_norm
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have hAbs : ∑' l, ‖amp Y n l‖ₑ ≤ pref*ENNReal.ofReal (R^2)*M (tor Y) := by
      simp only [M, nativeJetFamilyMass, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun l => ?_
      have h := nativePositionContactAmplitudeT_enorm_le_engineeringMass (m := 0) (tr l) T κ R a
        hR hκ ha (col l) ζ (tor Y l) n
      refine h.trans_eq ?_
      change pref * (ENNReal.ofReal ((a*Real.sqrt R)^(deg l)*R^(ordinaryJetOrder (dirs l))) * A l Y) =
        (pref*ENNReal.ofReal (R^2))*nativeJetMass T κ a R R (dirs l) (tor Y l)
      let u := ENNReal.ofReal (a^(deg l)*(Real.sqrt R)^(deg l)*R^(ordinaryJetOrder (dirs l))/R^2)
      have hu : ENNReal.ofReal (R^2)*u =
          ENNReal.ofReal ((a*Real.sqrt R)^(deg l)*R^(ordinaryJetOrder (dirs l))) := by
        dsimp only [u]
        rw [← ENNReal.ofReal_mul (sq_nonneg R)]
        congr 1
        rw [mul_pow, mul_comm (R^2), div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
        simp only [a, mul_pow]
      change _ = (pref*ENNReal.ofReal (R^2))*(u*A l Y)
      rw [← hu]
      ac_rfl
    exact (hAbs.trans_lt (ENNReal.mul_lt_top (by dsimp only [pref]; finiteness) hY)).ne
  have hWeak : nativeJetFamilyMass deg T κ (ρ/2) R R dirs (tor U-tor V) ≤ diff := by
    unfold nativeJetFamilyMass
    refine ENNReal.tsum_le_tsum fun l => ?_
    unfold nativeJetMass
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; linarith)) le_rfl
  let kin := nativePositionKineticContacts D g (j+1)
  have hContact : (∑' n : NativePositionLocalLabel 0, m (.contact n)) ≤ N*(6144*diff) := by
    change nativeJetFamilyMass (nativePositionLocalWordLabels.degree 0) T κ ρ (R/2) (R/2)
      (nativePositionLocalWordLabels.directions 0)
      (nativePositionContactAtoms nativePositionLocalWordLabels (fun n l => q U n l-kin n l) 0 -
        nativePositionContactAtoms nativePositionLocalWordLabels (fun n l => q V n l-kin n l) 0) ≤ _
    rw [nativePositionContactAtoms_torus_differenceMass_eq]
    simp only [Fin.val_zero, sub_sub_sub_cancel_right]
    rw [← show (∑' _ : NativePositionLocalLabel 0, 6144*diff) = N*(6144*diff) by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
    refine ENNReal.tsum_le_tsum fun n => ?_
    have hAT : q U 0 n = ∑' l, amp U n l :=
      wardOrdinaryShellTaylorContact_eq_pretrimSum labels _ G _ ζ U n (hSum U hU n)
    have hBT : q V 0 n = ∑' l, amp V n l :=
      wardOrdinaryShellTaylorContact_eq_pretrimSum labels _ G _ ζ V n (hSum V hV n)
    rw [hAT,hBT]
    exact (wardOrdinaryContactSeries_differenceMass_le_of_summable deg col dirs tr T R κ ρ
      hR hκ hρ ζ (hζ.trans (by norm_num)) (tor U) (tor V) n (hSum U hU n) (hSum V hV n)).trans
        (mul_le_mul' le_rfl hWeak)
  change (∑' l, m l) ≤ _
  rw [nativePositionShellLabel_tsum, ← add_assoc]
  exact (add_le_add hNonlocal hContact).trans_eq (by
    change K*diff+N*(6144*diff) = (K+N*6144)*diff
    simp only [add_mul]; ac_rfl)

end TiltedIsing.Impl.RG.Weak51.WardMerger
