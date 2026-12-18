-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryPretrimRows
public import TiltedIsing.Impl.RG.WardOrdinaryContactSummability
import TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.PositionOrdinaryLogReadout
import Mathlib.Tactic

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

private theorem ordinary_pretrimBranch_tsum
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (w : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0 → ℝ≥0∞) :
    (∑' b : NativePositionTrimFamilyLabel (wardOrdinaryPretrimTrim labels),
      (match b with
        | ⟨.inl i, e⟩ => w (.carry i e)
        | ⟨.inr ⟨r,p,K⟩, e⟩ => w (.wick r p K.val K.property e))) =
      (∑' i : I 0, ∑' b, w (.carry i b)) +
        (∑' r : ℕ, ∑' p : NativePositionShellTuple I 0 r,
          ∑' l : NativePositionWickBranch labels 0 p, w (.wick r p l.1.val l.1.property l.2)) := by
  rw [ENNReal.tsum_sigma']
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [ENNReal.tsum_sigma']
  rfl

/-- The same-input forcing of the actual ordinary shell is charged to
the signed pretrim defect and the absolute planar pretrim mass. Both
the normalized nonlocal branches and the Taylor contacts are included. -/
theorem wardOrdinaryShell_windingMass_le_of_pretrimMass
    (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : κ < κ') :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L ρ : ℝ), 0 < ρ →
      let T := (packet7InitialRadius D/2)*L
      let R := ((2 : ℝ)^j)⁻¹
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
        (U : NativePositionWords labels),
      let ζ := nativeDivisor D g (j+1)
      ζ ≠ 0 →
      let a := ρ*Real.sqrt (‖ζ⁻¹‖/2)
      let tor := wardOrdinaryPretrimRow labels (nativePositionShellGeometryT D g j L) U
      let pla := wardOrdinaryPretrimRow labels (nativePositionShellGeometryP D g j) U
      let w (l : WardOrdinaryPretrimLabel labels) := ENNReal.ofReal
        ((a*Real.sqrt R)^(wardOrdinaryPretrimDegree labels l)*R^(ordinaryJetOrder (wardOrdinaryPretrimDirs labels l)))
      let Δ := ∑' l, w l * ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor l-pla l).variation
      let E := ∑' l, w l * ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(pla l).variation
      Δ < ⊤ → E < ⊤ →
      let out := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let kin := nativePositionKineticContacts D g (j+1)
      let p m l := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) ζ U m l - kin m l
      let F := nativePositionShellRowsT_withContacts labels D g j L U
      let Q := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U p
      let wind := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) +
        ENNReal.ofReal (Real.exp (-2*(κ'-κ)*(Real.sqrt (R*T/2)-1)))
      nativeJetFamilyMass (out.degree 0) T κ ρ (R/2) (R/2) (out.directions 0) (F 0-Q 0) ≤
        C * ENNReal.ofReal (4/R^2) * (Δ+3*(wind*E)) := by
  classical
  obtain ⟨K, hK, hTrim⟩ := wardTrimFamily_windingMass_le_of_pretrim κ κ' hκ hκ'
  let N : ℝ≥0∞ := Fintype.card (NativePositionLocalLabel 0)
  refine ⟨K+N*48, ENNReal.add_lt_top.mpr ⟨hK, by dsimp only [N]; finiteness⟩, ?_⟩
  intro I labels D g j L ρ hρ T R _ _ _ U ζ hζ a tor pla w Δ E hΔ hE out kin p F Q wind
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have ha : 0 < a := mul_pos hρ (Real.sqrt_pos.mpr (half_pos (norm_pos_iff.mpr (inv_ne_zero hζ))))
  let deg := wardOrdinaryPretrimDegree labels
  let dirs := wardOrdinaryPretrimDirs labels
  let tr := wardOrdinaryPretrimTrim labels
  let col := wardOrdinaryPretrimColors labels
  let GT := nativePositionTrimGeometryT T R hR
  let df l := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor l-pla l).variation
  let pf l := ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(pla l).variation
  let tf l := ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(tor l).variation
  have hSlots (l : WardOrdinaryPretrimLabel labels) : Nonempty (Fin (deg l) ⊕ Fin 0) :=
    ⟨.inl ⟨0, (wardOrdinaryPretrimDegree_pos_even labels l).1⟩⟩
  have heven l : Even (deg l) := (wardOrdinaryPretrimDegree_pos_even labels l).2
  have hw l : w l ≠ 0 := by unfold w; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hDf l : df l < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun l => w l*df l) l).trans_lt hΔ).ne (hw l)
  have hPf l : pf l < ⊤ := ENNReal.lt_top_of_mul_ne_top_right
    ((ENNReal.le_tsum (f := fun l => w l*pf l) l).trans_lt hE).ne (hw l)
  have hTf (l : WardOrdinaryPretrimLabel labels) : tf l ≤ df l+pf l := by
    haveI := hSlots l
    dsimp only [tf, df, pf]
    nth_rw 1 [show tor l = (tor l-pla l)+pla l by abel]
    refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    exact add_le_add le_rfl (lintegral_mono fun x =>
      (referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • x)).trans
        (referencePlanar_steinerWeight_mono_parameter _ _ hκ'.le _))
  have hTs : (∑' l, w l*tf l) < ⊤ := by
    refine (ENNReal.tsum_le_tsum (fun l => mul_le_mul' le_rfl (hTf l))).trans_lt ?_
    simp only [mul_add, ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hΔ,hE⟩
  letI (l : WardOrdinaryPretrimLabel labels) : IsFiniteMeasure (tor l).variation := by
    haveI := hSlots l
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le _).trans_lt
      ((hTf l).trans_lt (ENNReal.add_lt_top.mpr ⟨hDf l,hPf l⟩))
  letI (l : WardOrdinaryPretrimLabel labels) : IsFiniteMeasure (pla l).variation := by
    haveI := hSlots l
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ' (hκ.trans hκ').le _).trans_lt (hPf l)
  let tw := nativePositionTrimFamily tr GT ζ tor
  let pw := nativePositionTrimFamily tr nativePositionTrimGeometryP ζ pla
  let t := ENNReal.ofReal (4/R^2)
  let target := Δ+3*(wind*E)
  have hWind : ENNReal.ofReal (Real.exp (-(κ'-κ)*Real.sqrt (R*T))) ≤ wind := by
    have hSq : Real.sqrt (R*(T/4)) = Real.sqrt (R*T)/2 := by
      rw [show R*(T/4) = R*T/4 by ring, Real.sqrt_div (Fact.out : 0 < R*T).le]
      norm_num
    have hEq : -(κ'-κ)*Real.sqrt (R*T) = -2*(κ'-κ)*Real.sqrt (R*(T/4)) := by rw [hSq]; ring
    rw [hEq]
    exact le_self_add
  have hDepthBound : nativeJetFamilyMass (fun b : NativePositionTrimFamilyLabel tr => deg b.1)
      T κ ρ (R/2) (R/2) (fun b => (tr b.1).directions b.2) (tw-pw) ≤ K*t*target := by
    have h := hTrim tr heven hSlots T R ρ hR hρ.le ζ tor pla
      (fun l => (hTf l).trans_lt (ENNReal.add_lt_top.mpr ⟨hDf l,hPf l⟩)) hPf
    refine h.trans ?_
    simp only [pow_zero, mul_one]
    exact mul_le_mul' le_rfl (add_le_add le_rfl
      ((mul_le_mul' hWind le_rfl).trans (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 3))))
  let A (n : NativePositionLocalLabel 0) (l : WardOrdinaryPretrimLabel labels) :=
    nativePositionContactAmplitude (m := 0) (tr l) GT (col l) ζ (tor l) n
  let B (n : NativePositionLocalLabel 0) (l : WardOrdinaryPretrimLabel labels) :=
    nativePositionContactAmplitude (m := 0) (tr l) nativePositionTrimGeometryP (col l) ζ (pla l) n
  have hSum (n : NativePositionLocalLabel 0) : Summable (A n) ∧ Summable (B n) ∧
      Summable (fun l => A n l-B n l) :=
    wardOrdinaryContactSeries_summable_of_pretrimMass deg heven col dirs tr T R κ κ' ρ
      hR hκ hκ' hρ ζ hζ tor pla hTs hΔ hE n
  let aT := nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L) GT
    (nativeDivisor D g j) ζ U
  let aP := nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
    nativePositionTrimGeometryP (nativeDivisor D g j) ζ U
  let price n := ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (nativePositionLocalWordLabels.directions 0 n))
  have hContactSingle (n : NativePositionLocalLabel 0) :
      price n * ‖aT 0 n - aP 0 n‖ₑ ≤ 48*t*target := by
    have hAT : aT 0 n = ∑' l, A n l := wardOrdinaryShellTaylorContact_eq_pretrimSum
      labels _ GT (nativeDivisor D g j) ζ U n (hSum n).1
    have hBP : aP 0 n = ∑' l, B n l := wardOrdinaryShellTaylorContact_eq_pretrimSum
      labels _ nativePositionTrimGeometryP (nativeDivisor D g j) ζ U n (hSum n).2.1
    rw [hAT, hBP]
    have h := wardOrdinaryContactSeries_windingMass_le_of_summable deg heven col dirs tr T R κ κ' ρ
      hR hκ.le hκ' hρ.le ζ tor pla
      (fun l => (hTf l).trans_lt (ENNReal.add_lt_top.mpr ⟨hDf l,hPf l⟩)) hPf n (hSum n).1 (hSum n).2.1
    have he : (∑' l, w l*(df l+3*(wind*pf l))) = Δ+3*(wind*E) := by
      simp only [mul_add, ENNReal.tsum_add]
      change Δ + _ = Δ + _
      congr 1
      simp only [E, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => by dsimp only [pf]; ac_rfl
    exact h.trans_eq (congrArg (48*t*·) he)
  let m (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0) :=
    nativeJetMass T κ ρ (R/2) (R/2) (out.directions 0 l) (F 0 l-Q 0 l)
  let S₁ := ∑' i : I 0, ∑' b, m (.carry i b)
  let S₂ := ∑' r : ℕ, ∑' p : NativePositionShellTuple I 0 r,
    ∑' b : NativePositionWickBranch labels 0 p, m (.wick r p b.1.val b.1.property b.2)
  have hNonlocal : S₁+S₂ = nativeJetFamilyMass
      (fun b : NativePositionTrimFamilyLabel tr => deg b.1)
      T κ ρ (R/2) (R/2) (fun b => (tr b.1).directions b.2) (tw-pw) := by
    rw [← ordinary_pretrimBranch_tsum labels m, nativeJetFamilyMass]
    refine tsum_congr ?_
    rintro ⟨l,e⟩
    rcases l with i | ⟨r,p,K⟩
    · simp only [m, F, Q, nativePositionShellRowsT_withContacts, nativePositionShellRowsT_of_kineticContacts,
        nativePositionShellRowsT, nativePositionShellRowsP, nativePositionPlaneOutputDivisor_eq,
        nativePositionShellCoefficients, ite_true, one_pow, one_smul]
      rfl
    · simp only [m, F, Q, nativePositionShellRowsT_withContacts, nativePositionShellRowsT_of_kineticContacts,
        nativePositionShellRowsT, nativePositionShellRowsP, nativePositionPlaneOutputDivisor_eq,
        nativePositionShellCoefficients, nativePositionTupleSector_zero, ite_true]
      rfl
  have hContact : (∑' n : NativePositionLocalLabel 0, m (.contact n)) ≤ N*(48*t*target) := by
    let q n l := aT n l - kin n l
    change nativeJetFamilyMass (nativePositionLocalWordLabels.degree 0) T κ ρ (R/2) (R/2)
      (nativePositionLocalWordLabels.directions 0) (nativePositionContactAtoms nativePositionLocalWordLabels q 0 -
        nativePositionContactAtoms nativePositionLocalWordLabels p 0) ≤ _
    rw [nativePositionContactAtoms_torus_differenceMass_eq]
    simp only [q, p, Fin.val_zero, sub_sub_sub_cancel_right]
    rw [← show (∑' _ : NativePositionLocalLabel 0, 48*t*target) = N*(48*t*target) by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
    exact ENNReal.tsum_le_tsum hContactSingle
  change (∑' l, m l) ≤ _
  rw [nativePositionShellLabel_tsum, ← add_assoc]
  change S₁+S₂+_ ≤ _
  rw [hNonlocal]
  exact (add_le_add hDepthBound hContact).trans_eq (by
    change K*t*target+N*(48*t*target) = (K+N*48)*t*target
    simp only [add_mul]; ac_rfl)

end TiltedIsing.Impl.RG.Weak51.WardMerger
