-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeContactReadback
import all TiltedIsing.Impl.Reference.NativeContactReadback
import all TiltedIsing.Impl.Reference.NativeSeedProbeMass
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import Mathlib.Tactic

/-! # Contact probes at the four antiperiodic corner modes -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem rawPhase_cornerMode_norm (T : ℝ) (hT : 0 < T) (n : ℤ × ℤ)
    (h₁ : n.1 = -1 ∨ n.1 = 0) (h₂ : n.2 = -1 ∨ n.2 = 0) (i : Fin 2) (s : Bool) :
    ‖referenceDensityTorusRawFourierPhase T n
      (if s then (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i else -(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i)‖ =
      Real.pi / T := by
  have hap : 0 ≤ 2 * Real.pi / T := by positivity
  rcases n with ⟨n₁, n₂⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> dsimp only at h₁ h₂ <;>
    subst n₁ <;> subst n₂ <;> fin_cases i <;> cases s <;>
    norm_num [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
      referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, Complex.norm_real,
      abs_mul, abs_of_nonneg hap, abs_of_pos hT] <;> ring

private theorem rawPhase_cornerMode_prod_norm (T : ℝ) (hT : 0 < T) (n : ℤ × ℤ)
    (h₁ : n.1 = -1 ∨ n.1 = 0) (h₂ : n.2 = -1 ∨ n.2 = 0) (s : Bool) (d : List (Fin 2)) :
    ‖((d.map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)).map (fun v =>
      referenceDensityTorusRawFourierPhase T n (if s then v else -v))).prod‖ =
      (Real.pi / T) ^ d.length := by
  induction d with
  | nil => simp
  | cons i d ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ] at ih ⊢
    rw [ih, rawPhase_cornerMode_norm T hT n h₁ h₂ i s, mul_comm]

/-- Bound one occurrence at any of the four antiperiodic corner modes. -/
theorem nativeOrdinaryOccurrenceJet_cornerMode_norm_le (c L T : ℝ) (hT : 0 < T) (a : ℂ)
    (β : Bool × Bool) (d : List (Fin 2)) (x : ℝ × ℝ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (h₁ : n.1 = -1 ∨ n.1 = 0) (h₂ : n.2 = -1 ∨ n.2 = 0) (w : ℤˣ) (b : Bool) :
    ‖nativeOrdinaryOccurrenceJet c L T a β (d.map ![(1,0),(0,1)]) x
      (phiIdx (irEquiv c L (⟨n, hn⟩, w)) b)‖ ≤
      (T^2)⁻¹ * ‖a‖⁻¹ * (Real.pi / T) ^ d.length := by
  classical
  let J : IRPair c L := (⟨n, hn⟩, w)
  unfold nativeOrdinaryOccurrenceJet
  rw [Finset.sum_apply, Finset.sum_eq_single J]
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [norm_mul, norm_mul]
    have hs : ‖(if β.2 then -a⁻¹ else a⁻¹)‖ = ‖a‖⁻¹ := by split_ifs <;> simp
    have h1 : ‖(Pi.single (phiIdx (irEquiv c L J) (!β.2)) (1 : ℂ) :
        Gen (irDim c L)) (phiIdx (irEquiv c L J) b)‖ ≤ 1 := by
      by_cases hb : phiIdx (irEquiv c L J) b = phiIdx (irEquiv c L J) (!β.2)
      · rw [hb, Pi.single_eq_same, norm_one]
      · rw [Pi.single_eq_of_ne hb, norm_zero]; exact zero_le_one
    have h0 : ‖(if decide (J.2 = 1) = β.1 then
        ((T : ℂ)^2)⁻¹ * Complex.exp (referenceDensityTorusRawFourierPhase T J.1.val
          (if β.2 then x else -x)) *
          ((d.map ![(1,0),(0,1)]).map (fun v => referenceDensityTorusRawFourierPhase T J.1.val
            (if β.2 then v else -v))).prod
        else 0)‖ ≤ (T^2)⁻¹ * (Real.pi / T) ^ d.length := by
      by_cases hJ : decide (J.2 = 1) = β.1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hJ), norm_mul, norm_mul, exp_rawPhase_norm, mul_one]
        change ‖((T : ℂ)^2)⁻¹‖ * ‖((d.map ![(1,0),(0,1)]).map (fun v =>
          referenceDensityTorusRawFourierPhase T n (if β.2 then v else -v))).prod‖ ≤ _
        rw [rawPhase_cornerMode_prod_norm T hT n h₁ h₂, norm_inv, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hT]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hJ), norm_zero]; positivity
    rw [hs]
    calc _ ≤ (T^2)⁻¹ * (Real.pi / T) ^ d.length * (‖a‖⁻¹ * 1) := by gcongr
      _ = _ := by ring
  · intro j _ hj
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_eq_of_ne, mul_zero, mul_zero]
    intro h
    exact hj ((irEquiv c L).injective (phiIdx_inj.mp h).1.symm)
  · intro h; exact absurd (Finset.mem_univ J) h

/-- A two-field contact probe costs one factor of the corner momentum for each
occurrence derivative. All other field degrees have zero probe. -/
theorem nativeMarkedContactModeRead_pairedJetWord_norm_le
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (h₁ : n.1 = -1 ∨ n.1 = 0) (h₂ : n.2 = -1 ∨ n.2 = 0) (v w : ℤˣ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    ‖nativeMarkedContactModeRead c L n hn v w (nativeSuccessorPairedJetWord c L T a β dirs U)‖ ≤
      2 * (L/T)^2 * ‖a‖⁻¹^2 * (Real.pi / T) ^ ordinaryJetOrder dirs * U.variation.real Set.univ := by
  classical
  have hT : 0 < T := Fact.out
  let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) false
  let k := phiIdx (irEquiv c L (⟨n, hn⟩, w)) true
  let u : Finset (Fin (4*irDim c L)) := {i, k}
  have hik : i ≠ k := mixed_phiIdx_ne _ _
  let X := nativeSuccessorPairedJetWord c L T a β dirs U
  have hRead : ‖nativeMarkedContactModeRead c L n hn v w X‖ = L^2 * ‖(basis _).coord u X‖ := by
    change ‖((if v = -1 ∧ w = 1 then (L : ℂ)^2 else -(L : ℂ)^2) *
      (if i < k then 1 else -1)) * (basis _).coord u X‖ = _
    rw [norm_mul, norm_mul]
    split_ifs <;> simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hRead]
  by_cases hf : f = 2
  · subst f
    dsimp only [X]
    rw [coord_nativeSuccessorPairedJetWord,
      nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β dirs U
        (fun y z => nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u
          (mixedPair_neutral c L T n hn v w) 2 β _ y z)]
    let B (l : Fin 2) : ℝ := (T^2)⁻¹ * ‖a‖⁻¹ * (Real.pi / T) ^ (dirs l).length
    have hTest (y : (Fin 2 ⊕ Fin m) → ℝ × ℝ) :
        ‖nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
          (fun j => (dirs j).map ![(1,0),(0,1)]) (y ∘ Sum.inl)‖ ≤ 2 * (B 0 * B 1) := by
      unfold nativeOrdinaryLabelledRetainedRead
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_zero_apply, mul_one]
      let p (l : Fin 2) := nativeOrdinaryOccurrenceJet c L T a (β l)
        ((dirs l).map ![(1,0),(0,1)]) (y (.inl l))
      change ‖(basis _).coord u (ExteriorAlgebra.ι ℂ (p 0) * ExteriorAlgebra.ι ℂ (p 1))‖ ≤ _
      have hi (l : Fin 2) : ‖p l i‖ ≤ B l :=
        nativeOrdinaryOccurrenceJet_cornerMode_norm_le c L T hT a (β l) (dirs l) _ n hn h₁ h₂ v false
      have hk (l : Fin 2) : ‖p l k‖ ≤ B l :=
        nativeOrdinaryOccurrenceJet_cornerMode_norm_le c L T hT a (β l) (dirs l) _ n hn h₁ h₂ w true
      rcases lt_or_gt_of_ne hik with h | h
      · have hp : (basis _).coord u (ExteriorAlgebra.ι ℂ (p 0) * ExteriorAlgebra.ι ℂ (p 1)) =
            p 0 i * p 1 k - p 0 k * p 1 i :=
          exteriorCoord_pair' (d := 2*irDim c L) (by omega) h (p 0) (p 1)
        rw [hp]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, two_mul]
        exact add_le_add (mul_le_mul_of_nonneg (hi 0) (hk 1) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg (hk 0) (hi 1) (norm_nonneg _) (by positivity))
      · have hp : (basis _).coord {k, i} (ExteriorAlgebra.ι ℂ (p 0) * ExteriorAlgebra.ι ℂ (p 1)) =
            p 0 k * p 1 i - p 0 i * p 1 k :=
          exteriorCoord_pair' (d := 2*irDim c L) (by omega) h (p 0) (p 1)
        rw [show u = {k, i} from Finset.pair_comm _ _, hp]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul, two_mul]
        exact add_le_add (mul_le_mul_of_nonneg (hk 0) (hi 1) (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg (hi 0) (hk 1) (norm_nonneg _) (by positivity))
    have hInt := VectorMeasure.norm_integral_le_of_norm_le_const (μ := U)
      (B := ContinuousLinearMap.mul ℝ ℂ) (Filter.Eventually.of_forall hTest)
    have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    have hOrd : ordinaryJetOrder dirs = (dirs 0).length + (dirs 1).length := by
      simp [ordinaryJetOrder, Fin.sum_univ_two]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    calc _ ≤ L^2 * (T^2 * (2 * (B 0 * B 1) * 1 * U.variation.real Set.univ)) := by
          gcongr
          refine hInt.trans ?_
          gcongr
      _ = _ := by
        simp only [B, hOrd, pow_add]
        field_simp [hT.ne']
  · rw [show (basis _).coord u X = 0 from nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne
      c L T a β dirs U (u := u) (by rw [show u = {i, k} from rfl, Finset.card_pair hik]; exact Ne.symm hf),
      norm_zero, mul_zero]
    positivity

/-- The probe-to-mass bound retains the power of the ratio between the
corner momentum and the engineering scale. -/
theorem nativeMarkedContactModeRead_pairedJetWord_enorm_le_mass
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (h₁ : n.1 = -1 ∨ n.1 = 0) (h₂ : n.2 = -1 ∨ n.2 = 0) (v w : ℤˣ)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (Tm κ ρ s r η : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hπ : Real.pi / T ≤ η*s) :
    ‖nativeMarkedContactModeRead c L n hn v w
        (nativeSuccessorPairedJetWord c L T a β dirs U)‖ₑ ≤
      ENNReal.ofReal (2 * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2 * η^ordinaryJetOrder dirs) *
        nativeJetMass Tm κ ρ s r dirs U := by
  have hT : 0 < T := Fact.out
  by_cases hf : f = 2
  · subst f
    let K := 2 * (L/T)^2 * ‖a‖⁻¹^2
    let o := ordinaryJetOrder dirs
    have hP : ρ^2 * (Real.sqrt s)^2 * s^(o + 1) / s^2 = ρ^2 * s^o := by
      rw [Real.sq_sqrt hs.le]
      field_simp
      ring
    have hW : U.variation Set.univ ≤
        ∫⁻ y, referenceUV_torusSteinerWeight (r*Tm) κ (fun i => r • y i) ∂U.variation := by
      rw [← lintegral_one]
      exact lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le _ _ hκ _
    have hη : 0 ≤ η := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ Real.pi / T).trans hπ) hs
    have hpow : (Real.pi / T)^o ≤ η^o * s^o := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hπ _
    have hNorm := nativeMarkedContactModeRead_pairedJetWord_norm_le c L T a n hn h₁ h₂ v w β dirs U
    unfold nativeJetMass
    change _ ≤ ENNReal.ofReal (K / ρ^2 * η^o) *
      (ENNReal.ofReal (ρ^2 * (Real.sqrt s)^2 * s^(o + 1) / s^2) * _)
    rw [hP, ← ofReal_norm]
    refine le_trans (ENNReal.ofReal_le_ofReal hNorm) ?_
    change ENNReal.ofReal (K * (Real.pi / T)^o * U.variation.real Set.univ) ≤ _
    calc
      _ ≤ ENNReal.ofReal ((K / ρ^2 * η^o) * (ρ^2 * s^o) * U.variation.real Set.univ) := by
        apply ENNReal.ofReal_le_ofReal
        have hc : K / ρ^2 * η^o * (ρ^2 * s^o) = K * (η^o * s^o) := by
          field_simp
        rw [hc]
        gcongr
      _ = ENNReal.ofReal (K / ρ^2 * η^o) *
          (ENNReal.ofReal (ρ^2 * s^o) * U.variation Set.univ) := by
        rw [ENNReal.ofReal_mul (by dsimp [K]; positivity), ENNReal.ofReal_mul (by positivity),
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_assoc]
      _ ≤ _ := by gcongr
  · let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) false
    let k := phiIdx (irEquiv c L (⟨n, hn⟩, w)) true
    have hzero := nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a β dirs U
      (u := {i, k}) (by rw [Finset.card_pair (mixed_phiIdx_ne _ _)]; exact Ne.symm hf)
    dsimp only [i, k] at hzero
    simp only [nativeMarkedContactModeRead, LinearMap.smul_apply, hzero, smul_zero, enorm_zero, zero_le]

/-- The sum of the probes of irrelevant marked words keeps one power of the
corner momentum relative to the engineering scale. -/
theorem nativeMarkedContactModeRead_hasSum_enorm_le_irrelevantMass
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (h₁ : n.1 = -1 ∨ n.1 = 0) (h₂ : n.2 = -1 ∨ n.2 = 0) (v w : ℤˣ)
    {ι : Type*} (f : ι → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) [∀ l, IsFiniteMeasure (U l).variation]
    (Tm κ ρ s r η : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hη : η ≤ 1) (hπ : Real.pi / T ≤ η*s)
    (hIrr : ∀ l, 3 ≤ f l / 2 + (ordinaryJetOrder (dirs l) + 1)) {p : ℂ}
    (h : HasSum (fun l => nativeMarkedContactModeRead c L n hn v w
      (nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l))) p) :
    ‖p‖ₑ ≤ ENNReal.ofReal (2 * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2 * η) *
      nativeJetFamilyMass f Tm κ ρ s r dirs U := by
  have hT : 0 < T := Fact.out
  have hη₀ : 0 ≤ η := nonneg_of_mul_nonneg_left ((by positivity : 0 ≤ Real.pi / T).trans hπ) hs
  rw [← h.tsum_eq]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  unfold nativeJetFamilyMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  by_cases hf : f l = 2
  · have ho : 1 ≤ ordinaryJetOrder (dirs l) := by
      have hi := hIrr l
      omega
    apply (nativeMarkedContactModeRead_pairedJetWord_enorm_le_mass
      c L T a n hn h₁ h₂ v w (β l) (dirs l) (U l) Tm κ ρ s r η hκ hρ hs hπ).trans
    refine mul_le_mul' ?_ le_rfl
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [pow_one] using pow_le_pow_of_le_one hη₀ hη ho
  · have hzero := nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a
      (β l) (dirs l) (U l) (u := {phiIdx (irEquiv c L (⟨n, hn⟩, v)) false,
        phiIdx (irEquiv c L (⟨n, hn⟩, w)) true})
      (by rw [Finset.card_pair (mixed_phiIdx_ne _ _)]; exact Ne.symm hf)
    simp only [nativeMarkedContactModeRead, LinearMap.smul_apply, hzero, smul_zero, enorm_zero, zero_le]

/-- A contact probe annihilates contact atoms of any different ordered
black and white chirality pair. -/
theorem nativeMarkedContactModeRead_atom_eq_zero_of_ne
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (n : ℤ × ℤ) (hn : n ∈ irModes c L) (v w v' w' : ℤˣ)
    (hp : (v, w) ≠ (v', w')) (α : ℂ) :
    nativeMarkedContactModeRead c L n hn v w
      (nativeSuccessorPairedJetWord c L T a (nativeMarkedContactColors v' w') (fun _ => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α)) = 0 := by
  classical
  simp only [nativeMarkedContactModeRead, LinearMap.smul_apply, smul_eq_mul]
  rw [nativePositionContactAtom_coord c L T a _ (mixedPair_neutral c L T n hn v w)]
  unfold nativeOrdinaryLabelledRetainedRead
  rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  let i := phiIdx (irEquiv c L (⟨n, hn⟩, v)) false
  let k := phiIdx (irEquiv c L (⟨n, hn⟩, w)) true
  let u := nativeOrdinaryOccurrenceJet c L T a (nativeMarkedContactColors v' w' 0) [] 0
  let z := nativeOrdinaryOccurrenceJet c L T a (nativeMarkedContactColors v' w' 1) [] 0
  change ((_ * (if i < k then 1 else -1)) * ((T : ℂ)^2 *
    ((basis _).coord {i,k} (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ z) * α))) = 0
  have hCoord {b d : Fin (4 * irDim c L)} (h : b < d) :
      (basis (irDim c L)).coord {b,d} (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ z) =
        u b * z d - u d * z b :=
    exteriorCoord_pair' (d := 2*irDim c L) (by omega) h u z
  have hOr : (if i < k then (1 : ℂ) else -1) *
      (basis _).coord {i,k} (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ z) =
      u i * z k - u k * z i := by
    rcases lt_or_gt_of_ne (mixed_phiIdx_ne (irEquiv c L (⟨n, hn⟩, v))
      (irEquiv c L (⟨n, hn⟩, w))) with h | h
    · rw [ite_eq_left h, hCoord h, one_mul]
    · rw [ite_eq_right h.not_gt, Finset.pair_comm, hCoord h]
      ring
  rw [show ∀ (b d e f g : ℂ), (b*d)*(e*(f*g)) = b*e*(d*f)*g by intros; ring, hOr]
  simp only [u, z, i, k, occurrenceJet_nil_zero_apply]
  rcases Int.units_eq_one_or v with rfl | rfl <;> rcases Int.units_eq_one_or w with rfl | rfl <;>
    rcases Int.units_eq_one_or v' with rfl | rfl <;> rcases Int.units_eq_one_or w' with rfl | rfl <;>
    norm_num [show (-1 : ℤˣ) ≠ 1 by decide] at hp <;>
    norm_num [nativeMarkedContactColors, show (-1 : ℤˣ) ≠ 1 by decide]

/-- At a fixed engineering scale, the corner momentum is eventually an
arbitrarily small fraction of that scale. -/
theorem eventually_cornerMomentum_le {a s η : ℝ} (ha : 0 < a) (hs : 0 < s) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.pi / (a*L) ≤ η*s := by
  have h : Tendsto (fun L : ℝ => (η*s)*(a*L)) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hη hs) (Tendsto.const_mul_atTop ha tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ), h.eventually_ge_atTop Real.pi] with L hL hπ
  exact ⟨hL, (div_le_iff₀ (mul_pos ha hL)).mpr hπ⟩

end TiltedIsing.Impl.Reference.Packet7R1
