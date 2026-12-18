-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
public import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
public import TiltedIsing.Impl.Reference.PositionShellContacts
import all TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import TiltedIsing.Impl.Reference.SelectedCenteredProjectedReadoutSum
import Mathlib.Tactic

/-! # The zero-mode probe of a torus word family is bounded by its mass

A two-field input word has no contracted one-vertex Wick row
(`NativePositionRetainedSubset.pairs_eq_zero_of_sum_eq_two`), so the unary class of
the marked seed atom is empty.

The outgoing zero-mode probe of a restored torus word of degree two is bounded by
`2 ‖ζ‖⁻¹ (L/T)² ‖a‖⁻² (π/T)^order` times the total variation of its coefficient measure
(`nativeOutgoingProbe_pairedJetWord_norm_le`); words of other degree have zero probe. With
`π ≤ T s` this is a fixed multiple of the labelled mass, uniformly in the period, and the
same holds for a summable family (`nativeOutgoingProbe_hasSum_enorm_le_familyMass`).

Finally the appended trim atom merges with the `(w,w)` contact atom of the family: the
merged amplitude is minus the unit amplitude times the probe of the remaining rows
(`hasSum_remainderReads_merged`). -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-! ### No unary rows on a two-field word -/

/-- A retained subset of a tuple with two fields in total has no contracted pair. -/
theorem NativePositionRetainedSubset.pairs_eq_zero_of_sum_eq_two {r : ℕ}
    {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (h : ∑ i, f i = 2) : K.pairs = 0 := by
  have h1 := K.pairs_add_degree
  have h2 := K.degree_pos
  obtain ⟨k, hk⟩ := K.degree_even
  omega

/-- **No unary rows on a two-field word.** A one-vertex tuple whose word has two fields
has no retained subset with a contracted pair; hence a shell has no unary `wick` row
on a seed atom. -/
theorem nativePositionUnaryTuple_not_contracted_of_degree_two {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) {m : Fin 2} (p : NativePositionShellTuple I m 0)
    (hp : labels.degree _ (p 0) = 2)
    (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
      (fun i => labels.colors _ (p i))) : ¬ 0 < K.pairs := by
  rw [K.pairs_eq_zero_of_sum_eq_two (by simpa using hp)]
  exact lt_irrefl 0

/-! ### Pointwise bound of the zero-mode generator components -/

private theorem rawPhase_zeroMode_norm (T : ℝ) (hT : 0 < T) (i : Fin 2) (s : Bool) :
    ‖referenceDensityTorusRawFourierPhase T (0, 0)
      (if s then (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i else -(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i)‖ =
      Real.pi / T := by
  fin_cases i <;> cases s <;>
    simp [referenceDensityTorusRawFourierPhase, referenceDensityShellMomentum,
      referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate, Complex.norm_real,
      abs_of_pos hT] <;> ring

private theorem rawPhase_zeroMode_prod_norm (T : ℝ) (hT : 0 < T) (s : Bool) (d : List (Fin 2)) :
    ‖((d.map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)).map (fun v =>
      referenceDensityTorusRawFourierPhase T (0, 0) (if s then v else -v))).prod‖ =
      (Real.pi / T) ^ d.length := by
  induction d with
  | nil => simp
  | cons i d ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ] at ih ⊢
    rw [ih, rawPhase_zeroMode_norm T hT i s, mul_comm]

private theorem exp_rawPhase_norm (T : ℝ) (n : ℤ × ℤ) (x : ℝ × ℝ) :
    ‖Complex.exp (referenceDensityTorusRawFourierPhase T n x)‖ = 1 := by
  simp [referenceDensityTorusRawFourierPhase, Complex.norm_exp]

/-- The component of a zero-mode occurrence jet at a zero-mode generator index. -/
theorem nativeOrdinaryOccurrenceJet_zeroMode_norm_le (c L T : ℝ) (hT : 0 < T) (a : ℂ)
    (β : Bool × Bool) (d : List (Fin 2)) (x : ℝ × ℝ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L) (w : ℤˣ) (b : Bool) :
    ‖nativeOrdinaryOccurrenceJet c L T a β (d.map ![(1,0),(0,1)]) x
      (phiIdx (irEquiv c L (⟨(0, 0), hn⟩, w)) b)‖ ≤
      (T^2)⁻¹ * ‖a‖⁻¹ * (Real.pi / T) ^ d.length := by
  classical
  let J : IRPair c L := (⟨(0, 0), hn⟩, w)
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
          referenceDensityTorusRawFourierPhase T (0, 0) (if β.2 then v else -v))).prod‖ ≤ _
        rw [rawPhase_zeroMode_prod_norm T hT, norm_inv, norm_pow, Complex.norm_real,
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

/-! ### The zero-mode probe of a restored word -/

private theorem exteriorCoord_pair' {d k : ℕ} (hk : k = 2*d)
    {t₁ t₂ : Fin k} (h : t₁ < t₂) (u v : Fin k → ℂ) :
    (Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin k))).coord {t₁,t₂}
      (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v) =
      u t₁ * v t₂ - u t₂ * v t₁ := by
  subst k
  exact coord_pair_ι_mul_ι h u v

private theorem basis_coord_pair {m : ℕ} (i : Fin m) (u v : Gen m) :
    (basis m).coord {phiIdx i false, phiIdx i true}
      (ExteriorAlgebra.ι ℂ u * ExteriorAlgebra.ι ℂ v) =
      u (phiIdx i false) * v (phiIdx i true) - u (phiIdx i true) * v (phiIdx i false) :=
  exteriorCoord_pair' (d := 2*m) (by omega) (phiIdx_false_lt_true i) u v

private theorem zeroModePair_neutral (c L T : ℝ) (i : Fin (irDim c L)) :
    ∀ z, (∏ k ∈ ({phiIdx i false, phiIdx i true} : Finset (Fin (4*irDim c L))),
      nativeCenteredRetainedTranslation c L T z k) = 1 := by
  have h := phiPair_supported c L T i
  simp only [not_or, not_not] at h
  exact h.2.2

/-- **Probe of one restored word.** The outgoing zero-mode probe of a restored torus word is
bounded by `2 ‖ζ‖⁻¹ (L/T)² ‖a‖⁻² (π/T)^order` times the total variation of the coefficient. -/
theorem nativeOutgoingProbe_pairedJetWord_norm_le (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) (L T : ℝ) [Fact (0 < T)]
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L) (j : ℕ) (a : ℂ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    ‖nativeOutgoingProbe D g w L j
        (nativeSuccessorPairedJetWord (packet7InitialRadius D) L T a β dirs U)‖ ≤
      2 * ‖nativeDivisor D g j‖⁻¹ * (L/T)^2 * ‖a‖⁻¹^2 *
        (Real.pi / T) ^ ordinaryJetOrder dirs * U.variation.real Set.univ := by
  classical
  have hT : 0 < T := Fact.out
  set c := packet7InitialRadius D
  let J : IRPair c L := (⟨(0, 0), hn⟩, w)
  let u : Finset (Fin (4*irDim c L)) := {phiIdx (irEquiv c L J) false, phiIdx (irEquiv c L J) true}
  have hK : 0 ≤ 2 * ‖nativeDivisor D g j‖⁻¹ * (L/T)^2 * ‖a‖⁻¹^2 *
      (Real.pi / T) ^ ordinaryJetOrder dirs * U.variation.real Set.univ := by positivity
  have hProbe : nativeOutgoingProbe D g w L j
      (nativeSuccessorPairedJetWord c L T a β dirs U) =
      (nativeDivisor D g j)⁻¹ * ((L : ℂ)^2 * (-1)) *
        (basis _).coord u (nativeSuccessorPairedJetWord c L T a β dirs U) := by
    have hlt : ¬ phiIdx (irEquiv c L J) true < phiIdx (irEquiv c L J) false :=
      not_lt_of_ge (phiIdx_false_lt_true _).le
    have hn' : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L := hn
    simp only [nativeOutgoingProbe, nativeSourceProbe, LinearMap.smul_apply, smul_eq_mul]
    rw [dite_eq_left_of_eq_true (eq_true hn'), ite_eq_right_of_eq_false _ _ (eq_false hlt),
      LinearMap.smul_apply, smul_eq_mul, Finset.pair_comm]
    exact (mul_assoc _ _ _).symm
  rw [hProbe]
  by_cases hf : f = 2
  · subst hf
    rw [coord_nativeSuccessorPairedJetWord,
      nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u β dirs U
        (fun y v => nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u
          (zeroModePair_neutral c L T _) 2 β _ y v)]
    let B (l : Fin 2) : ℝ := (T^2)⁻¹ * ‖a‖⁻¹ * (Real.pi / T) ^ (dirs l).length
    have hTest (y : (Fin 2 ⊕ Fin m) → ℝ × ℝ) :
        ‖nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
          (fun i => (dirs i).map ![(1,0),(0,1)]) (y ∘ Sum.inl)‖ ≤ 2 * (B 0 * B 1) := by
      unfold nativeOrdinaryLabelledRetainedRead
      rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
        ExteriorAlgebra.ιMulti_zero_apply, mul_one]
      change ‖(basis _).coord u (ExteriorAlgebra.ι ℂ _ * ExteriorAlgebra.ι ℂ _)‖ ≤ _
      rw [basis_coord_pair]
      have hb (l : Fin 2) (b : Bool) := nativeOrdinaryOccurrenceJet_zeroMode_norm_le c L T hT a
        (β l) (dirs l) (y (.inl l)) hn w b
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, two_mul]
      have h0 := hb 0
      have h1 := hb 1
      simp only [Function.comp_apply] at h0 h1 ⊢
      gcongr
      · exact h0 false
      · exact h1 true
      · exact h0 true
      · exact h1 false
    have hInt := VectorMeasure.norm_integral_le_of_norm_le_const (μ := U)
      (B := ContinuousLinearMap.mul ℝ ℂ) (Filter.Eventually.of_forall hTest)
    have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
    have hOrd : ordinaryJetOrder dirs = (dirs 0).length + (dirs 1).length := by
      simp [ordinaryJetOrder, Fin.sum_univ_two]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real,
      norm_neg, norm_one, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hT]
    have hV : 0 ≤ U.variation.real Set.univ := measureReal_nonneg
    calc _ ≤ ‖nativeDivisor D g j‖⁻¹ * |L|^2 * (T^2 *
          (2 * (B 0 * B 1) * 1 * U.variation.real Set.univ)) := by
          gcongr
          refine hInt.trans ?_
          gcongr
      _ = _ := by
          simp only [B, hOrd, pow_add, sq_abs]
          have hT0 : T ≠ 0 := hT.ne'
          field_simp
  · rw [nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a β dirs U
      (u := u) (by rw [Finset.card_pair (by simp [phiIdx_inj])]; exact Ne.symm hf),
      mul_zero, norm_zero]
    exact hK

/-- Only words of degree two have a nonzero zero-mode probe. -/
theorem nativeOutgoingProbe_pairedJetWord_eq_zero_of_ne_two (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L T : ℝ) [Fact (0 < T)] (j : ℕ) (a : ℂ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) (hf : f ≠ 2) :
    nativeOutgoingProbe D g w L j
      (nativeSuccessorPairedJetWord (packet7InitialRadius D) L T a β dirs U) = 0 := by
  classical
  by_cases hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L
  · simp only [nativeOutgoingProbe, nativeSourceProbe, hn, ↓reduceDIte, LinearMap.smul_apply,
      smul_eq_mul]
    rw [nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne _ _ _ _ _ _ _
      (by rw [Finset.card_pair (by simp [phiIdx_inj])]; exact Ne.symm hf), mul_zero, mul_zero]
  · simp only [nativeOutgoingProbe, nativeSourceProbe, hn, ↓reduceDIte, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, mul_zero]

/-- **Probe bounded by the labelled mass.** For a marked word, once `π/T ≤ s`, the zero-mode
probe is at most `2 ‖ζ‖⁻¹ (L/T)² ‖a‖⁻² ρ⁻²` times its labelled mass, for any mass period,
Steiner rate and spatial radius. -/
theorem nativeOutgoingProbe_pairedJetWord_enorm_le_mass (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L T : ℝ) [Fact (0 < T)]
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L) (j : ℕ) (a : ℂ)
    {f : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (Tm κ ρ s r : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hπ : Real.pi / T ≤ s) :
    ‖nativeOutgoingProbe D g w L j
        (nativeSuccessorPairedJetWord (packet7InitialRadius D) L T a β dirs U)‖ₑ ≤
      ENNReal.ofReal (2 * ‖nativeDivisor D g j‖⁻¹ * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2) *
        nativeJetMass Tm κ ρ s r dirs U := by
  have hT : 0 < T := Fact.out
  by_cases hf : f = 2
  · subst hf
    have h := nativeOutgoingProbe_pairedJetWord_norm_le D g w L T hn j a β dirs U
    set K₀ := 2 * ‖nativeDivisor D g j‖⁻¹ * (L/T)^2 * ‖a‖⁻¹^2
    have hK₀ : 0 ≤ K₀ := by positivity
    set o := ordinaryJetOrder dirs
    have hP : ρ^2 * (Real.sqrt s)^2 * s^(o + 1) / s^2 = ρ^2 * s^o := by
      rw [Real.sq_sqrt hs.le]
      field_simp
      ring
    have hW : U.variation Set.univ ≤
        ∫⁻ y, referenceUV_torusSteinerWeight (r*Tm) κ (fun i => r • y i) ∂U.variation := by
      have hpoint (y : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) :
          1 ≤ referenceUV_torusSteinerWeight (r*Tm) κ (fun i => r • y i) :=
        referenceUV_torusSteinerWeight_one_le (r*Tm) κ hκ _
      simpa only [lintegral_one] using lintegral_mono (μ := U.variation) hpoint
    have hpow : (Real.pi / T)^o ≤ s^o := pow_le_pow_left₀ (by positivity) hπ _
    have hV : 0 ≤ U.variation.real Set.univ := measureReal_nonneg
    unfold nativeJetMass
    rw [hP]
    calc ‖nativeOutgoingProbe D g w L j
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L T a β dirs U)‖ₑ
        = ENNReal.ofReal ‖nativeOutgoingProbe D g w L j
          (nativeSuccessorPairedJetWord (packet7InitialRadius D) L T a β dirs U)‖ :=
          (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (K₀ / ρ^2 * (ρ^2 * s^o) * U.variation.real Set.univ) := by
          apply ENNReal.ofReal_le_ofReal
          have hc : K₀ / ρ^2 * (ρ^2 * s^o) = K₀ * s^o := by field_simp
          rw [hc]
          refine h.trans ?_
          gcongr
      _ = ENNReal.ofReal (K₀ / ρ^2) * (ENNReal.ofReal (ρ^2 * s^o) * U.variation Set.univ) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), mul_assoc]
      _ ≤ _ := by gcongr
  · rw [nativeOutgoingProbe_pairedJetWord_eq_zero_of_ne_two D g w L T j a β dirs U hf, enorm_zero]
    exact bot_le

/-- **Probe of a family bounded by the family mass.** -/
theorem nativeOutgoingProbe_hasSum_enorm_le_familyMass (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L T : ℝ) [Fact (0 < T)]
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L) (j : ℕ) (a : ℂ)
    {ι : Type*} (f : ι → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) [∀ l, IsFiniteMeasure (U l).variation]
    (Tm κ ρ s r : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hπ : Real.pi / T ≤ s) {p : ℂ}
    (h : HasSum (fun l => nativeOutgoingProbe D g w L j
      (nativeSuccessorPairedJetWord (packet7InitialRadius D) L T a (β l) (dirs l) (U l))) p) :
    ‖p‖ₑ ≤ ENNReal.ofReal (2 * ‖nativeDivisor D g j‖⁻¹ * (L/T)^2 * ‖a‖⁻¹^2 / ρ^2) *
      nativeJetFamilyMass f Tm κ ρ s r dirs U := by
  rw [← h.tsum_eq]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  unfold nativeJetFamilyMass
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun l => nativeOutgoingProbe_pairedJetWord_enorm_le_mass D g w L T
    hn j a (β l) (dirs l) (U l) Tm κ ρ s r hκ hρ hs hπ

/-! ### Merging the trim atom with the `(w,w)` contact atom -/

/-- Marked pair atoms are additive in their amplitude. -/
theorem nativeMarkedPairAtom_add (c L T : ℝ) [Fact (0 < T)] (hL : L ≠ 0) (a : ℂ) (w : ℤˣ)
    (α γ : ℂ) :
    nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
      (fun _ => []) (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (α + γ)) =
    nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
      (fun _ => []) (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α) +
    nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
      (fun _ => []) (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) := by
  rw [nativeSuccessorPairedJetWord_markedPairAtom c L T hL,
    nativeSuccessorPairedJetWord_markedPairAtom c L T hL,
    nativeSuccessorPairedJetWord_markedPairAtom c L T hL, ← add_smul]
  congr 1
  ring

/-- **The merged trim.** If a family `words` together with the `(w,w)` contact atom of
amplitude `α` represents `T_j x` on the outgoing mask, then `words` together with the single
atom of amplitude `α - p·unitAmp_{j+1}`, `p` the outgoing probe of `T_j x`, represents
`R_j x`. -/
theorem hasSum_remainderReads_merged (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    {ι : Type*} (words : ι → Alg (irDim (packet7InitialRadius D) L))
    (x : Alg (irDim (packet7InitialRadius D) L)) (α : ℂ)
    (read : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] ℂ)
    (hread : ∀ Z, read (nativeReceivingLowModeProjection (packet7InitialRadius D) L (j+1) Z) =
      read Z) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L (c/2*L) a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
    let p := nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j x)
    HasSum (fun l => read (words l))
      (read (nativeReceivingLowModeProjection c L (j+1) (nativeReceivingTransfer D g L j x)) -
        read (atom α)) →
    HasSum (Sum.elim (fun l => read (words l))
        (fun _ : Unit => read (atom (α - p * nativeSourceUnitAtomAmplitude D g (j+1)))))
      (read (nativeReceivingLowModeProjection c L (j+1) (nativeReceivingRemainder D g w L j x))) := by
  intro c a atom p h
  have hU : atom (nativeSourceUnitAtomAmplitude D g (j+1)) = nativeSourceUnit D g w L (j+1) :=
    nativeSourceUnitAtomWord_eq D g w hL (j+1)
  have hAtom : atom (α - p * nativeSourceUnitAtomAmplitude D g (j+1)) =
      atom α + -(p • nativeSourceUnit D g w L (j+1)) := by
    rw [← hU]
    simp only [atom]
    rw [nativeSuccessorPairedJetWord_markedPairAtom c L (c/2*L) hL.ne' a w,
      nativeSuccessorPairedJetWord_markedPairAtom c L (c/2*L) hL.ne' a w,
      nativeSuccessorPairedJetWord_markedPairAtom c L (c/2*L) hL.ne' a w, smul_smul, ← neg_smul,
      ← add_smul]
    refine congrArg (fun z : ℂ => z • localQuadratic c L (fun v => if v = w then 1 else 0)
      (fun _ => (0, 0))) ?_
    ring
  have hR : nativeReceivingRemainder D g w L j x =
      nativeReceivingTransfer D g L j x + -(p • nativeSourceUnit D g w L (j+1)) := by
    simp only [p]
    rw [nativeReceivingRemainder, trimSourceTransfer, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smulRight_apply, sub_eq_add_neg]
  have h2 : HasSum (Sum.elim (fun l => read (words l))
      (fun _ : Unit => read (atom (α - p * nativeSourceUnitAtomAmplitude D g (j+1)))) ∘ Sum.inr)
      (read (atom α) + read (nativeReceivingLowModeProjection c L (j+1)
        (-(p • nativeSourceUnit D g w L (j+1))))) := by
    rw [hread, ← map_add, ← hAtom]
    exact hasSum_single () fun b hb => absurd (Subsingleton.elim b ()) hb
  have hsum := HasSum.sum h h2
  rw [hR, map_add, map_add]
  convert hsum using 1
  ring

/-- The unit atom amplitude is nonzero when the divisor is. -/
theorem nativeSourceUnitAtomAmplitude_ne_zero (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hdiv : nativeDivisor D g j ≠ 0) : nativeSourceUnitAtomAmplitude D g j ≠ 0 := by
  have hc : 0 < packet7InitialRadius D / 2 := (packet7C3_selectedTopCarrier D).1
  have hs := (packet7C3Parameters D).sqrtDisc_pos
  have hp : 0 < (packet7InitialRadius D / 2)^3 * (packet7C3Parameters D).sqrtDisc := by positivity
  simp only [nativeSourceUnitAtomAmplitude]
  refine mul_ne_zero (mul_ne_zero hdiv (Complex.ofReal_ne_zero.mpr (inv_ne_zero hp.ne'))) ?_
  exact pow_ne_zero _ (by exact_mod_cast hc.ne')

/-- **The merged amplitude is the probe of the other rows.** With the zero-mode probe as the
read, the merged amplitude equals minus the unit amplitude times the probe of `words`. -/
theorem nativeMergedAmplitude_eq (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hmesh : planeNorm (adaptedMode L (0, 0)) ≤ packet7InitialRadius D / 2^(j+1))
    (hdiv : nativeDivisor D g (j+1) ≠ 0)
    {ι : Type*} (words : ι → Alg (irDim (packet7InitialRadius D) L))
    (x : Alg (irDim (packet7InitialRadius D) L)) (α : ℂ) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L (c/2*L) a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
    let probe := nativeOutgoingProbe D g w L (j+1)
    let p := probe (nativeReceivingTransfer D g L j x)
    ∀ q, HasSum (fun l => probe (words l))
      (probe (nativeReceivingLowModeProjection c L (j+1) (nativeReceivingTransfer D g L j x)) -
        probe (atom α)) → HasSum (fun l => probe (words l)) q →
    α - p * nativeSourceUnitAtomAmplitude D g (j+1) =
      -(q * nativeSourceUnitAtomAmplitude D g (j+1)) := by
  intro c a atom probe p q h hq
  have hu : nativeSourceUnitAtomAmplitude D g (j+1) ≠ 0 := nativeSourceUnitAtomAmplitude_ne_zero D g (j+1) hdiv
  have hAtom : atom α = (α / nativeSourceUnitAtomAmplitude D g (j+1)) • nativeSourceUnit D g w L (j+1) := by
    rw [← nativeSourceUnitAtomWord_eq D g w hL (j+1)]
    simp only [atom]
    rw [nativeSuccessorPairedJetWord_markedPairAtom c L (c/2*L) hL.ne' a w,
      nativeSuccessorPairedJetWord_markedPairAtom c L (c/2*L) hL.ne' a w, smul_smul]
    congr 1
    field_simp
  have hProbeAtom : probe (atom α) = α / nativeSourceUnitAtomAmplitude D g (j+1) := by
    rw [hAtom, map_smul, nativeOutgoingProbe_unit w hL hn (j+1) hdiv, smul_eq_mul, mul_one]
  have hq' : q = p - α / nativeSourceUnitAtomAmplitude D g (j+1) := by
    rw [hq.unique h, hProbeAtom]
    simp only [probe, p]
    rw [nativeOutgoingProbe_lowModeProjection D g w L (j+1) (j+1) hmesh]
  rw [hq']
  field_simp
  ring

/-- **The merged amplitude is bounded by the mass of the other rows.** -/
theorem nativeMergedAmplitude_enorm_le (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    (hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes (packet7InitialRadius D) L)
    (hmesh : planeNorm (adaptedMode L (0, 0)) ≤ packet7InitialRadius D / 2^(j+1))
    (hdiv : nativeDivisor D g (j+1) ≠ 0)
    {ι : Type*} (f : ι → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) [∀ l, IsFiniteMeasure (U l).variation]
    (Tm κ ρ s r : ℝ) [Fact (0 < r*Tm)] (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hπ : Real.pi / (packet7InitialRadius D / 2 * L) ≤ s)
    (x : Alg (irDim (packet7InitialRadius D) L)) (α : ℂ) :
    let c := packet7InitialRadius D
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L (c/2*L) a
      (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
      (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
    let probe := nativeOutgoingProbe D g w L (j+1)
    let p := probe (nativeReceivingTransfer D g L j x)
    HasSum (fun l => probe (nativeSuccessorPairedJetWord c L (c/2*L) a (β l) (dirs l) (U l)))
      (probe (nativeReceivingLowModeProjection c L (j+1) (nativeReceivingTransfer D g L j x)) -
        probe (atom α)) →
    ‖α - p * nativeSourceUnitAtomAmplitude D g (j+1)‖ₑ ≤
      ‖nativeSourceUnitAtomAmplitude D g (j+1)‖ₑ *
        (ENNReal.ofReal (2 * ‖nativeDivisor D g (j+1)‖⁻¹ * (L/(c/2*L))^2 * ‖a‖⁻¹^2 / ρ^2) *
          nativeJetFamilyMass f Tm κ ρ s r dirs U) := by
  intro c a atom probe p h
  have hT : 0 < c/2*L := Fact.out
  have hq := nativeMergedAmplitude_eq D g w hL j hn hmesh hdiv _ x α _ h h
  rw [hq, enorm_neg, enorm_mul, mul_comm]
  gcongr
  exact nativeOutgoingProbe_hasSum_enorm_le_familyMass D g w L (c/2*L) hn (j+1) a f β dirs U
    Tm κ ρ s r hκ hρ hs hπ h

end TiltedIsing.Impl.Reference.Packet7R1
