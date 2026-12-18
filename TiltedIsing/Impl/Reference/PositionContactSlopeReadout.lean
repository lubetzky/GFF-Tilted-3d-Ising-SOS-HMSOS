-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactAtomReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import Mathlib.Tactic

/-! # Quadratic and slope contacts on the ordered local labels

A two-field word with one derivative, read at a single point, is the signed
sum of the ordered local quadratic labels: a reversed raw word costs one
transposition sign, and on a translation-neutral read moving the derivative
back to the second field costs another. Together with the splitting of the
torus quadratic contact into its constant and its two slope moments, this
gives the per-row contact identity for the quadratic and slope trims, and
hence for all five Taylor cases. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

local notation "QD" => nativePositionQuadraticContactDirs

section Signs

/-- A bare raw word has no slope label. -/
theorem nativePositionQuadraticContactSign_nil_some (β γ : Fin 2 → Bool × Bool)
    (s : Fin 2 × Fin 2) :
    nativePositionQuadraticContactSign β γ (fun _ => []) (QD (some s)) = 0 := by
  obtain ⟨i, x⟩ := s
  fin_cases i <;>
    simp [nativePositionQuadraticContactSign, nativePositionQuadraticContactDirs, funext_iff,
      Fin.forall_fin_two]

/-- The sign of a raw word with one derivative on the second field. -/
theorem nativePositionQuadraticContactSign_second (β γ : Fin 2 → Bool × Bool) (x : Fin 2)
    (s : Option (Fin 2 × Fin 2)) :
    nativePositionQuadraticContactSign β γ (QD (some (1, x))) (QD s) =
      if s = some (1, x) ∧ nativePositionLocalColorIndex (γ 0) ≤ nativePositionLocalColorIndex (γ 1)
      then (if β = γ ∨ (fun i => β (Equiv.swap 0 1 i)) = γ then 1 else 0) else 0 := by
  rcases s with _ | ⟨i, y⟩
  · fin_cases x <;>
      simp [nativePositionQuadraticContactSign, nativePositionQuadraticContactDirs, funext_iff,
        Fin.forall_fin_two]
  · fin_cases i <;> fin_cases x <;> fin_cases y <;>
      simp [nativePositionQuadraticContactSign, nativePositionQuadraticContactDirs, funext_iff,
        Fin.forall_fin_two] <;> split_ifs <;> simp_all <;> first | omega | tauto

/-- Moving the derivative to the first field flips the sign. -/
theorem nativePositionQuadraticContactSign_first (β γ : Fin 2 → Bool × Bool) (x : Fin 2)
    (s : Option (Fin 2 × Fin 2)) :
    nativePositionQuadraticContactSign β γ (QD (some (0, x))) (QD s) =
      -nativePositionQuadraticContactSign β γ (QD (some (1, x))) (QD s) := by
  rcases s with _ | ⟨i, y⟩
  · fin_cases x <;>
      simp [nativePositionQuadraticContactSign, nativePositionQuadraticContactDirs, funext_iff,
        Fin.forall_fin_two]
  · fin_cases i <;> fin_cases x <;> fin_cases y <;>
      simp [nativePositionQuadraticContactSign, nativePositionQuadraticContactDirs, funext_iff,
        Fin.forall_fin_two] <;> split_ifs <;> simp_all

end Signs

section Reads

variable (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)

local notation "R" => nativeOrdinaryLabelledRetainedRead c L T a read
local notation "idx" => nativePositionLocalColorIndex
local notation "E" => (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)

/-- On a translation-invariant read, a pair with one derivative on the
second field is unchanged by exchanging the colors. -/
theorem nativeOrdinaryLabelledRetainedRead_pair_second_swap (β : Fin 2 → Bool × Bool)
    (y v : ℝ × ℝ)
    (hShift : ∀ (β' : Fin 2 → Bool × Bool) (w : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
      R β' (fun _ => []) (fun l => w l + z) = R β' (fun _ => []) w) :
    R (fun i => β (Equiv.swap 0 1 i)) ![[], [v]] (fun _ => y) = R β ![[], [v]] (fun _ => y) := by
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hp := nativeOrdinaryLabelledRetainedRead_perm c L T a read β ![[], [v]] (fun _ => y) sw
  have hsign : ((Equiv.Perm.sign sw : ℤ) : ℂ) = -1 := by simp [sw]
  have hds : (![[], [v]] : Fin 2 → List (ℝ × ℝ)) ∘ sw = ![[v], []] := by
    funext i
    fin_cases i <;> simp [sw]
  rw [hsign, hds] at hp
  have hm := nativeOrdinaryLabelledRetainedRead_pair_moveDeriv c L T a read (β ∘ sw) y v
    (hShift _)
  change R (β ∘ sw) ![[v], []] (fun _ => y) = _ at hp
  rw [hm] at hp
  change R (β ∘ sw) ![[], [v]] (fun _ => y) = _
  linear_combination -hp

/-- A pair with one derivative on the second field is the signed sum of the
ordered local quadratic labels. -/
theorem nativeOrdinaryLabelledRetainedRead_pair_second_eq_signedSum (β : Fin 2 → Bool × Bool)
    (x : Fin 2) (y : ℝ × ℝ)
    (hShift : ∀ (β' : Fin 2 → Bool × Bool) (w : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
      R β' (fun _ => []) (fun l => w l + z) = R β' (fun _ => []) w) :
    R β (fun i => (QD (some (1, x)) i).map E) (fun _ => y) =
      ∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        nativePositionQuadraticContactSign β q.1 (QD (some (1, x))) (QD q.2) *
          R q.1 (fun i => (QD q.2 i).map E) (fun _ => y) := by
  classical
  let sw : Fin 2 → Fin 2 := Equiv.swap 0 1
  have hD : (fun i => (QD (some (1, x)) i).map E) = ![[], [E x]] := by
    funext i
    fin_cases i <;> simp [nativePositionQuadraticContactDirs]
  have hsw0 : β (sw 0) = β 1 := by simp [sw]
  have hsw1 : β (sw 1) = β 0 := by simp [sw]
  let canon : Fin 2 → Bool × Bool := if idx (β 0) ≤ idx (β 1) then β else fun i => β (sw i)
  have hcanon : idx (canon 0) ≤ idx (canon 1) := by
    by_cases h : idx (β 0) ≤ idx (β 1)
    · simp only [canon, h, ite_true]
    · simp only [canon, h, ite_false, hsw0, hsw1]; omega
  have hread : R canon (fun i => (QD (some (1, x)) i).map E) (fun _ => y) =
      R β (fun i => (QD (some (1, x)) i).map E) (fun _ => y) := by
    rw [hD]
    by_cases h : idx (β 0) ≤ idx (β 1)
    · simp only [canon, h, ite_true]
    · simp only [canon, h, ite_false]
      exact nativeOrdinaryLabelledRetainedRead_pair_second_swap c L T a read β y _ hShift
  rw [Fintype.sum_eq_single (canon, some (1, x)) (fun q hq => by
    obtain ⟨γ, s⟩ := q
    rw [nativePositionQuadraticContactSign_second]
    split_ifs with h1 h2
    · exfalso
      apply hq
      obtain ⟨hs, hle⟩ := h1
      change idx (γ 0) ≤ idx (γ 1) at hle
      change s = some (1, x) at hs
      rw [hs]
      congr 1
      rcases h2 with h2 | h2
      · subst h2
        simp only [canon, hle, ite_true]
      · subst h2
        change idx (β (sw 0)) ≤ idx (β (sw 1)) at hle
        rw [hsw0, hsw1] at hle
        by_cases h : idx (β 0) ≤ idx (β 1)
        · have he : β 0 = β 1 := nativePositionLocalColorIndex_injective (by omega)
          simp only [canon, h, ite_true]
          funext i
          fin_cases i
          · exact hsw0.trans he.symm
          · exact hsw1.trans he
        · exact (ite_eq_right_of_eq_false _ _ (eq_false h)).symm
    · exact zero_mul _
    · exact zero_mul _)]
  have hdisj : β = canon ∨ (fun i => β (Equiv.swap 0 1 i)) = canon := by
    by_cases h : idx (β 0) ≤ idx (β 1)
    · exact .inl (ite_eq_left_of_eq_true _ _ (eq_true h)).symm
    · exact .inr (ite_eq_right_of_eq_false _ _ (eq_false h)).symm
  rw [nativePositionQuadraticContactSign_second, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hcanon⟩),
    ite_eq_left_of_eq_true _ _ (eq_true hdisj), one_mul, hread]

/-- A pair with one derivative on the first field is the signed sum of the
ordered local quadratic labels. -/
theorem nativeOrdinaryLabelledRetainedRead_pair_first_eq_signedSum (β : Fin 2 → Bool × Bool)
    (x : Fin 2) (y : ℝ × ℝ)
    (hShift : ∀ (β' : Fin 2 → Bool × Bool) (w : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
      R β' (fun _ => []) (fun l => w l + z) = R β' (fun _ => []) w) :
    R β (fun i => (QD (some (0, x)) i).map E) (fun _ => y) =
      ∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        nativePositionQuadraticContactSign β q.1 (QD (some (0, x))) (QD q.2) *
          R q.1 (fun i => (QD q.2 i).map E) (fun _ => y) := by
  have hD0 : (fun i => (QD (some (0, x)) i).map E) = ![[E x], []] := by
    funext i
    fin_cases i <;> simp [nativePositionQuadraticContactDirs]
  have hD1 : (fun i => (QD (some (1, x)) i).map E) = ![[], [E x]] := by
    funext i
    fin_cases i <;> simp [nativePositionQuadraticContactDirs]
  have h := nativeOrdinaryLabelledRetainedRead_pair_second_eq_signedSum c L T a read β x y hShift
  simp_rw [nativePositionQuadraticContactSign_first, neg_mul, Finset.sum_neg_distrib, ← h, hD0, hD1]
  exact nativeOrdinaryLabelledRetainedRead_pair_moveDeriv c L T a read β y _ (hShift β)

/-- A bare pair is the signed sum of the ordered local quadratic labels,
counted over all slope labels. -/
theorem nativeOrdinaryLabelledRetainedRead_pair_nil_eq_signedSum (β : Fin 2 → Bool × Bool)
    (y : ℝ × ℝ) :
    R β (fun _ => []) (fun _ => y) =
      ∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        nativePositionQuadraticContactSign β q.1 (QD none) (QD q.2) *
          R q.1 (fun i => (QD q.2 i).map E) (fun _ => y) := by
  rw [nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_option]
  have h0 (s : Fin 2 × Fin 2) :
      nativePositionQuadraticContactSign β γ (QD none) (QD (some s)) = 0 :=
    nativePositionQuadraticContactSign_nil_some β γ s
  simp only [h0, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-- Every two-field word with at most one derivative is the signed sum of
the ordered local quadratic labels. -/
theorem nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum_of_slope (β : Fin 2 → Bool × Bool)
    (s : Option (Fin 2 × Fin 2)) (y : ℝ × ℝ)
    (hShift : ∀ (β' : Fin 2 → Bool × Bool) (w : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ),
      R β' (fun _ => []) (fun l => w l + z) = R β' (fun _ => []) w) :
    R β (fun i => (QD s i).map E) (fun _ => y) =
      ∑ q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2),
        nativePositionQuadraticContactSign β q.1 (QD s) (QD q.2) *
          R q.1 (fun i => (QD q.2 i).map E) (fun _ => y) := by
  rcases s with _ | ⟨k, x⟩
  · exact nativeOrdinaryLabelledRetainedRead_pair_nil_eq_signedSum c L T a read β y
  · fin_cases k
    · exact nativeOrdinaryLabelledRetainedRead_pair_first_eq_signedSum c L T a read β x y hShift
    · exact nativeOrdinaryLabelledRetainedRead_pair_second_eq_signedSum c L T a read β x y hShift

end Reads

section Rows

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)
local notation "E" => (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)

private theorem dirs_eq_of_order_one {dirs : Fin 2 → List (Fin 2)}
    (h : ordinaryJetOrder dirs = 1) : ∃ s : Fin 2 × Fin 2, dirs = QD (some s) := by
  have hl : (dirs 0).length + (dirs 1).length = 1 := by
    simpa [ordinaryJetOrder, Fin.sum_univ_two] using h
  rcases hd0 : dirs 0 with _ | ⟨x, t⟩ <;> rcases hd1 : dirs 1 with _ | ⟨x', t'⟩ <;>
    rw [hd0, hd1] at hl <;> simp at hl
  case cons.cons => omega
  · refine ⟨(1, x'), funext fun i => ?_⟩
    fin_cases i
    · simpa [nativePositionQuadraticContactDirs] using hd0
    · simpa [nativePositionQuadraticContactDirs, hl] using hd1
  · refine ⟨(0, x), funext fun i => ?_⟩
    fin_cases i
    · simpa [nativePositionQuadraticContactDirs, hl] using hd0
    · simpa [nativePositionQuadraticContactDirs] using hd1

/-- The torus quadratic contact splits into the signed constant and the
two signed slope moments of the moving field. -/
theorem nativePositionQuadraticContactReadT_integral (c L T r : ℝ) [Fact (0 < T)]
    [Fact (0 < r*T)] (hr : 0 < r) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin 2 → Bool × Bool) (V : VectorMeasure Quad ℂ) [IsFiniteMeasure V.variation] :
    let R := nativeOrdinaryLabelledRetainedRead c L T a read β
    let geomT := nativePositionTrimGeometryT T r hr
    ∫ᵛ x, (R ![[], []] ![0,0] + R ![[], [nativeSquareQuadraticDisplacement T x]] ![0,0])
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) V] =
      R ![[], []] ![0,0] * nativePositionQuadraticContact geomT V +
        (R ![[], [(1,0)]] ![0,0] * nativePositionQuadraticSlopeContact geomT V 0 +
          R ![[], [(0,1)]] ![0,0] * nativePositionQuadraticSlopeContact geomT V 1) := by
  intro R geomT
  let μ := referenceUV_wrappedCoefficientReanchor T (.inl 0) V
  have : IsFiniteMeasure μ.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) V)
  let g (i : Fin 2) (x : Quad) : ℂ :=
    (nativePositionQuadraticComponent (nativeSquareQuadraticDisplacement T x) i : ℂ)
  have hdisp : Measurable (nativeSquareQuadraticDisplacement T) := by
    have hw := referenceUV_wrapReanchor_measurable (I := Fin 2 ⊕ Fin 0) T (.inl 0)
    exact (measurable_pi_apply (Sum.inl 1)).comp hw
  have hbound (x : Quad) : ‖nativeSquareQuadraticDisplacement T x‖ ≤ T/2 :=
    mem_closedBall_zero_iff.mp (referenceUV_squareCellLift_mem_closedBall T _)
  have hg (i : Fin 2) : μ.Integrable (g i) := by
    have hmeas : Measurable (g i) := by
      fin_cases i
      · exact Complex.measurable_ofReal.comp (measurable_fst.comp hdisp)
      · exact Complex.measurable_ofReal.comp (measurable_snd.comp hdisp)
    refine (integrable_const (T/2)).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    fin_cases i
    · exact (Complex.norm_real _).le.trans ((norm_fst_le _).trans (hbound x))
    · exact (Complex.norm_real _).le.trans ((norm_snd_le _).trans (hbound x))
  have hpt : (fun x => R ![[], []] ![0,0] + R ![[], [nativeSquareQuadraticDisplacement T x]] ![0,0]) =
      fun x => R ![[], []] ![0,0] + (R ![[], [(1,0)]] ![0,0] * g 0 x + R ![[], [(0,1)]] ![0,0] * g 1 x) := by
    funext x
    have hl := nativeOrdinaryLabelledRetainedRead_pair_slope_linear c L T a read β ![0,0]
      (nativeSquareQuadraticDisplacement T x)
    simp only [R, hl, g, nativePositionQuadraticComponent, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hsum : μ.Integrable (fun x => R ![[], [(1,0)]] ![0,0] * g 0 x +
      R ![[], [(0,1)]] ![0,0] * g 1 x) := ((hg 0).const_mul _).add ((hg 1).const_mul _)
  rw [hpt, VectorMeasure.integral_fun_add (integrable_const _) hsum,
    VectorMeasure.integral_fun_add ((hg 0).const_mul _) ((hg 1).const_mul _),
    VectorMeasure.integral_const, referenceTorus_vectorIntegral_const_mul,
    referenceTorus_vectorIntegral_const_mul, ContinuousLinearMap.mul_apply']
  rfl

/-- The slope row restores its contact on the ordered quadratic labels. -/
theorem nativePositionContactAtomRead_slope {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r)
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure V.variation]
    (hf : f = 2) (hm : m.val = 0) (h : ordinaryJetOrder dirs = 1) :
    let read := (basis _).coord u
    let trim : NativePositionTrim f m.val dirs := .slope hf hm h
    nativePositionContactAtomRead trim c L T a (nativePositionTrimGeometryT T r hr) β ζ read V =
      ζ⁻¹ ^ (f/2) * trim.contactReadT c L T r hr a β read V := by
  obtain rfl : m = 0 := Fin.ext hm
  subst hf
  obtain ⟨s, rfl⟩ := dirs_eq_of_order_one h
  intro read trim
  have hShift (β' : Fin 2 → Bool × Bool) (w : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u hNeutral 2 β'
      (fun _ => []) w z
  rw [nativePositionContactAtomRead_eq trim c L T a _ u hNeutral β ζ V]
  let QC := nativePositionQuadraticContact (nativePositionTrimGeometryT T r hr) V
  have hAmp (q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) :
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ V (.inl q) =
        ζ⁻¹ ^ 1 * (nativePositionQuadraticContactSign β q.1 (QD (some s)) (QD q.2) * QC) := by
    have hList : trim.contactAmplitudes (nativePositionTrimGeometryT T r hr) V =
        [(QD (some s), QC)] := rfl
    unfold nativePositionContactAmplitude
    rw [hList, dite_eq_left (show (2 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inl q) from rfl)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [dite_eq_left trivial]
    rfl
  have hAmpR (γ : Fin 4 → Bool × Bool) :
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ V (.inr γ) =
        0 := by
    unfold nativePositionContactAmplitude
    exact dite_eq_right (by change ¬ (2 : ℕ) = 4; decide)
  have hR (q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) :
      nativeOrdinaryLabelledRetainedRead c L T a ((basis (irDim c L)).coord u)
        (nativePositionLocalWordLabels.colors 0 (.inl q))
        (fun i => (nativePositionLocalWordLabels.directions 0 (.inl q) i).map E) 0 =
      nativeOrdinaryLabelledRetainedRead c L T a read q.1 (fun i => (QD q.2 i).map E)
        (fun _ => 0) := rfl
  erw [Fintype.sum_sum_type]
  simp only [hAmpR, mul_zero, Finset.sum_const_zero, add_zero, hAmp, hR]
  have : IsFiniteMeasure (referenceUV_wrappedCoefficientReanchor T (.inl 0) V).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) V)
  change _ = ζ⁻¹ ^ (2/2) * ((T : ℂ)^2 * ∫ᵛ _, nativeOrdinaryLabelledRetainedRead c L T a read β
      (fun i => ((![QD (some s) 0, QD (some s) 1] : Fin 2 → List (Fin 2)) i).map E) ![0,0]
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) V])
  rw [VectorMeasure.integral_const, ContinuousLinearMap.mul_apply']
  have hconv : nativeOrdinaryLabelledRetainedRead c L T a read β
      (fun i => ((![QD (some s) 0, QD (some s) 1] : Fin 2 → List (Fin 2)) i).map E) ![0,0] =
      nativeOrdinaryLabelledRetainedRead c L T a read β (fun i => (QD (some s) i).map E)
        (fun _ => 0) := by
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  have hQC : referenceUV_wrappedCoefficientReanchor T (.inl 0) V Set.univ = QC := rfl
  rw [hconv, hQC, nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum_of_slope c L T a read β
    (some s) 0 hShift, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The quadratic row restores its constant and its two slope contacts on
the ordered quadratic labels. -/
theorem nativePositionContactAtomRead_quadratic {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r)
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure V.variation]
    (hf : f = 2) (hm : m.val = 0) (h : ordinaryJetOrder dirs = 0) :
    let read := (basis _).coord u
    let trim : NativePositionTrim f m.val dirs := .quadratic hf hm h
    nativePositionContactAtomRead trim c L T a (nativePositionTrimGeometryT T r hr) β ζ read V =
      ζ⁻¹ ^ (f/2) * trim.contactReadT c L T r hr a β read V := by
  obtain rfl : m = 0 := Fin.ext hm
  subst hf
  obtain rfl : dirs = fun _ => [] := funext fun i => List.eq_nil_of_length_eq_zero
    ((Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ _))
  intro read trim
  have hShift (β' : Fin 2 → Bool × Bool) (w : Fin 2 → ℝ × ℝ) (z : ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral c L T a u hNeutral 2 β'
      (fun _ => []) w z
  rw [nativePositionContactAtomRead_eq trim c L T a _ u hNeutral β ζ V]
  let QC := nativePositionQuadraticContact (nativePositionTrimGeometryT T r hr) V
  let SC := nativePositionQuadraticSlopeContact (nativePositionTrimGeometryT T r hr) V
  let sg (q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) (d : Option (Fin 2 × Fin 2)) :=
    nativePositionQuadraticContactSign β q.1 (QD d) (QD q.2)
  have hAmp (q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) :
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ V (.inl q) =
        ζ⁻¹ ^ 1 * (sg q none * QC + (sg q (some (1, 0)) * SC 0 + sg q (some (1, 1)) * SC 1)) := by
    have hList : trim.contactAmplitudes (nativePositionTrimGeometryT T r hr) V =
        [(QD none, QC), (QD (some (1, 0)), SC 0), (QD (some (1, 1)), SC 1)] := rfl
    unfold nativePositionContactAmplitude
    rw [hList, dite_eq_left (show (2 : ℕ) = nativePositionLocalWordLabels.degree 0 (.inl q) from rfl)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [dite_eq_left trivial]
    rfl
  have hAmpR (γ : Fin 4 → Bool × Bool) :
      nativePositionContactAmplitude trim (nativePositionTrimGeometryT T r hr) β ζ V (.inr γ) =
        0 := by
    unfold nativePositionContactAmplitude
    exact dite_eq_right (by change ¬ (2 : ℕ) = 4; decide)
  have hR (q : (Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) :
      nativeOrdinaryLabelledRetainedRead c L T a ((basis (irDim c L)).coord u)
        (nativePositionLocalWordLabels.colors 0 (.inl q))
        (fun i => (nativePositionLocalWordLabels.directions 0 (.inl q) i).map E) 0 =
      nativeOrdinaryLabelledRetainedRead c L T a read q.1 (fun i => (QD q.2 i).map E)
        (fun _ => 0) := rfl
  erw [Fintype.sum_sum_type]
  simp only [hAmpR, mul_zero, Finset.sum_const_zero, add_zero, hAmp, hR]
  change _ = ζ⁻¹ ^ (2/2) * ((T : ℂ)^2 * ∫ᵛ x,
      (nativeOrdinaryLabelledRetainedRead c L T a read β ![[], []] ![0,0] +
        nativeOrdinaryLabelledRetainedRead c L T a read β
          ![[], [nativeSquareQuadraticDisplacement T x]] ![0,0])
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_wrappedCoefficientReanchor T (.inl 0) V])
  erw [nativePositionQuadraticContactReadT_integral c L T r hr a read β V]
  have hconv (d : Option (Fin 2 × Fin 2)) (D : Fin 2 → List (ℝ × ℝ))
      (hD : ∀ i, D i = (QD d i).map E) :
      nativeOrdinaryLabelledRetainedRead c L T a read β D ![0,0] =
        nativeOrdinaryLabelledRetainedRead c L T a read β (fun i => (QD d i).map E)
          (fun _ => 0) := by
    rw [show D = fun i => (QD d i).map E from funext hD]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hconv none ![[], []] (by intro i; fin_cases i <;> rfl),
    hconv (some (1, 0)) ![[], [(1,0)]]
      (by intro i; fin_cases i <;> simp [nativePositionQuadraticContactDirs]),
    hconv (some (1, 1)) ![[], [(0,1)]]
      (by intro i; fin_cases i <;> simp [nativePositionQuadraticContactDirs]),
    nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum_of_slope c L T a read β none 0 hShift,
    nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum_of_slope c L T a read β
      (some (1, 0)) 0 hShift,
    nativeOrdinaryLabelledRetainedRead_pair_eq_signedSum_of_slope c L T a read β
      (some (1, 1)) 0 hShift]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [sg]
  ring

/-- The per-row contact identity in every Taylor case: the ordered local
contact atoms of one trimmed row restore the finite torus contact
`contactReadT`, divided once by the outgoing field divisor. -/
theorem nativePositionContactAtomRead_eq_contactReadT {f : ℕ} {m : Fin 2}
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m.val dirs)
    (c L T r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r)
    (a : ℂ) (u : Finset (Fin (4*irDim c L)))
    (hNeutral : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1)
    (β : Fin f → Bool × Bool) (ζ : ℂ) (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure V.variation] :
    let read := (basis _).coord u
    nativePositionContactAtomRead trim c L T a (nativePositionTrimGeometryT T r hr) β ζ read V =
      ζ⁻¹ ^ (f/2) * trim.contactReadT c L T r hr a β read V := by
  cases trim with
  | keep h => exact nativePositionContactAtomRead_keep c L T r hr a u hNeutral β ζ V h
  | quadratic hf hm h =>
      exact nativePositionContactAtomRead_quadratic c L T r hr a u hNeutral β ζ V hf hm h
  | slope hf hm h => exact nativePositionContactAtomRead_slope c L T r hr a u hNeutral β ζ V hf hm h
  | quartic hf hm h =>
      exact nativePositionContactAtomRead_quartic c L T r hr a u hNeutral β ζ V hf hm h
  | marked hf hm h => exact nativePositionContactAtomRead_marked c L T r hr a u hNeutral β ζ V hf hm h

end Rows

end TiltedIsing.Impl.Reference.Packet7R1
