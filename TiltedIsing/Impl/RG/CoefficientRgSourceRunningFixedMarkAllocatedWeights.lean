-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
import Mathlib.Tactic

/-! # Source allocation with a stronger weight at a new merger -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- In the signed Wick estimate each allocation may reserve its own
outgoing spatial weight. The cost of comparing it to the requested
word norm is a scalar, kept outside the whole spatial sum. -/
theorem sourceRGOutgoingFixedMarkWickTerm_taylorMass_le_of_allocatedWeights
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {r m : ℕ} {E : Finset CoefficientRgEdge} (e : Fin m → E)
    (d : JetKernelOneStepColorDatum (r + 1)) (π : Equiv.Perm (Fin d.external))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (κAlloc amp : (Fin m → Fin (r + 1)) → ℝ)
    (hWeight : ∀ o (x : Fin d.external → ℤ × ℤ),
      sourceRGFixedMarkOutgoingWeight κ (infraredScale D.shell j) x (Subtype.val ∘ e) ≤
        amp o * sourceRGFixedMarkOutgoingWeight (κAlloc o) (infraredScale D.shell j) x (Subtype.val ∘ e))
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) :
    let s := infraredScale D.shell j
    let ec := Subtype.val ∘ e
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin m // o k = i}
    let alloc (o : Fin m → Fin (r + 1)) :=
      (∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)
    ∃ labels : ∀ (o : Fin m → Fin (r + 1)) i,
      Fin (count o i) ≃ {k : Fin m // o k = i},
    let row (o : Fin m → Fin (r + 1)) :=
      sourceRGOutgoingFixedMarkColorRow D g H V w j (κAlloc o) d o ec (count o) (labels o) h
    (∀ o, Summable (row o)) →
    let f (u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin d.external → JetLeg × (ℤ × ℤ))) :=
      let α := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x ec *
        ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
            (fun _ => sourceRGRawAdd U (δ t)) α x (π, u.1, h)) e‖
    Summable f ∧ (∑' u, f u) ≤ ∑ o, alloc o * (amp o * ∑' z, row o z) := by
  classical
  intro s ec δ U count alloc
  obtain ⟨labels, hBase⟩ := sourceRGOutgoingFixedMarkWickTerm_taylorMass_le_of_fixedRows
    D g H V w j κ e d π h hAnalytic
  refine ⟨labels, ?_⟩
  intro row hRows f
  let low (o : Fin m → Fin (r + 1)) :=
    sourceRGOutgoingFixedMarkColorRow D g H V w j κ d o ec (count o) (labels o) h
  have hDom (o : Fin m → Fin (r + 1)) (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)) :
      0 ≤ low o z ∧ low o z ≤ amp o * row o z := by
    let x (k : Fin d.external) := (z (sourceRetainedBlock d.pairs d.external k)).2
    let a (k : Fin d.external) := (z (sourceRetainedBlock d.pairs d.external k)).1
    let C := jetKernelOneStepCovariance (sourceRGPairing D g j).value
      (fun k => z (Fin.castAdd d.external k))
    let K (i : Fin (r + 1)) (a : Fin (d.family.words i).length → JetLeg)
        (y : Fin (d.family.words i).length → ℤ × ℤ) :=
      sourceRGMixedRunningChild D g H V w j (d.mask i) a y
        (fun k => ec (labels o i k).val)
    let n := ‖jetKernelOneStepDatumNormalization d.family * ((s : ℂ) ^ jetWordOrder a *
      (jetKernelOneStepInputProduct d.family K z *
        renormalizedVertexBBFChannel d.family C h.1.val h.2.val))‖ / (d.external.factorial : ℝ)
    have hn : 0 ≤ n := by unfold n; positivity
    change 0 ≤ (s ^ 2) ^ r * sourceRGFixedMarkOutgoingWeight κ s x ec * n ∧
      (s ^ 2) ^ r * sourceRGFixedMarkOutgoingWeight κ s x ec * n ≤
        amp o * ((s ^ 2) ^ r * sourceRGFixedMarkOutgoingWeight (κAlloc o) s x ec * n)
    constructor
    · unfold sourceRGFixedMarkOutgoingWeight
      positivity
    · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hWeight o x)
        (by positivity : 0 ≤ (s ^ 2) ^ r)) hn).trans_eq (by ring)
  have hLow (o : Fin m → Fin (r + 1)) : Summable (low o) :=
    ((hRows o).mul_left (amp o)).of_nonneg_of_le (fun z => (hDom o z).1) (fun z => (hDom o z).2)
  have h := hBase hLow
  refine ⟨h.1, h.2.trans ?_⟩
  change (∑ o, alloc o * ∑' z, low o z) ≤ _
  apply Finset.sum_le_sum
  intro o _
  apply mul_le_mul_of_nonneg_left _ (by unfold alloc; positivity)
  rw [← tsum_mul_left]
  exact (hLow o).tsum_le_tsum (fun z => (hDom o z).2) ((hRows o).mul_left (amp o))

/-- Allocations that first join the two marks use the doubled
spatial weight and return its connecting exponential. When both marks
come from the same child, the comparison has factor one, so any
earlier merger weight in that child stays available. -/
theorem sourceRGOutgoingFixedMarkWickTerm_taylorMass_le_of_twoSourceMerger
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) {r : ℕ} {E : Finset CoefficientRgEdge} (e : Fin 2 → E)
    (d : JetKernelOneStepColorDatum (r + 1)) (π : Equiv.Perm (Fin d.external))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (hAnalytic : ∀ n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) :
    let s := infraredScale D.shell j
    let ec := Subtype.val ∘ e
    let split (o : Fin 2 → Fin (r + 1)) := 2 ≤ (Finset.univ.image o).card
    let κAlloc (o : Fin 2 → Fin (r + 1)) := if split o then 2 * κ else κ
    let t := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter ec)
    let amp (o : Fin 2 → Fin (r + 1)) := if split o then Real.exp (-t) else 1
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let count (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin 2 // o k = i}
    let alloc (o : Fin 2 → Fin (r + 1)) :=
      (∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)
    ∃ labels : ∀ (o : Fin 2 → Fin (r + 1)) i,
      Fin (count o i) ≃ {k : Fin 2 // o k = i},
    let row (o : Fin 2 → Fin (r + 1)) :=
      sourceRGOutgoingFixedMarkColorRow D g H V w j (κAlloc o) d o ec (count o) (labels o) h
    (∀ o, Summable (row o)) →
    let f (u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin d.external → JetLeg × (ℤ × ℤ))) :=
      let α := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x ec *
        ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
            (fun _ => sourceRGRawAdd U (δ t)) α x (π, u.1, h)) e‖
    Summable f ∧ (∑' u, f u) ≤ ∑ o, alloc o * (amp o * ∑' z, row o z) := by
  classical
  intro s ec split κAlloc t amp
  have hs : 0 ≤ s := div_nonneg D.shell.dStar.property.le (by positivity)
  have hWeight (o : Fin 2 → Fin (r + 1)) (x : Fin d.external → ℤ × ℤ) :
      sourceRGFixedMarkOutgoingWeight κ s x ec ≤
        amp o * sourceRGFixedMarkOutgoingWeight (κAlloc o) s x ec := by
    by_cases hsplit : split o
    · simp only [κAlloc, amp, hsplit, ite_true]
      have h := sourceRGFixedMarkOutgoingWeight_mul_mergerReserve_le hκ hs x ec
      change sourceRGFixedMarkOutgoingWeight κ s x ec * Real.exp t ≤ _ at h
      calc
        _ = Real.exp (-t) * (sourceRGFixedMarkOutgoingWeight κ s x ec * Real.exp t) := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    · simp only [κAlloc, amp, hsplit, ite_false, one_mul, le_refl]
  exact sourceRGOutgoingFixedMarkWickTerm_taylorMass_le_of_allocatedWeights D g H V w j κ e d π h
    κAlloc amp hWeight hAnalytic

end TiltedIsing.Impl.RG

end
