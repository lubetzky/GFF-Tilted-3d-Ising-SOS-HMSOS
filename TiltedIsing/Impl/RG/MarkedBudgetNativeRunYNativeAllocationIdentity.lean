-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllocatedWickRows
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYWeightedAllocatedTaylor
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYNativeOrderedRecurrence
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSuccessor
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import Mathlib.Tactic

/-! # Signed native Taylor allocation on the exact source tuple of the ordered recurrence -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

private theorem sourceTaylorReadout_comp_cast
    {E : Finset CoefficientRgEdge} {m n : ℕ} (h : m = n)
    (B : CoefficientRgFiniteSource E → ℂ) (e : Fin n → E) :
    coefficientRgSourceTaylorReadout B (e ∘ Fin.cast h) = coefficientRgSourceTaylorReadout B e := by
  cases h
  rfl

/-- The allocation of each weighted native colour contraction agrees with
the actual Item 5 ordered derivative on the canonical support of the tuple.
The unweighted contracted Wick rows follow from the incoming colour invariant. -/
theorem p8YNativeWeightedAllocation_of_colorInvariant_and_TaylorBasis
    (j : ℕ) {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m r n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (c : JetKernelOneStepColorDatum (r+1))
    (α : Fin n → JetLeg) (x : Fin n → Pt) {R : NNReal} (hR : 0 < R) (a : ℂ) :
    let E := coefficientRgSourceTupleSupport e
    let v (t : Fin (m+1)) : E := ⟨e t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    let l := List.ofFn e
    let g := sourceRGPairing T.native T.shells j
    let N : SourceWord → Raw := fun l n b y => T.signedLatticeReadout j n b y l.get
    let I := T.runningSourceInput j E
    (∀ n b y, AnalyticOnNhd ℂ (fun t => I t n b y) (Metric.ball 0 (R : ℝ))) →
    (∀ b y, Summable fun u : SourceRGOutgoingWickIndex c × ℕ =>
      (∑ f : Fin u.2 → E, ‖coefficientRgSourceTaylorReadout (fun t =>
        sourceRGOutgoingWickTerm g c (fun _ => I t) b y u.1) f‖) * (R : ℝ) ^ u.2) →
    coefficientRgSourceTaylorReadout (fun t => a * sourceRGRawColorContraction g (r+1) c
      (fun _ => I t) n α x) v =
      a * allocate l N (fun K => sourceRGRawColorContraction g (r+1) c K n α x) := by
  intro E v l g N I hInput hBasis
  by_cases hn : n = c.external
  · subst n
    have hlen : l.length = m+1 := List.length_ofFn
    have hMem (u) (hu : u ∈ l) : u ∈ E := by
      obtain ⟨k, hk⟩ := List.mem_ofFn.mp hu
      exact hk ▸ (v k).property
    have hV' : (fun t : Fin l.length => (⟨l.get t, hMem _ (List.get_mem l t)⟩ : E)) =
        v ∘ Fin.cast hlen := by
      funext t
      apply Subtype.ext
      exact List.get_ofFn e t
    have hAnalytic (n b y) : AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
          j t n b y) 0 := by
      have h := hInput n b y 0 (Metric.mem_ball_self (show 0 < (R : ℝ) from hR))
      let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
      have hEq : (fun t : CoefficientRgFiniteSource E =>
          sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField j t n b y) =
          fun t => I t n b y - U.value n b y := by
        funext t
        change _ = U.value n b y + _ - U.value n b y
        simp
      rw [hEq]
      exact h.sub analyticAt_const
    have h := p8YNativeColorContraction_weightedTaylor_eq_allocate_of_wickMass T j l hMem c α x
      hR a hAnalytic (fun u => sourceRGOutgoingWickTerm_analyticOnNhd_of_input g I c α x u hInput)
      (hBasis α x) (fun o => p8YNativeAllocatedWickRows_of_colorInvariant T j H hs hρ hI hK hV e c o α x)
    dsimp only at h
    rw [hV', sourceTaylorReadout_comp_cast] at h
    exact h
  · simp only [sourceRGRawColorContraction_eq_zero_of_ne_degree g c _ α x hn, mul_zero,
      allocate, Finset.sum_const_zero, coefficientRgSourceTaylorReadout, iteratedFDeriv_fun_zero,
      Pi.zero_apply, ContinuousMultilinearMap.zero_apply]

/-- The exact normalized native recurrence consumes the signed Taylor
carrying identity and its native coefficient bounds, with the allocated
position rows provided by the incoming colour invariant. -/
theorem p8YNativeSignedReadout_succ_eq_orderedField_of_colorInvariant_and_TaylorBasis (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j)) {R : NNReal} (hR : 0 < R)
    {m n : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let E := coefficientRgSourceTupleSupport e
    let v (t : Fin (m+1)) : E := ⟨e t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    let l := List.ofFn e
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n a y => T.signedLatticeReadout j n a y l.get
    let ζ := T.prescription.normalization j
    let δ (k : ℕ) (A : CoefficientRgFiniteSource E) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField k A n α x
    let C {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (A : CoefficientRgFiniteSource E) :=
      sourceRGRawColorContraction g (r+1) c (fun _ => T.runningSourceInput j E A) n α x
    (coefficientRgSourceTaylorReadout (δ (j+1)) v =
      ζ⁻¹ ^ (n / 2) * (coefficientRgSourceTaylorReadout (δ j) v +
        (∑' u : JetKernelOneStepCanonicalSelfIndex, coefficientRgSourceTaylorReadout (C u.datum) v) +
        ∑' r, ∑' c : JetKernelOneStepColorDatum (r+2),
          coefficientRgSourceTaylorReadout (fun A => ((r+2).factorial : ℂ)⁻¹ * C c A) v)) →
    (∀ n b y, AnalyticOnNhd ℂ (fun t => T.runningSourceInput j E t n b y) (Metric.ball 0 (R : ℝ))) →
    (∀ {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) b y,
      Summable fun u : SourceRGOutgoingWickIndex c × ℕ =>
        (∑ f : Fin u.2 → E, ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm g c (fun _ => T.runningSourceInput j E t) b y u.1) f‖) * (R : ℝ) ^ u.2) →
    T.signedLatticeReadout (j+1) n α x e =
      sourceRGRawNormalize ζ (orderedField g V l) n α x := by
  intro E v l g V ζ δ C hTaylor hInput hBasis
  apply p8YNativeSignedReadout_succ_eq_orderedField_of_allocatedTaylor T j (by omega) e α x
  · exact hTaylor
  · intro r c a
    exact p8YNativeWeightedAllocation_of_colorInvariant_and_TaylorBasis T j H hs hρ hI hK hV
      e c α x hR a hInput (hBasis c)

/-- The counted native Taylor successor gives the receiving recurrence
once the coordinate Taylor basis sums are available on the same disc. -/
theorem p8YNativeSignedReadout_succ_eq_orderedField_of_countedTaylor (j : ℕ) {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hζ : T.prescription.normalization j ≠ 0)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j)) {R : NNReal} (hR : 0 < R)
    {m n : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let E := coefficientRgSourceTupleSupport e
    let v (t : Fin (m+1)) : E := ⟨e t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
    let l := List.ofFn e
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n a y => T.signedLatticeReadout j n a y l.get
    let ζ := T.prescription.normalization j
    let s := infraredScale T.native.shell j
    let I := T.runningSourceInput j E
    let δ := sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField (F := E) j
    let M {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (m : ℕ) :=
      (∑ f : Fin m → E, T.runningSourceWickDatumMass j κ ρ c f) * (R : ℝ) ^ m
    SourceRGOrdinaryWickWordBudget g I ρ s ζ R →
    (∀ {r m : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (_hm : m ≠ 0) (f : Fin m → E)
      (h : JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex)
      (π : Equiv.Perm (Fin c.external)),
      Summable fun u : (Fin (c.pairs + c.pairs) → JetLeg × Pt) × (Fin c.external → JetLeg × Pt) =>
        let b := fun k => (u.2 k).1
        let y := fun k => (u.2 k).2
        s ^ jetWordOrder b * sourceRGFixedMarkOutgoingWeight κ s y (Subtype.val ∘ f) *
          ‖coefficientRgSourceTaylorReadout (fun t =>
            sourceRGOutgoingWickTerm g c (fun _ => I t) b y (π,u.1,h)) f‖) →
    (Summable fun u : JetKernelOneStepCanonicalSelfIndex × ℕ => M u.1.datum (u.2+1)) →
    (Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r+2) × ℕ => M u.2.1 (u.2.2+1)) →
    (∀ n b y, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun t => δ t n b y) p 0 R) →
    (∀ {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) b y,
      Summable fun u : SourceRGOutgoingWickIndex c × ℕ =>
        (∑ f : Fin u.2 → E, ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm g c (fun _ => T.runningSourceInput j E t) b y u.1) f‖) * (R : ℝ) ^ u.2) →
    T.signedLatticeReadout (j+1) n α x e =
      sourceRGRawNormalize ζ (orderedField g V l) n α x := by
  intro E v l g V ζ s I δ M hOrd hRows hS hB hIn hBasis
  have hκ := ((Classical.choice H.1.2) : JetKernelTreeShellControl g κ s c₁ cΓ).kappa_nonneg
  have hTaylor := (T.runningSourceFieldDifference_series_and_readout_succ_of_wickMajorants j
    hκ hρ hζ hR hOrd hRows hS hB hIn n α x).2 (by omega) v
  have hInput (k b y) : AnalyticOnNhd ℂ (fun t => I t k b y) (Metric.ball 0 (R : ℝ)) := by
    intro t ht
    obtain ⟨p, hp⟩ := hIn k b y
    refine analyticAt_const.fun_add (hp.analyticAt_of_mem ?_)
    rwa [Metric.mem_eball, ← ENNReal.ofReal_coe_nnreal, edist_lt_ofReal]
  exact p8YNativeSignedReadout_succ_eq_orderedField_of_colorInvariant_and_TaylorBasis T j H hs hρ hI
    hK hV hR e α x hTaylor hInput hBasis

end TiltedIsing.Impl.RG
