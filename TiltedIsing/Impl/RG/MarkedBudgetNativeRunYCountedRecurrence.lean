-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYNativeAllocationIdentity
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYCoordinateMass
import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSuccessor
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYContractedRecurrence
import Mathlib.Tactic

/-! # The native receiving recurrence from counted Wick mass -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped NNReal ENNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

private theorem summable_branchDatum_order
    (mass : (Σ k : ℕ, JetKernelOneStepColorDatum (k+2) × ℕ) → ℝ)
    (hMass : Summable mass) (r : ℕ) (c : JetKernelOneStepColorDatum (r+2)) :
    Summable (fun t => mass ⟨r, c, t⟩) := by
  let embed (t : ℕ) : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) × ℕ := ⟨r, c, t⟩
  change Summable (mass ∘ embed)
  exact hMass.comp_injective (show Function.Injective embed from
    fun _ _ h => congrArg (fun u => u.2.2) h)

/-- The signed native successor uses the same ordered contraction as physical
Y. The counted masses give the coordinate Taylor control on every contracted
unary datum and every branching datum. -/
theorem p8YNativeSignedReadout_succ_eq_orderedField_of_countedWickMass (j : ℕ) {κ ρ c₁ cΓ : ℝ}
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
    let _v (t : Fin (m+1)) : E := ⟨e t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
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
    T.signedLatticeReadout (j+1) n α x e =
      sourceRGRawNormalize ζ (orderedField g V l) n α x := by
  classical
  intro E v l g V ζ s I δ M hOrd hRows hS hB hIn
  have hκ := ((Classical.choice H.1.2) : JetKernelTreeShellControl g κ s c₁ cΓ).kappa_nonneg
  have hTaylor := (T.runningSourceFieldDifference_series_and_readout_succ_of_wickMajorants j
    hκ hρ hζ hR hOrd hRows hS hB hIn n α x).2 (by omega) v
  have hInput (k b y) : AnalyticOnNhd ℂ (fun t => I t k b y) (Metric.ball 0 (R : ℝ)) := by
    intro t ht
    obtain ⟨p, hp⟩ := hIn k b y
    refine analyticAt_const.fun_add (hp.analyticAt_of_mem ?_)
    rwa [Metric.mem_eball, ← ENNReal.ofReal_coe_nnreal, edist_lt_ofReal]
  let C {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (A : CoefficientRgFiniteSource E) :=
    sourceRGRawColorContraction g (r+1) c (fun _ => I A) n α x
  have hAlloc {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (a : ℂ)
      (hMass : Summable fun t => M c (t+1)) :
      coefficientRgSourceTaylorReadout (fun A => a * C c A) v =
        a * allocate l V (fun K => sourceRGRawColorContraction g (r+1) c K n α x) :=
    p8YNativeWeightedAllocation_of_colorInvariant_and_TaylorBasis T j H hs hρ hI hK hV e c α x hR a
      hInput (fun b y => T.runningSource_wickCoordinateMass_of_datumMass j hκ hρ hζ R c b y
        hOrd (fun hm e h π => hRows c hm e h π) hMass)
  apply p8YNativeSignedReadout_succ_eq_orderedField_of_contractedTaylor T j (Nat.succ_pos m) e α x
  · exact hTaylor
  · intro u
    simpa only [one_mul] using hAlloc u.datum 1 (hS.prod_factor u)
  · intro r c
    let mass (u : Σ k : ℕ, JetKernelOneStepColorDatum (k+2) × ℕ) :=
      M u.2.1 (u.2.2+1)
    have hMass : Summable (fun t => M c (t+1)) :=
      summable_branchDatum_order mass hB r c
    exact hAlloc (r := r+1) c ((r+2).factorial : ℂ)⁻¹ hMass

end TiltedIsing.Impl.RG
