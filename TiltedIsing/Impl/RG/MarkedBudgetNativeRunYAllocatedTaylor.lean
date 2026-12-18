-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYFieldTaylorAllocation
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkReadout

/-! # Assemble the signed native colour coefficient from its Wick rows -/

public section

namespace TiltedIsing.Impl.RG

open Classical Packet3 Weak51 Weak51.FiniteWindow.TwoRun

/-- Summing the Wick histories commutes with the finite owner map sum,
with the same source factorial and child factorials on both sides. -/
theorem sourceRGRawColorContraction_allocate_eq_tsum_wickRows_of_summable
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (c : JetKernelOneStepColorDatum (r+1)) (l : SourceWord) (V : SourceWord → Raw)
    (α : Fin c.external → JetLeg) (x : Fin c.external → Pt)
    (hRows : ∀ o : Fin l.length → Fin (r+1), Summable fun u =>
      ‖sourceRGOutgoingWickTerm g c (fun i => V (subword l o i)) α x u‖) :
    allocate l V (fun K => sourceRGRawColorContraction g (r+1) c K c.external α x) =
      ∑' u, allocate l V (fun K => sourceRGOutgoingWickTerm g c K α x u) := by
  let w (o : Fin l.length → Fin (r+1)) : ℂ :=
    ∏ i, (((subword l o i).length.factorial : ℕ) : ℂ)
  let f (o : Fin l.length → Fin (r+1)) (u : SourceRGOutgoingWickIndex c) :=
    sourceRGOutgoingWickTerm g c (fun i => V (subword l o i)) α x u
  have h (o : Fin l.length → Fin (r+1)) :
      (∑' u, f o u) = sourceRGRawColorContraction g (r+1) c
        (fun i => V (subword l o i)) c.external α x :=
    (sourceRGRawColorContraction_hasSum_of_wickRows g c _ α x (hRows o)).tsum_eq
  have hsum : ∀ o ∈ (Finset.univ : Finset (Fin l.length → Fin (r+1))),
      Summable (fun u => w o * f o u) := fun o _ => (hRows o).of_norm.mul_left (w o)
  change (l.length.factorial : ℂ)⁻¹ * (∑ o, w o *
    sourceRGRawColorContraction g (r+1) c (fun i => V (subword l o i)) c.external α x) =
      ∑' u, (l.length.factorial : ℂ)⁻¹ * ∑ o, w o * f o u
  rw [tsum_mul_left, Summable.tsum_finsetSum hsum]
  simp only [tsum_mul_left, h]

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- At the native receiving shell the whole retained-colour Taylor
coefficient is the signed ordered source allocation. The Taylor interchange
and the finite owner sum use their respective absolute row masses. -/
theorem p8YNativeColorContraction_taylorReadout_eq_allocate_of_wickMass (j : ℕ)
    {E : Finset CoefficientRgEdge} (l : SourceWord) (hl : ∀ e ∈ l, e ∈ E)
    {r : ℕ} (c : JetKernelOneStepColorDatum (r+1))
    (α : Fin c.external → JetLeg) (x : Fin c.external → Pt)
    {R : NNReal} (hR : 0 < R)
    (hAnalytic : ∀ n a y, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        j A n a y) 0) :
    let e (t : Fin l.length) : E := ⟨l.get t, hl _ (List.get_mem l t)⟩
    let g := sourceRGPairing T.native T.shells j
    let V : SourceWord → Raw := fun l n a y => T.signedLatticeReadout j n a y l.get
    let f (u : SourceRGOutgoingWickIndex c) (A : CoefficientRgFiniteSource E) :=
      sourceRGOutgoingWickTerm g c (fun _ => T.runningSourceInput j E A) α x u
    (∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 (R : ℝ))) →
    (Summable fun v : SourceRGOutgoingWickIndex c × ℕ =>
      (∑ a : Fin v.2 → E, ‖coefficientRgSourceTaylorReadout (f v.1) a‖) * (R : ℝ) ^ v.2) →
    (∀ o : Fin l.length → Fin (r+1), Summable fun u =>
      ‖sourceRGOutgoingWickTerm g c (fun i => V (subword l o i)) α x u‖) →
    coefficientRgSourceTaylorReadout (fun A => sourceRGRawColorContraction g (r+1) c
      (fun _ => T.runningSourceInput j E A) c.external α x) e =
      allocate l V (fun K => sourceRGRawColorContraction g (r+1) c K c.external α x) := by
  intro e g V f hWick hBasis hRows
  rw [sourceRGRawColorContraction_taylorReadout_eq_wickSum_of_weightedBasis g c
    (fun A _ => T.runningSourceInput j E A) α x hR hWick hBasis,
    sourceRGRawColorContraction_allocate_eq_tsum_wickRows_of_summable g c l V α x hRows]
  apply tsum_congr
  intro u
  exact p8YFieldWickTerm_taylorReadout_eq_allocate T j l hl hAnalytic c α x u

end TiltedIsing.Impl.RG
