-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale
public import TiltedIsing.Impl.RG.FiniteCutoffDecomposition
public import TiltedIsing.Impl.RG.SignedLatticeReadout

/-! # Ordered testing of the native Route B scalar rows -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer Packet3

/-- At positive order the restoration factor commutes with the signed ordered
sum. Either shell readout can use the same rescaling of its own expansion. -/
theorem packet9RouteBAllOrderScale_hasSum {G : KernelChart} {m : ℕ}
    (X : Item5PrescribedExpansion G) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {ell : ℝ} (hell : 0 < ell) (j : ℕ) {z : ℂ}
    (h : HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
      ((m + 1).factorial : ℂ) * X.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
        ∏ i, A i (e i)) z) :
    HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
      ((m + 1).factorial : ℂ) * (((ell ^ (m + 1))⁻¹ : ℝ) : ℂ) *
        (X.routeBAllOrderScale ell).connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
          ∏ i, A i (e i)) z := by
  refine h.congr_fun fun e => ?_
  have hword : List.ofFn e ≠ [] := by simp [List.ofFn_succ]
  have hr := X.routeBAllOrderScale_restore hell j (List.ofFn e) hword 0 Fin.elim0 Fin.elim0
  rw [List.length_ofFn] at hr
  rw [mul_assoc (((m + 1).factorial : ℂ)), hr]

/-- The native lattice series supplies absolute summability at every
requested order. The signed row identification on the selected trajectory
then calibrates the tested Item 5 output with the same ordered tuple and
the same Taylor factorial, including tuples with repeated edges. -/
theorem packet9RouteBLatticeScalar_hasSum_of_nativeRows
    {ν : StationaryErgodicLozengeLaw}
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (B : CoefficientRgBulkSourceResponseData ν)
    (hShell : ∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j)
    (hTelescope : Packet9LatticeTestedTelescope B)
    {G : KernelChart} (Y : Item5PrescribedExpansion G)
    {m : ℕ} (hm : 3 ≤ m + 1) (j : ℕ)
    (hRow : ∀ e : Fin (m + 1) → CoefficientRgEdge,
      Y.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 = T.signedScalarReadout j e)
    {ε R S} (a : Fin (m + 1) → EdgeSourceProfiles)
    (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
    {ell : ℝ} (hell : 0 < ell) :
    let A := packet9LatticeProfiles a k
    HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
      ((m + 1).factorial : ℂ) * (((ell ^ (m + 1))⁻¹ : ℝ) : ℂ) *
        (Y.routeBAllOrderScale ell).connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
          ∏ i, A i (e i))
      (packet9TaylorPairing (fun e => (B.sourceFunctional e).scaleTerm j) A) := by
  intro A
  apply packet9RouteBAllOrderScale_hasSum Y A hell j
  have hs := (hTelescope.2 (m + 1) hm ε R S a ha k).2.1 j
  refine (hs.hasSum.mul_left ((m + 1).factorial : ℂ)).congr_fun fun e => ?_
  have he : (fun E => (B.sourceFunctional E).scaleTerm j) =
      (fun E => T.shellSource (E := E) j) := funext fun E => hShell E j
  change _ = _ * (coefficientRgSourceTupleReadout (fun E => (B.sourceFunctional E).scaleTerm j) e *
    ∏ i, A i (e i))
  rw [he]
  change _ = ((m + 1).factorial : ℂ) * (T.signedScalarReadout j e * ∏ i, A i (e i))
  rw [← hRow e, ← mul_assoc]

end TiltedIsing.Impl.RG.Weak51
