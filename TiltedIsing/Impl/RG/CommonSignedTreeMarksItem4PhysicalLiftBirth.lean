-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalLiftRestrict
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4DifferentialSeries
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PrescribedDifferential
import Mathlib.Tactic

/-! # Signed birth derivatives in the common physical output norm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Filter
open scoped Topology

/-- The signed sums follow the bounded inclusion while the birth masses
continue to refer to their original spatial and degree weights. -/
theorem Item4Pencil.birthDifferential_map_of_kernelIdentity
    {D : KernelChart} {Qin Q Q' : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (L : Item4Lift D Qin Q J)
    (I : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p Q')
    {R r δ κ b C : ℝ} (hR : r ≤ R)
    (hN : P.NormalReserve L R r) (hBirth : P.BirthDifferential L r δ κ b C) :
    P.BirthDifferential (L.mapPhysicalOutput I) r δ κ b C
    := by
  let L' := L.mapPhysicalOutput I
  intro x hx v
  have hb : ball (0 : Item4EndpointCoordinates D.p Qin J) r ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have ha : L'.action =ᶠ[𝓝 x] fun y => I (L.action y) :=
    by filter_upwards [hb] with y hy using (P.mapPhysicalOutput_values L I hN hy).1
  have hr : L'.remainder =ᶠ[𝓝 x] fun y => I (L.remainder y) :=
    by filter_upwards [hb] with y hy using (P.mapPhysicalOutput_values L I hN hy).2
  obtain ⟨dB, dR⟩ := hN.hasFDerivAt_ordinary hR hx
  obtain ⟨hB, hTrim, hMass⟩ := hBirth x hx v
  have hda := (I.hasFDerivAt.comp x dB.differentiableAt.hasFDerivAt).congr_of_eventuallyEq ha
  have hdr := (I.hasFDerivAt.comp x dR.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hr
  refine ⟨?_, ?_, hMass⟩
  · rw [hda.fderiv]
    exact hB.mapL I
  · rw [hdr.fderiv]
    exact hTrim.mapL I

/-- The smaller outgoing norm retains the readout derivative;
the original birth restrictions remain available. -/
theorem Item4Pencil.hasDifferential_map_of_kernelIdentity
    {D : KernelChart} {Qin Q Q' : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (L : Item4Lift D Qin Q J)
    (I : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p Q')
    (hI : ∀ K, (I K).val = K.val) {R r δ κ b C : ℝ} (hR : r ≤ R) (hr : r ≤ 1)
    (hκ : 0 < Q'.κ) (hb : 1 ≤ Q'.ρ) (hs : Q'.s = infraredScale D.shell (J + 1))
    (hζ : 1 + P.ratio ≠ 0) (hN : P.NormalReserve L R r)
    (hBirth : P.BirthDifferential L r δ κ b C) :
    P.HasDifferential (L.mapPhysicalOutput I) r
    := by
  have hNormal := P.normalReserve_map_of_kernelIdentity L I hI hR hN
  have hSigned := P.birthDifferential_map_of_kernelIdentity L I hR hN hBirth
  exact P.hasDifferential_of_normalReserve_and_signed (L.mapPhysicalOutput I)
    hR hr hκ hb hs hζ hNormal (fun x hx v => (hSigned x hx v).1)

end TiltedIsing.Impl.RG.Packet3
