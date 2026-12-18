-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativePairRows

/-! # Reorder the finite image and internal-window sums at fixed surviving sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- For fixed surviving sites and a fixed ordering of the four slots,
move the original UV image tuple outside the internal receiving sum.
The internal window for that tuple is exactly the incidence filter of
the original mask. This allows the image window, the colour guards and
the retained or omitted address test to depend on the internal sites. -/
theorem uvJointOutgoing_sum_internal_imageFibres_eq_pinnedPair
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p)
    (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x)
    (q : Q[T] × Q[T]) (b w : Fin 2)
    {I : Type*} (images : Finset I) (out : I → Fin 4 → X[T])
    (amplitude : I → ℂ) (W : Fin 2 → Fin 2 → Finset (Q[T] × Q[T]))
    (keep : I → Fin 2 → Fin 2 → Q[T] × Q[T] → Prop) :
    let c : Fin 4 → Fin 2 := ![1,0,1,0]
    let recv i (l : Fin 4) := physicalT3UVReceivingCoefficient G S O 0 (c l) (out i l)
    let g (a d : Fin 2) (t : Q[T] × Q[T]) := quotientShellPairing G (movingNativeChart O) V 0
      ((jetBlackLabel a, JetMultiIndex.zero), t.1)
      ((jetWhiteLabel d, JetMultiIndex.zero), t.2)
    (∑ a : Fin 2, ∑ d : Fin 2, ∑ t ∈ W a d, ∑ i ∈ images.filter (fun i => keep i a d t),
      amplitude i * ((∏ l, recv i l (![jetBlackLabel b, jetWhiteLabel w, jetBlackLabel a,
        jetWhiteLabel d] l) (![q.1,q.2,t.1,t.2] l)) * g a d t)) =
      ∑ i ∈ images, amplitude i *
        ((recv i 0 (jetBlackLabel b) q.1 * recv i 1 (jetWhiteLabel w) q.2) *
          physicalT3PinnedUVInternalPair G S O V (torusFirstStepModeCoordinates (o (out i 2)))
            (torusFirstStepModeCoordinates (o (out i 3)))
            (fun a d => (W a d).filter (fun t => keep i a d t))) := by
  intro c recv g
  let f (i : I) (a d : Fin 2) (t : Q[T] × Q[T]) :=
    (∏ l, recv i l (![jetBlackLabel b, jetWhiteLabel w, jetBlackLabel a, jetWhiteLabel d] l)
      (![q.1,q.2,t.1,t.2] l)) * g a d t
  change (∑ a, ∑ d, ∑ t ∈ W a d, ∑ i ∈ images.filter (fun i => keep i a d t),
    amplitude i * f i a d t) = _
  have hexchange :
      (∑ a, ∑ d, ∑ t ∈ W a d, ∑ i ∈ images.filter (fun i => keep i a d t),
        amplitude i * f i a d t) =
      ∑ i ∈ images, ∑ a, ∑ d, ∑ t ∈ (W a d).filter (fun t => keep i a d t),
        amplitude i * f i a d t := by
    simp only [Finset.sum_filter]
    let term (i : I) (a d : Fin 2) (t : Q[T] × Q[T]) :=
      if keep i a d t then amplitude i * f i a d t else 0
    change (∑ a, ∑ d, ∑ t ∈ W a d, ∑ i ∈ images, term i a d t) =
      ∑ i ∈ images, ∑ a, ∑ d, ∑ t ∈ W a d, term i a d t
    have hinner (a d : Fin 2) :
        (∑ t ∈ W a d, ∑ i ∈ images, term i a d t) =
        ∑ i ∈ images, ∑ t ∈ W a d, term i a d t := Finset.sum_comm
    simp only [hinner]
    have hmiddle (a : Fin 2) :
        (∑ d, ∑ i ∈ images, ∑ t ∈ W a d, term i a d t) =
        ∑ i ∈ images, ∑ d, ∑ t ∈ W a d, term i a d t := Finset.sum_comm
    simp only [hmiddle]
    exact Finset.sum_comm
  rw [hexchange]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.mul_sum]
  exact congrArg (amplitude i * ·)
    (uvJointOutgoing_sum_internal_eq_pinnedPair_of_section G S O V (out i) o ho q b w
      (fun a d => (W a d).filter (fun t => keep i a d t)))

/-- At a fixed image tuple, splitting its internal window preserves the
signed covariance product. In particular both resulting windows can be
passed to the same paired estimate. -/
theorem physicalT3PinnedUVInternalPair_filter_add_compl
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p) (b w : Pt)
    (W : Fin 2 → Fin 2 → Finset (Q[T] × Q[T]))
    (keep : Fin 2 → Fin 2 → Q[T] × Q[T] → Prop) :
    physicalT3PinnedUVInternalPair G S O V b w (fun a d => (W a d).filter (keep a d)) +
      physicalT3PinnedUVInternalPair G S O V b w
        (fun a d => (W a d).filter (fun t => ¬ keep a d t)) =
      physicalT3PinnedUVInternalPair G S O V b w W := by
  simp only [physicalT3PinnedUVInternalPair, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_filter_add_sum_filter_not

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
