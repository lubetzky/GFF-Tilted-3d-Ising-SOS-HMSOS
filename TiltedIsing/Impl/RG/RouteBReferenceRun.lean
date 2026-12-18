-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.Reference.ReceivingInteraction

/-! # The sampled C.3 run on the physical Taylor chart

Both endpoints use the same UV coefficient family. The incoming ratio
starts at zero in the stored history, since both sampled endpoints already
absorb the UV ratio. The shell-zero covariance still includes that ratio in
its dressing. The positive shells regenerate the local singleton density
once after the source trim.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The native ratio at a positive incoming shell. -/
noncomputable def routeBReferenceIncoming (G : AdaptedInfraredCutoffData) (g : ℝ) :
    ℕ → ℂ
  | 0 => 0
  | j + 1 => nativeStepRatio G g (j + 1)

/-- The native values that dress the linear covariance at each depth,
including the UV ratio in the first infrared shell. -/
noncomputable def routeBReferenceCovarianceHistory
    (G : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) : Hist j :=
  fun i => ((0, 0, packet7C3Quartic G g i.val), nativeStepRatio G g i.val)

/-- The reference run evaluated by Item 5 on the same chart as the physical
run. Its covariance table is taken from the linear-dispersion branch. -/
noncomputable def packet8RouteBReferenceRun (A : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters (physicalNativeShellChart A)).discriminant)^r •
      V f m hf χ α r).variation Set.univ) ≠ ⊤) :
    Item5PrescribedExpansion (physicalKernelChart A false) := by
  classical
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  let hist (j : ℕ) : JetFlowLocalVector × ℂ :=
    ((0, 0, packet7C3Quartic G g j), routeBReferenceIncoming G g j)
  exact {
    ordinary := packet7C3SampledOrdinarySeed G
      (fun f α => if hf : 2 ≤ f then
        (packet7C3SeedPhysicalFactor G f : ℂ) • W f 0 hf Fin.elim0 α
        else 0)
      (1 + nativeStepRatio G g 0)
    history := hist
    initial := fun e => sourceRGRawNormalize (1 + nativeStepRatio G g 0)
      (routeBReferenceSource G g c W e)
    source := fun j e v u => if v = u then
      c e.2 v * packet7C3Density G g j (packet7C3Chirality (referenceLatticeOrientedFlavor G v))
      else 0
    oldPair := fun
      | 0 => (physicalKernelChart A true).pair (routeBReferenceCovarianceHistory G g 0)
      | j + 1 => (physicalKernelChart A true).oldUnitPair
          (routeBReferenceCovarianceHistory G g (j + 1))
    outgoing := fun j => nativeStepRatio G g (j + 1) }

private theorem routeB_rescalePairing_one {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) : rescalePairing g 1 = g := by
  cases g
  simp [rescalePairing]

/-- Rescaling the stored table recovers the native dressed covariance,
even at depth zero where the ratio used to prepare the endpoints is zero. -/
theorem packet8RouteBReferenceRun_paired (A : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (j : ℕ)
    (hz : 1 + routeBReferenceIncoming (physicalNativeShellChart A) g j ≠ 0) :
    (packet8RouteBReferenceRun A g c V hfin).toPrimitive.paired j =
      (physicalKernelChart A true).pair
        (routeBReferenceCovarianceHistory (physicalNativeShellChart A) g j) := by
  cases j with
  | zero =>
    simpa only [Item5PrescribedExpansion.toPrimitive, packet8RouteBReferenceRun,
      routeBReferenceIncoming, add_zero] using
      routeB_rescalePairing_one ((physicalKernelChart A true).pair
        (routeBReferenceCovarianceHistory (physicalNativeShellChart A) g 0))
  | succ j =>
    exact (physicalKernelChart A true).rescale_oldUnitPair
      (routeBReferenceCovarianceHistory (physicalNativeShellChart A) g (j + 1)) hz

/-- The previous shell's outgoing ratio supplies every positive incoming
ratio of the sampled run. -/
theorem packet8RouteBReferenceRun_incoming_succ (A : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) (j : ℕ) :
    let X := packet8RouteBReferenceRun A g c V hfin
    (X.history (j + 1)).2 = X.outgoing j := rfl

/-- The same source support and alternating law holds after the UV field
conversion applied to the initial rows of the run. -/
theorem packet8RouteBReferenceRun_initial_law (A : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin) :
    SourceLaw (packet8RouteBReferenceRun A g c V hfin).initial := by
  let G := physicalNativeShellChart A
  let W f m hf χ α := routeBReferenceUVMeasure G g V f m hf χ α (hfin f m hf χ α)
  intro e n a x
  obtain ⟨hperm, hsupport⟩ := routeBReferenceSource_law G g c W e n a x
  change (∀ σ : Equiv.Perm (Fin n),
    sourceRGRawNormalize (1 + nativeStepRatio G g 0) (routeBReferenceSource G g c W e)
      n (a ∘ σ) (x ∘ σ) = _) ∧ _
  constructor
  · intro σ
    simp only [packet8RouteBReferenceRun, sourceRGRawNormalize, hperm σ]
    ring
  · intro h
    change (1 + nativeStepRatio G g 0)⁻¹ ^ (n / 2) *
      routeBReferenceSource G g c W e n a x = 0
    rw [hsupport h, mul_zero]

end TiltedIsing.Impl.RG.Packet3
