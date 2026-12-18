-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitiveReceiving
public import TiltedIsing.Impl.RG.JetKernelLowFunctions
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitiveReceiving
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitiveFourier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorCompleteSampler
import Mathlib.Tactic.LinearCombination

/-! # Common receiving waves for the rooted ordinary test -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical PhysicalT3Successor

local notation "Q[" T "]" => Pt ⧸ torusFirstStepModePeriodLattice T

/-- Only modes with a nonzero physical inverse Fourier multiplier
are needed. Their circular radius is the one used by the sampler. -/
@[expose] noncomputable def physicalT3UVReceivingModes {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4) (y : Fin 2 → Q[T]) :
    Finset (Fin 2 → AddChar Q[T] ℂ) :=
  Finset.univ.filter fun χ => singletonReceivingMultiplier G A k ζ α χ y ≠ 0

/-- The actual plane test on each active Fourier fibre of the ordered
native receiving pair. The coefficients outside this mode window
already vanish by the physical projector. -/
@[expose] noncomputable def physicalT3UVReceivingPlaneWave {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4) (y : Fin 2 → Q[T])
    (χ : ↥(physicalT3UVReceivingModes G A k ζ α y)) (i : Fin 2) :
    JetLowFunction (jetEnlargedSamplingRadius (physicalNativeShellChart A) k) (α i) :=
  let q := singletonGridMomentum G A α χ.val
  JetLowFunction.planeWave _ (α i) ⟨(q i).1, (q i).2⟩ (by
    rw [jetComplexCoordinates_norm]
    exact singletonReceivingMomentum_le_samplingRadius G A k ζ α χ.val y
      (Finset.mem_filter.mp χ.property).2 i)

private theorem translatedPlaneWave_orderedProduct
    {n : ℕ} {R : ℝ} (α : Fin n → Fin 4) (q : Fin n → ℝ × ℝ)
    (hq : ∀ i, ‖(⟨(q i).1, (q i).2⟩ : ℂ)‖ ≤ R)
    (b : Fin n → JetMultiIndex) (x : Fin n → Pt) (root : Pt) :
    let φ (i : Fin n) := JetLowFunction.planeWave R (α i) ⟨(q i).1, (q i).2⟩ (hq i)
    jetTranslatedJetProduct φ b (⟨(root.1 : ℝ), (root.2 : ℝ)⟩ : ℂ) x =
      jetSymbolPhase α q (fun i => x i + root) * jetWordMultiplier α b q := by
  intro φ
  rw [← planeWave_orderedProduct α q hq b (fun i => x i + root)]
  unfold jetTranslatedJetProduct
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  apply Complex.ext <;> simp [add_comm]

/-- At every retained and omitted sampling position, the physical
receiving probe has the same value as the ordered plane tests on
its active Fourier fibres. The root and both receiving sites remain fixed. -/
theorem physicalT3_uvReceivingProbe_eq_planeWaves {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (root z : Pt) (y : Fin 2 → Q[T]) (b : Fin 2 → JetMultiIndex) :
    physicalT3OrdinaryQuadraticProbe G A k ζ α root y b z =
      ∑ χ : ↥(physicalT3UVReceivingModes G A k ζ α y),
        singletonReceivingMultiplier G A k ζ α χ.val y *
          jetTranslatedJetProduct (physicalT3UVReceivingPlaneWave G A k ζ α y χ) b
            ⟨(root.1 : ℝ), (root.2 : ℝ)⟩ ![0,z] := by
  let X (i : Fin 2) := (![0,z] : Fin 2 → Pt) i + root
  rw [physicalT3OrdinaryQuadraticProbe, ← ordinaryPrimitiveTest_eq_slots G A k ζ α b X y]
  let f (χ : Fin 2 → AddChar Q[T] ℂ) := singletonReceivingMultiplier G A k ζ α χ y *
    (jetSymbolPhase α (singletonGridMomentum G A α χ) X *
      jetWordMultiplier α b (singletonGridMomentum G A α χ))
  change ∑ χ, f χ = _
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun χ => singletonReceivingMultiplier G A k ζ α χ y ≠ 0) Finset.univ)
    (fun χ _ hχ => by
      have hz : singletonReceivingMultiplier G A k ζ α χ y = 0 := by simpa using hχ
      simp [f, hz])]
  change (∑ χ ∈ physicalT3UVReceivingModes G A k ζ α y, f χ) = _
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro χ _
  refine congrArg (singletonReceivingMultiplier G A k ζ α χ.val y * ·) ?_
  exact (translatedPlaneWave_orderedProduct α (singletonGridMomentum G A α χ.val)
    (fun i => by
      rw [jetComplexCoordinates_norm]
      exact singletonReceivingMomentum_le_samplingRadius G A k ζ α χ.val y
        (Finset.mem_filter.mp χ.property).2 i) b ![0,z] root).symm

/-- One sample reads the plane jet at its actual ordered derivative
word, with the same physical Fourier multiplier and the same sampler.
The identity holds separately at every sampling position. -/
theorem physicalT3_uvReceivingSample_eq_planeWaves {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (b : Fin 2 → JetMultiIndex) (hb : (∑ i, (b i).order) < 2)
    (root z : Pt) (y : Fin 2 → Q[T]) (m : JetMultiIndex) (v : Pt) :
    let D := physicalNativeShellChart A
    letI : JetSamplingKernel := jetF54SamplingKernel D
    physicalT3OrdinaryQuadraticReceivingSample G A k ζ α b hb root z y m v =
      if hm : m.order = 2 - ∑ i, (b i).order then
        jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * jetTaylorSampling D.shell k m.order z v *
          (∑ χ : ↥(physicalT3UVReceivingModes G A k ζ α y),
            singletonReceivingMultiplier G A k ζ α χ.val y *
              jetTranslatedJetProduct (physicalT3UVReceivingPlaneWave G A k ζ α y χ)
                (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm))
                ⟨(root.1 : ℝ), (root.2 : ℝ)⟩ ![0,v])
      else 0 := by
  intro D
  unfold physicalT3OrdinaryQuadraticReceivingSample
  split_ifs
  · rw [physicalT3_uvReceivingProbe_eq_planeWaves]
  · rfl

/-- The two independent sample windows on the same rooted receiving
pair retain their signed omissions. The common local term cancels. -/
theorem physicalT3_uvReceivingWindow_sub_eq_complements {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (ζ : ℂ) (α : Fin 2 → Fin 4)
    (b : Fin 2 → JetMultiIndex) (hb : (∑ i, (b i).order) < 2)
    (root z : Pt) (y : Fin 2 → Q[T]) (W₁ W₂ : Finset Pt) :
    let row := physicalT3OrdinaryQuadraticReceivingSample G A k ζ α b hb root z y
    (∑ m, ∑ v ∈ W₁, row m v) - (∑ m, ∑ v ∈ W₂, row m v) =
      (∑ m, ∑' v : {v : Pt // v ∉ W₂}, row m v.val) -
        (∑ m, ∑' v : {v : Pt // v ∉ W₁}, row m v.val) := by
  intro row
  have h₁ := physicalT3_ordinaryQuadraticPrimitive_receiving_eq_local_add_sample G A k ζ α b hb root z y W₁
  have h₂ := physicalT3_ordinaryQuadraticPrimitive_receiving_eq_local_add_sample G A k ζ α b hb root z y W₂
  dsimp only at h₁ h₂
  linear_combination h₂ - h₁

end TiltedIsing.Impl.RG.Packet3
