-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosRootAverageNode

/-! # Sector and complete-fiber sampling
§6.2.3 [`sec:hmsos-rooting`]. The carriers are the exact preimages of the volume-selected
reference lifts, not a truncated fiber or a model gas. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- The full fiber partition above a compatible reference matching,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosCompleteFiberPartition (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ :=
  ∑' H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ // H ∈ rootingT1Preimages n Θ₁ Θ₂ M},
    physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1

/-- Sector law `ν`, with mass proportional to the complete fiber partition,
§6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosSectorMass (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ :=
  physicalHmsosCompleteFiberPartition β M / physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂

/-- The conditional law `π` of a complete fiber, §6.2.3 [`sec:hmsos-rooting`]. -/
def physicalHmsosCompleteFiberMass (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (p : RootingVolumeExactPreimageSum n Θ₁ Θ₂) : ℝ :=
  physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 /
    physicalHmsosCompleteFiberPartition β p.1

/-- Every fiber containing a state has strictly positive, finite partition
function; sampling the sector and then that fiber gives the diagonal Gibbs
mass of that state, §6.2.3 [`sec:hmsos-rooting`]. -/
theorem physicalHmsos_sectorFiber_mass (β : ℝ) (hβ : 0 < β)
    {n Θ₁ Θ₂ : ℕ+} (p : RootingVolumeExactPreimageSum n Θ₁ Θ₂) :
    Summable (fun H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
      H ∈ rootingT1Preimages n Θ₁ Θ₂ p.1} =>
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) ∧
    0 < physicalHmsosCompleteFiberPartition β p.1 ∧
    physicalHmsosSectorMass β p.1 * physicalHmsosCompleteFiberMass β p =
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ p.2.1 /
        physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
  have hs := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.1.comp_injective
    (i := fun H => (⟨p.1,H⟩ : RootingVolumeExactPreimageSum n Θ₁ Θ₂))
    (by intro H K h; exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
  have hp : 0 < physicalHmsosCompleteFiberPartition β p.1 :=
    lt_of_lt_of_le (Real.exp_pos _) (hs.le_tsum p.2 (fun H _ => (Real.exp_pos _).le))
  refine ⟨hs,hp,?_⟩
  unfold physicalHmsosSectorMass physicalHmsosCompleteFiberMass
  field_simp

/-- The diagonal partition is the sum of complete-fiber partitions,
§6.2.3 [`sec:hmsos-rooting`]. Summability excludes vacuous real-tsum identities. -/
theorem physicalHmsos_completeFiberPartition_sum (β : ℝ) (hβ : 0 < β)
    (n Θ₁ Θ₂ : ℕ+) :
    Summable (physicalHmsosCompleteFiberPartition β (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)) ∧
    (∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalHmsosCompleteFiberPartition β M) =
      physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
  have hs := (physicalHmsos_strip_counting β hβ n Θ₁ Θ₂).2.1
  have hf (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
      Summable (fun H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
        H ∈ rootingT1Preimages n Θ₁ Θ₂ M} => physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1) :=
    hs.comp_injective (i := fun H => (⟨M,H⟩ : RootingVolumeExactPreimageSum n Θ₁ Θ₂))
      (by intro H K h; exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq)
  refine ⟨?_,?_⟩
  · exact (summable_sigma_of_nonneg (fun _ => (Real.exp_pos _).le)).mp hs |>.2
  · exact (hs.tsum_sigma' hf).symm

end
end TiltedIsing.Impl.Transfer
