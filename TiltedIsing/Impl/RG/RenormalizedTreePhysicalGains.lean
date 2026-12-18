-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalRepeated
import Mathlib.Tactic

/-! # Physical-class single-kernel localization gains

§5.4.1 [`sec:infrared-scales`]. The local coefficients and remainders in this module
belong to the same physical interaction W. Local resonant sectors provide
its jets; the full interaction provides its remainder. Repeated quartics
are estimated by exchange of equal labels before taking absolute values.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Quasi-particle signs preserve Euclidean momentum size. -/
theorem infraredSignedMomentum_norm (a : Fin 4) (q : ℝ × ℝ) :
    momentumNorm (infraredSignedMomentum a q) = momentumNorm q := by
  unfold infraredSignedMomentum
  split_ifs
  · rfl
  · simp [momentumNorm]

/-- Local-sector extraction does not increase any spatial moment. -/
theorem RenormalizedQuasiparticleInteraction.localResonantKernel_moment_le
    (W : RenormalizedQuasiparticleInteraction) (k r : ℕ) :
    rgOrderedKernelSpatialMoment W.localResonantKernel k r ≤
      rgOrderedKernelSpatialMoment W.lattice k r := by
  simp only [rgOrderedKernelSpatialMoment, tsum_fintype]
  apply Finset.sum_le_sum
  intro α _
  apply (W.localResonantKernel.moment_summable k α r).tsum_le_tsum _
    (W.lattice.moment_summable k α r)
  intro x
  simp only [localResonantKernel]
  split_ifs
  · rw [W.kernel_norm]
  · simp only [norm_zero, zero_mul]
    apply mul_nonneg (norm_nonneg _)
    apply pow_nonneg
    have hn : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
    linarith

/-- Recombining the Fermi phase and the signed quasi-particle phase gives
the original physical Fourier phase, term by term. -/
theorem infraredPhysicalPhase_eq {k : ℕ} (p : Fin 2 → ℝ × ℝ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ)
    (x : RGAnchoredPositionTuple k) :
    rgOrderedKernelFourierPhase (infraredPhysicalMomenta p α q) x =
      infraredFermiPhase p α x.1 *
        rgOrderedKernelFourierPhase (fun i => infraredSignedMomentum (α i) (q i)) x := by
  have hvec : infraredPhysicalMomenta p α q =
      (fun i => infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i)))) +
        (fun i => infraredSignedMomentum (α i) (q i)) := by
    funext i
    dsimp [infraredPhysicalMomenta, infraredSignedMomentum]
    split_ifs <;> simp <;> abel
  rw [hvec, infraredFourierPhase_add]
  rfl

/-- On a locally resonant sector, the full physical coefficient equals
the Fourier coefficient of the local-sector kernel at signed quasi
momenta. This equality is used only on that sector. -/
theorem RenormalizedQuasiparticleInteraction.physicalFourier_localResonant_eq
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : RenormalizedPhysicalMomenta W α)
    (hr : InfraredReciprocalMomentum
      (∑ i, infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i))))) :
    W.physicalFourier k α q.quasi = rgOrderedKernelFourier W.localResonantKernel k α
      (fun i => infraredSignedMomentum (α i) (q.quasi i)) := by
  rw [W.physicalFourier_eq]
  simp only [fourier, rgOrderedKernelFourier, localResonantKernel, if_pos hr, kernel]
  apply tsum_congr
  intro x
  rw [infraredPhysicalPhase_eq]
  ring

/-- A same-flavor black-white quadratic has zero total Fermi momentum. -/
theorem infraredQuadraticLabels_fermi_zero (p : Fin 2 → ℝ × ℝ)
    (α : Fin 2 → Fin 4) (hα : InfraredQuadraticLabels α) :
    (∑ i, infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i)))) = 0 := by
  have hf : infraredLabelFlavor (α 0) = infraredLabelFlavor (α 1) := by
    apply Fin.ext
    exact hα.1
  rw [Fin.sum_univ_two]
  by_cases hc : (α 0).val % 2 = 0
  · have hc1 : (α 1).val % 2 ≠ 0 := by have h := hα.2; omega
    simp [infraredSignedMomentum, hc, hc1, hf]
  · have hc1 : (α 1).val % 2 = 0 := by have h := hα.2; omega
    simp [infraredSignedMomentum, hc, hc1, hf]

/-- Every distinct-label quartic has zero total Fermi momentum. -/
theorem infraredQuarticLabels_fermi_zero (p : Fin 2 → ℝ × ℝ)
    (α : Fin 4 → Fin 4) (hα : Function.Injective α) :
    (∑ i, infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i)))) = 0 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective α ⟨hα, Finite.surjective_of_injective hα⟩
  have he := Equiv.sum_comp σ (fun a : Fin 4 =>
    infraredSignedMomentum a (p (infraredLabelFlavor a)))
  change (∑ i, infraredSignedMomentum (σ i) (p (infraredLabelFlavor (σ i)))) = 0
  rw [he]
  norm_num [Fin.sum_univ_succ, infraredSignedMomentum, infraredLabelFlavor]

/-- The physical ordered localization multiplier, with the actual local
jets of W and unsigned quasi-particle input coordinates. -/
@[expose] noncomputable def infraredPhysicalLocalizationFourier
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) : ℂ :=
  infraredOrderedLocalizationFourier W.localResonantKernel k α
    (fun i => infraredSignedMomentum (α i) (q i))

/-- The physical remainder is the full interaction minus its own local
part; nonresonant nonlocal sectors are retained. -/
@[expose] noncomputable def infraredPhysicalRemainderFourier
    (W : RenormalizedQuasiparticleInteraction) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ) : ℂ :=
  W.physicalFourier k α q - infraredPhysicalLocalizationFourier W k α q

/-- The quadratic source gain for every balanced physical label order.
The same-flavor property is proved from W's physical carrier. -/
theorem infraredPhysicalLocalization_quadraticGain
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 2 → Fin 4)
    (hb : InfraredBalancedLabels α) (q : RenormalizedPhysicalMomenta W α)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q.quasi i) ≤ s) :
    ‖infraredPhysicalRemainderFourier W 1 α q.quasi‖ ≤
      rgOrderedKernelSpatialMoment W.lattice 1 2 * s ^ 2 := by
  have hα : InfraredQuadraticLabels α := by
    refine ⟨congrArg Fin.val (q.quadratic_sameFlavor hb), ?_⟩
    apply infraredBalancedLabels_quadratic
    have he : ![α 0, α 1] = α := by funext i; fin_cases i <;> rfl
    simpa only [he] using hb
  have hr : InfraredReciprocalMomentum
      (∑ i, infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i)))) :=
    ⟨0, 0, by rw [infraredQuadraticLabels_fermi_zero W.fermiPoint α hα]; norm_num; rfl⟩
  unfold infraredPhysicalRemainderFourier infraredPhysicalLocalizationFourier
  rw [W.physicalFourier_localResonant_eq 1 α q hr]
  exact (infraredOrderedLocalization_quadraticGain W.localResonantKernel α hα _ hs
    (fun i => by simpa only [infraredSignedMomentum_norm] using hq i)).trans
      (mul_le_mul_of_nonneg_right (W.localResonantKernel_moment_le 1 2) (sq_nonneg s))

/-- The quartic source gain for every physical label tuple. Repeated
labels are exchanged before the spatial absolute sum, so this includes
all resonances without an arithmetic assumption. -/
theorem infraredPhysicalLocalization_quarticGain
    (W : RenormalizedQuasiparticleInteraction) (α : Fin 4 → Fin 4)
    (q : RenormalizedPhysicalMomenta W α)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q.quasi i) ≤ s) :
    ‖infraredPhysicalRemainderFourier W 3 α q.quasi‖ ≤
      rgOrderedKernelSpatialMoment W.lattice 3 1 * s := by
  by_cases hα : Function.Injective α
  · have hr : InfraredReciprocalMomentum
        (∑ i, infraredSignedMomentum (α i) (W.fermiPoint (infraredLabelFlavor (α i)))) :=
      ⟨0, 0, by rw [infraredQuarticLabels_fermi_zero W.fermiPoint α hα]; norm_num; rfl⟩
    unfold infraredPhysicalRemainderFourier infraredPhysicalLocalizationFourier
    rw [W.physicalFourier_localResonant_eq 3 α q hr]
    exact (infraredOrderedLocalization_quarticGain W.localResonantKernel α _ hs
      (fun i => by simpa only [infraredSignedMomentum_norm] using hq i)).trans
        (mul_le_mul_of_nonneg_right (W.localResonantKernel_moment_le 3 1) hs)
  · obtain ⟨i, j, he, hne⟩ := Function.not_injective_iff.mp hα
    simp only [infraredPhysicalRemainderFourier, infraredPhysicalLocalizationFourier,
      infraredOrderedLocalizationFourier, if_neg hα, sub_zero]
    exact W.physicalFourier_repeated_gain 3 α q i j hne he hs hq

end TiltedIsing.Impl.RG
