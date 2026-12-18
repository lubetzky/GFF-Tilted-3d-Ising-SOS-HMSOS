-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShellUVFourierReadout
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import TiltedIsing.Impl.RG.GaussianUVYTransferSupport

/-! # Fourier expansion in each source slot of a cutoff cumulant -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The Fourier amplitude of one slot, including the unchanged unit coupling vertex. -/
@[expose] noncomputable def packet9UV_transferAmplitude
    (D : AdaptedInfraredCutoffData) (L : ℝ) (J : Option (ℤˣ → ℝ × ℝ → ℂ))
    (a : Option ((ℤ × ℤ) × ℤˣ)) : ℂ :=
  J.elim (a.elim 1 fun _ => 0) fun f => a.elim 0 fun p =>
    f p.2 (packet8UVTransfer D L p.1) / (L : ℂ)^2

/-- In a cutoff cumulant, each source slot ranges over the actual finite transfer box.
Slots carrying a unit coupling vertex have a singleton label. The expansion retains
the signed cumulant and includes the Fourier area factor separately for each source. -/
theorem packet9UV_cumulant_hasSum_cutoffTransfers
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (N : ℤ)
    {m : ℕ} (J : Fin m → Option (ℤˣ → ℝ × ℝ → ℂ)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let C := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let vertex := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
    let ins := gmt20NativeProfileInsertion P packet7C3UVProfile L N
    let amplitude (i : Fin m) := packet9UV_transferAmplitude D L (J i)
    let input (a : Option ((ℤ × ℤ) × ℤˣ)) :=
      a.elim vertex fun p => ins (packet8UVPlaneWave L p.2 (packet8UVTransfer D L p.1))
    let row (a : Fin m → Option ((ℤ × ℤ) × ℤˣ)) :=
      (∏ i, amplitude i (a i)) •
        gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (input (a i))))
    ∀ read : Grassmann.Algebra (irDim (gmt20NativeUVRadius N) L) →ₗ[ℂ] ℂ,
      HasSum (fun a => read (row a))
        (read (gaussianCovarianceJointCumulant C (fun i =>
          splitAlg (substitute ((J i).elim vertex ins))))) := by
  classical
  intro P c C vertex ins amplitude input row read
  let labels (i : Fin m) : Finset (Option ((ℤ × ℤ) × ℤˣ)) :=
    (J i).elim {none} fun _ => ((packet8UVBox L N) ×ˢ (Finset.univ : Finset ℤˣ)).image some
  let f := firstSourceCumulantMultilinear (V := Fin m) (externalCovarianceFunctional (d := irDim (gmt20NativeUVRadius N) L) C)
  have hSlot (i : Fin m) :
      splitAlg (substitute ((J i).elim vertex ins)) =
        ∑ a ∈ labels i, amplitude i a • splitAlg (substitute (input a)) := by
    cases h : J i with
    | none => simp [labels, amplitude, packet9UV_transferAmplitude, input, h]
    | some profile =>
      simp only [labels, amplitude, packet9UV_transferAmplitude, input, h, Option.elim_some]
      rw [Finset.sum_image (fun _ _ _ _ hEq => Option.some.inj hEq), Finset.sum_product]
      have he := packet8UVProfileInsertion_eq_sum_planeWaves D hL N profile
      change ins profile = _ at he
      rw [he]
      simp only [map_sum, map_smul]
      rfl
  have hInputs : (fun i => splitAlg (substitute ((J i).elim vertex ins))) =
      fun i => ∑ a ∈ labels i, amplitude i a • splitAlg (substitute (input a)) :=
    funext hSlot
  have hSum : gaussianCovarianceJointCumulant C (fun i =>
      splitAlg (substitute ((J i).elim vertex ins))) = ∑ a ∈ Fintype.piFinset labels, row a := by
    rw [hInputs]
    simp_rw [row, ← firstSourceCumulantMultilinear_gaussian C]
    change f _ = _
    rw [f.map_sum_finset]
    exact Finset.sum_congr rfl fun a _ => f.map_smul_univ _ _
  rw [hSum, map_sum]
  apply hasSum_sum_of_ne_finset_zero
  intro a ha
  have hm : ¬ ∀ i, a i ∈ labels i := fun h => ha (Fintype.mem_piFinset.mpr h)
  obtain ⟨i, hi⟩ := not_forall.mp hm
  have hProduct (h : amplitude i (a i) = 0) : read (row a) = 0 := by
    have hz : ∏ j, amplitude j (a j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h
    simp [row, hz]
  cases hJ : J i with
  | none =>
    cases ha : a i with
    | none => exact (hi (by simp [labels, hJ, ha])).elim
    | some p => exact hProduct (by simp [amplitude, packet9UV_transferAmplitude, hJ, ha])
  | some profile =>
    cases ha : a i with
    | none => exact hProduct (by simp [amplitude, packet9UV_transferAmplitude, hJ, ha])
    | some p =>
      have hp : p.1 ∉ packet8UVBox L N := by
        intro hm
        apply hi
        rw [ha]
        simp only [labels, hJ, Option.elim_some]
        exact Finset.mem_image.mpr ⟨p, Finset.mem_product.mpr ⟨hm, Finset.mem_univ _⟩, rfl⟩
      have hz : input (a i) = 0 :=
        ha ▸ packet8UVProfileInsertion_zero_of_notMem_box D hL N p.2 hp
      have hzero : f (fun j => splitAlg (substitute (input (a j)))) = 0 :=
        f.map_coord_zero i (by rw [hz, map_zero, map_zero])
      have hc := firstSourceCumulantMultilinear_gaussian C
        (fun j => splitAlg (substitute (input (a j))))
      change f _ = _ at hc
      simp only [row, ← hc, hzero, smul_zero, map_zero]

end TiltedIsing.Impl.RG.Weak51
