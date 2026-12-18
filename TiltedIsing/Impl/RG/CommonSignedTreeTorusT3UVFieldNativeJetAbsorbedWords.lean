-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetCharge
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetAbsorbedEmission

/-! # Ordered derivative-labelled receiving tuples on the quotient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The receiving coefficient between two ordered quotient jet slots,
in the corresponding black or white block of the absorbed section map. -/
@[expose] noncomputable def uvFieldNativeSection_receive
    {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (C J : Matrix (Fin m) (Fin m) ℂ) (u v : JetLeg × Q[T]) : ℂ :=
  if u.1.1.val % 2 = 0 then
    (1 + C * J.transpose)⁻¹ (ix.symm u) (ix.symm v)
  else
    (1 + J.transpose * C).transpose⁻¹ (ix.symm u) (ix.symm v)

/-- Expand an absorbed basis vector into the physical colour and jet
slots. Charge support discards the incompatible slots at the section,
before applying a Fourier emission or an exterior test. -/
theorem uvFieldNativeSection_absorbedVector_eq_receivingSum
    {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (P : PhysicalDispersionSetup) (C : Matrix (Fin m) (Fin m) ℂ)
    (hA : (1 + (uvFieldNativeSectionCompensator P ix).transpose * C).det ≠ 0)
    (u : JetLeg × Q[T]) :
    let J := uvFieldNativeSectionCompensator P ix
    let RB := (1 + C * J.transpose)⁻¹
    let RW := (1 + J.transpose * C).transpose⁻¹
    let R := firstStepGaussianLinearGeneratorMap (fun i j => RB i j) (fun i j => RW i j)
    R (uvFieldNativeSectionVector ix u) =
      ∑ v, uvFieldNativeSection_receive ix C J u v • uvFieldNativeSectionVector ix v := by
  intro J RB RW R
  rw [← ix.sum_comp (fun v =>
    uvFieldNativeSection_receive ix C J u v • uvFieldNativeSectionVector ix v)]
  by_cases hu : u.1.1.val % 2 = 0
  · simp only [uvFieldNativeSectionVector, hu, ite_true, R, firstStepGaussianLinearGeneratorMap_black]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (ix j).1.1.val % 2 = 0
    · simp only [uvFieldNativeSection_receive, hu, hj, ite_true, RB, Equiv.symm_apply_apply]
    · have hz := (uvFieldNativeSection_inverse_charge P ix C hA (ix.symm u) j).1
          (by simpa only [Equiv.apply_symm_apply] using hu) hj
      simp only [uvFieldNativeSection_receive, hu, ite_true, RB, J, Equiv.symm_apply_apply,
        hz, zero_smul]
  · simp only [uvFieldNativeSectionVector, hu, ite_false, R, firstStepGaussianLinearGeneratorMap_white]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (ix j).1.1.val % 2 = 0
    · have hz := (uvFieldNativeSection_inverse_charge P ix C hA (ix.symm u) j).2
          (by simpa only [Equiv.apply_symm_apply] using hu) hj
      simp only [uvFieldNativeSection_receive, hu, ite_false, RW, J, Equiv.symm_apply_apply,
        hz, zero_smul]
    · simp only [uvFieldNativeSection_receive, hu, hj, ite_false, RW, Equiv.symm_apply_apply]

/-- One original ordered word expands over derivative-labelled receiving
words with the original signed history factor held fixed. The formula
works before projection and includes repeated receiving sites. -/
theorem uvFieldNativeSection_absorbedWord_eq_receivingSum
    {T : RGTorusShape} {m d e : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (P : PhysicalDispersionSetup) (C : Matrix (Fin m) (Fin m) ℂ)
    (hA : (1 + (uvFieldNativeSectionCompensator P ix).transpose * C).det ≠ 0)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace e)
    (u : Fin d → JetLeg × Q[T]) (b : ℂ) :
    let J := uvFieldNativeSectionCompensator P ix
    let RB := (1 + C * J.transpose)⁻¹
    let RW := (1 + J.transpose * C).transpose⁻¹
    let R := firstStepGaussianLinearGeneratorMap (fun i j => RB i j) (fun i j => RW i j)
    b • ExteriorAlgebra.ιMulti ℂ d (fun i => emit (R (uvFieldNativeSectionVector ix (u i)))) =
      ∑ v : Fin d → JetLeg × Q[T], (b * ∏ i, uvFieldNativeSection_receive ix C J (u i) (v i)) •
        ExteriorAlgebra.ιMulti ℂ d (fun i => emit (uvFieldNativeSectionVector ix (v i))) := by
  intro J RB RW R
  let W := (ExteriorAlgebra.ιMulti ℂ d (M := GeneratorSpace e)).toMultilinearMap
  have h (i : Fin d) : emit (R (uvFieldNativeSectionVector ix (u i))) =
      ∑ v, uvFieldNativeSection_receive ix C J (u i) v • emit (uvFieldNativeSectionVector ix v) := by
    rw [show R (uvFieldNativeSectionVector ix (u i)) = _ from
      uvFieldNativeSection_absorbedVector_eq_receivingSum ix P C hA (u i), map_sum]
    simp only [map_smul, J]
  change b • W _ = _
  rw [funext h, W.map_sum, Finset.smul_sum]
  simp_rw [W.map_smul_univ, smul_smul]
  rfl

end TiltedIsing.Impl.RG.Packet3
