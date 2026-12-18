-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AbsorbedDensity
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardMarkedLogSeries
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Ring.GeomSum

/-! # Evaluating the independently marked formal logarithm at a finite cutoff -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock

private theorem tsum_coeff_mul_of_norm_summable {A : Type*} [NormedRing A] [CompleteSpace A]
    (F G : PowerSeries A) (hF : Summable fun r => ‖PowerSeries.coeff r F‖)
    (hG : Summable fun r => ‖PowerSeries.coeff r G‖) :
    Summable (fun r => ‖PowerSeries.coeff r (F * G)‖) ∧
      (∑' r, PowerSeries.coeff r (F * G)) =
        (∑' r, PowerSeries.coeff r F) * ∑' r, PowerSeries.coeff r G := by
  constructor
  · have H := summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG
    simpa only [PowerSeries.coeff_mul] using H
  · have H := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG
    simpa only [PowerSeries.coeff_mul] using H.symm

private theorem left_inverse_markedOrdinary {m : ℕ} (W : Packet7C3MarkedWeight m)
    (hW : scalarPart W.ordinary ≠ 0) :
    let s := scalarPart W.ordinary
    let I := s⁻¹ • ∑ k ∈ Finset.range (4*m+1), (1 - s⁻¹ • W.ordinary)^k
    I * W.ordinary = 1 := by
  intro s I
  let u : Alg m := 1 - s⁻¹ • W.ordinary
  have hu : scalarPart u = 0 := by simp [u, s, scalarPart_one, hW]
  have hp : u^(4*m+1) = 0 := pow_eq_zero_of_scalarPart_eq_zero_of_le hu le_rfl
  change (s⁻¹ • ∑ k ∈ Finset.range (4*m+1), u^k) * W.ordinary = 1
  rw [Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm,
    show s⁻¹ • W.ordinary = 1 - u by dsimp [u]; abel, geom_sum_mul_neg, hp, sub_zero]

noncomputable local instance markedFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance markedNormedRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

local instance markedComplete (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

/-- The finite marked readout is the sum of the mixed formal logarithm
coefficients once the ordinary and marked series are absolutely summable.
The moment identities are evaluated by multiplication, so the proof
uses the finite vacuum guard and requires no bound on the size of the
ordinary vacuum logarithm. Each of the two source labels occurs once. -/
theorem Packet7C3MarkedWeight.mixedLog_eq_tsum_of_summable {A : Type*}
    [CommRing A] [Algebra ℂ A] [Algebra ℚ A] [IsScalarTower ℚ ℂ A]
    {m : ℕ}
    (F : A →+* Alg m) (Z : MvPowerSeries (Option (Fin 2)) A) (hZ : Z.constantCoeff = 1)
    (W : Packet7C3MarkedWeight m) (hW : scalarPart W.ordinary ≠ 0) :
    let read (U : MvPowerSeries (Option (Fin 2)) A) :=
      PowerSeries.map F (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) A) := pderiv (some i) U
    let S := referenceUV_formalSourceLog Z
    let Z₀ := read Z
    let Z₁ := read (D 0 Z)
    let Z₂ := read (D 1 Z)
    let Z₁₂ := read (D 0 (D 1 Z))
    let S₁ := read (D 0 S)
    let S₂ := read (D 1 S)
    let S₁₂ := read (D 0 (D 1 S))
    (∀ P ∈ ({Z₀, S₁, S₂, S₁₂} : Set (PowerSeries (Alg m))),
      Summable fun r => ‖PowerSeries.coeff r P‖) →
    (∑' r, PowerSeries.coeff r Z₀) = W.ordinary →
    (∑' r, PowerSeries.coeff r Z₁) = W.left →
    (∑' r, PowerSeries.coeff r Z₂) = W.right →
    (∑' r, PowerSeries.coeff r Z₁₂) = W.mixed →
    HasSum (fun r => PowerSeries.coeff r S₁₂) W.mixedLog := by
  intro read D S Z₀ Z₁ Z₂ Z₁₂ S₁ S₂ S₁₂ hsum hW₀ hW₁ hW₂ hW₁₂
  obtain ⟨z, hz⟩ := (isUnit_iff_constantCoeff.mpr (hZ ▸ isUnit_one) : IsUnit Z)
  have h0 (i : Fin 2) : read (D i Z) = Z₀ * read (D i S) := by
    have ha := referenceUV_sourceDerivative_killCompl_eq_logProduct
      (⟨fun _ : Unit => none, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Option (Fin 2))
      z (hz ▸ hZ) (some i)
    have hb : referenceUV_couplingRestriction (D i Z) =
        referenceUV_couplingRestriction Z * referenceUV_couplingRestriction (D i S) := by
      simpa only [hz, referenceUV_couplingRestriction, D, S] using ha
    exact (congrArg (PowerSeries.map F) hb).trans (map_mul _ _ _)
  have h12 : Z₁₂ = Z₀ * (S₁₂ + S₁ * S₂) := by
    have ha := referenceUV_couplingRestriction_twoSourceProduct Z hZ 0 1
    have hb := congrArg (PowerSeries.map F) ha
    simpa only [map_mul, map_add, referenceUV_restrictedSourceDerivative,
      S, D, read, Z₀, Z₁₂, S₁, S₂, S₁₂] using hb
  let eval (P : PowerSeries (Alg m)) := ∑' r, PowerSeries.coeff r P
  have hn₀ := hsum Z₀ (by simp)
  have hn₁ := hsum S₁ (by simp)
  have hn₂ := hsum S₂ (by simp)
  have hn₁₂ := hsum S₁₂ (by simp)
  have hprod := tsum_coeff_mul_of_norm_summable S₁ S₂ hn₁ hn₂
  have hnAdd : Summable (fun r => ‖PowerSeries.coeff r (S₁₂ + S₁ * S₂)‖) := by
    simp only [map_add]
    exact (hn₁₂.add hprod.1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
  have hEvalMul (P Q : PowerSeries (Alg m))
      (hP : Summable fun r => ‖PowerSeries.coeff r P‖)
      (hQ : Summable fun r => ‖PowerSeries.coeff r Q‖) :
      eval (P * Q) = eval P * eval Q :=
    (tsum_coeff_mul_of_norm_summable P Q hP hQ).2
  have hsumAdd : eval (S₁₂ + S₁ * S₂) = eval S₁₂ + eval S₁ * eval S₂ := by
    have hadd : eval (S₁₂ + S₁ * S₂) = eval S₁₂ + eval (S₁ * S₂) := by
      change (∑' r, PowerSeries.coeff r (S₁₂ + S₁ * S₂)) =
        (∑' r, PowerSeries.coeff r S₁₂) + ∑' r, PowerSeries.coeff r (S₁ * S₂)
      simp only [map_add]
      exact hn₁₂.of_norm.tsum_add hprod.1.of_norm
    rw [hadd, hEvalMul S₁ S₂ hn₁ hn₂]
  have hL : W.left = W.ordinary * eval S₁ := by
    have h : Z₁ = Z₀ * S₁ := h0 0
    calc
      _ = eval Z₁ := hW₁.symm
      _ = eval (Z₀ * S₁) := congrArg eval h
      _ = _ := (hEvalMul Z₀ S₁ hn₀ hn₁).trans (congrArg (· * eval S₁) hW₀)
  have hR : W.right = W.ordinary * eval S₂ := by
    have h : Z₂ = Z₀ * S₂ := h0 1
    calc
      _ = eval Z₂ := hW₂.symm
      _ = eval (Z₀ * S₂) := congrArg eval h
      _ = _ := (hEvalMul Z₀ S₂ hn₀ hn₂).trans (congrArg (· * eval S₂) hW₀)
  have hM : W.mixed = W.ordinary * (eval S₁₂ + eval S₁ * eval S₂) := by
    calc
      _ = eval Z₁₂ := hW₁₂.symm
      _ = eval (Z₀ * (S₁₂ + S₁ * S₂)) := congrArg eval h12
      _ = eval Z₀ * eval (S₁₂ + S₁ * S₂) := hEvalMul Z₀ _ hn₀ hnAdd
      _ = _ := congrArg₂ (· * ·) hW₀ hsumAdd
  let s := scalarPart W.ordinary
  let I := s⁻¹ • ∑ k ∈ Finset.range (4*m+1), (1 - s⁻¹ • W.ordinary)^k
  have hI : I * W.ordinary = 1 := left_inverse_markedOrdinary W hW
  have hEval : W.mixedLog = eval S₁₂ := by
    change I * W.mixed - (I * W.left) * (I * W.right) = _
    rw [hM, hL, hR]
    simp only [← mul_assoc I W.ordinary, hI, one_mul, add_sub_cancel_right]
  rw [hEval]
  exact hn₁₂.of_norm.hasSum

end TiltedIsing.Impl.Reference
