-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockDifferenceDegrees
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellAritySum
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionAmbient
import TiltedIsing.Impl.RG.ReferenceUVTorusBlockAllocation

/-! # Signed C.3 cutoff differences at fixed nonlinear arity -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The actual signed cutoff difference at a fixed nonlinear arity is
bounded by the ordered allocation with exactly one marked input.
Both shell contractions can use the larger Fourier carrier. -/
theorem nativeUVC3TopShellArityDifference_steinerNorm_le
    {r q d b : ℕ} (hb : 2 ≤ b)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (M M' h : ℕ) (hM : h ≤ M) (hcut : M ≤ M')
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M'+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ) :
    let Γ : ℝ := 1000 * (2 : ℝ)^h
    let R := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    let B := 2*(r+q)
    let mass r q f := nativeUVC3TopSteinerInputMass L width hL hw top' M' h δ A r q f +
      nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f
    let diff := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h δ A
    (b.factorial : ℝ≥0∞) *
      (∑ u : U, ENNReal.ofReal (a^u.val.card) *
        ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (nativeUVC3TopShellArityCoefficient (r := r) L hL top' M' ((h : ℤ)-1) h b
              (nativeUVTorusPotential L width hL hw) χ u.val α (j u) -
             nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h b
              (nativeUVTorusPotential L width hL hw) χ u.val α (j u)).variation) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)) *
        (∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1),
          referenceUV_markedAllocationProduct (fun i => mass (e i) (s i) (f i).val)
            (fun i => diff (e i) (s i) (f i).val)) := by
  classical
  intro Γ R Q B mass diff
  let Z := referenceUV_incomingFamilies (r := r) (q := q)
  let P := Z.attach.filter (fun S => S.val.card = b)
  let c := ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1))
  let v := nativeUVTorusPotential L width hL hw
  let layout (S : Z) := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
  let W (S : Z) :=
    ENNReal.ofReal ((∏ i : S.val, (((layout S).couplingOrder i).factorial : ℝ) *
      (((layout S).sourceOrder i).factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ))) *
      referenceUV_markedAllocationProduct
        (fun i : S.val => mass ((layout S).couplingOrder i) ((layout S).sourceOrder i) i.val.2.val)
        (fun i : S.val => diff ((layout S).couplingOrder i) ((layout S).sourceOrder i) i.val.2.val)
  let H (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u)
      (nativeUVC3TopShellBlockContraction L hL top' M' (M'+1) ((h : ℤ)-1) h v S.val
        (layout S) χ u.val α -
       nativeUVC3TopShellBlockContraction L hL top M (M'+1) ((h : ℤ)-1) h v S.val
        (layout S) χ u.val α)
  let N (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(H S u χ α).variation
  have hsum (S : Z) (hS : S ∈ P) :
      (∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α, N S u χ α) ≤ c * W S := by
    have hs : S.val.card = b := (Finset.mem_filter.mp hS).2
    have hp := nativeUVC3TopShellBlockDifference_summedDegrees_le L hL hL₁ width hw hv
      top top' M M' h (hM.trans hcut) S.val (hs ▸ hb) (layout S) U hU j δ μ a A hδ hμ ha hreserve hη
    dsimp only at hp
    rwa [hs] at hp
  have halloc : (b.factorial : ℝ≥0∞) * (∑ S ∈ P, W S) ≤
      ∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1), referenceUV_markedAllocationProduct
          (fun i => mass (e i) (s i) (f i).val) (fun i => diff (e i) (s i) (f i).val) := by
    let V := {S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B) // referenceUV_fullIncomingFamily S}
    let E : Z ≃ V := (Equiv.refl _).subtypeEquiv (fun S => by
      change S ∈ Z ↔ referenceUV_fullIncomingFamily S
      unfold Z referenceUV_incomingFamilies referenceUV_fullIncomingFamily
      simp)
    have he : (∑ S ∈ P, W S) = ∑ T : V, if T.val.card = b then W (E.symm T) else 0 := by
      unfold P
      rw [Finset.sum_filter, Finset.attach_eq_univ]
      exact Fintype.sum_equiv E _ _ fun S => by
        have hs : (E S).val = S.val := rfl
        rw [hs, E.symm_apply_apply]
    rw [he]
    exact referenceUV_torusMarkedBlockAllocations_le b
      (fun r q (f : Fin (2*B+1)) => mass r q f.val) (fun r q f => diff r q f.val)
  have hhi : (h : ℤ) ≤ ((M+1 : ℕ) : ℤ) := by exact_mod_cast hM.trans (Nat.le_succ M)
  have hlo : (h : ℤ)-1 ≤ ((M+1 : ℕ) : ℤ) := by omega
  have hEq (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
      nativeUVC3TopShellArityCoefficient (r := r) L hL top' M' ((h : ℤ)-1) h b v χ u.val α (j u) -
        nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h b v χ u.val α (j u) =
        ∑ S ∈ P, H S u χ α := by
    unfold nativeUVC3TopShellArityCoefficient
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [topShellBlockContraction_eq_of_ambient L hL top M (M'+1) ((h : ℤ)-1) h
      hlo hhi (Nat.succ_le_succ hcut)]
    simp only [← smul_sub, ← map_sub]
    rfl
  change (b.factorial : ℝ≥0∞) *
    (∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α,
      ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂
        (nativeUVC3TopShellArityCoefficient (r := r) L hL top' M' ((h : ℤ)-1) h b v χ u.val α (j u) -
          nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h b v χ u.val α (j u)).variation) ≤ _
  simp_rw [hEq]
  calc
    _ ≤ (b.factorial : ℝ≥0∞) *
        (∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α, ∑ S ∈ P, N S u χ α) := by
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl ?_)
      exact Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ =>
        referenceUV_weightedVariation_finsetSum_le P (fun S => H S u χ α) _
    _ = (b.factorial : ℝ≥0∞) *
        (∑ S ∈ P, ∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α, N S u χ α) := by
      have he (u : U) : (∑ χ, ∑ α, ∑ S ∈ P, N S u χ α) =
          ∑ S ∈ P, ∑ χ, ∑ α, N S u χ α := by
        calc
          _ = ∑ χ, ∑ S ∈ P, ∑ α, N S u χ α :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      simp_rw [he, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ (b.factorial : ℝ≥0∞) * ∑ S ∈ P, c * W S :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun S hS => hsum S hS)
    _ = c * ((b.factorial : ℝ≥0∞) * ∑ S ∈ P, W S) := by
      rw [← Finset.mul_sum, mul_left_comm]
    _ ≤ _ := mul_le_mul' le_rfl halloc

end TiltedIsing.Impl.Reference
