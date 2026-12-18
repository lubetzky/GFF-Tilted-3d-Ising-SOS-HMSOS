-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellArityBound
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellArity
import TiltedIsing.Impl.RG.ReferenceUVTorusBlockAllocation
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellArity
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedShell

/-! # Occupied-family summation of the C.3 shell at fixed arity -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The pinned signed contribution of exactly `b` occupied upper blocks. -/
@[expose] noncomputable def nativeUVC3TopShellArityCoefficient
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M : ℕ) (h k : ℤ) (b : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ∑ S ∈ (referenceUV_incomingFamilies (r := r) (q := q)).attach.filter (fun S => S.val.card = b),
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (nativeUVC3TopShellBlockContraction L hL top M (M+1) h k v S.val
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)) χ u α)

/-- Grouping by arity preserves the signed pinned coefficient of the
lower band and all of its coupling and source labels. -/
theorem nativeUVC3TopCoefficient_eq_sum_shellArity
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hh : 1 ≤ h) (hM : h ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    nativeUVC3TopCoefficient L width hL hw top (h-1) M r χ α j =
      ∑ b ∈ Finset.range (r+q+1), nativeUVC3TopShellArityCoefficient (r := r)
        L hL top M ((h-1 : ℕ) : ℤ) h b (nativeUVTorusPotential L width hL hw) χ u α j := by
  classical
  rw [nativeUVC3TopCoefficient_eq_pinnedShellContraction L hL width hw hL₁ top M h hh hM χ u j α]
  let A := referenceUV_incomingFamilies (r := r) (q := q)
  let F (S : A) := ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
    (nativeUVC3TopShellBlockContraction L hL top M (M+1) (h-1 : ℕ) h
      (nativeUVTorusPotential L width hL hw) S.val
      (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)) χ u α)
  have hA (S : A) (_ : S ∈ A.attach) : S.val.card ∈ Finset.range (r+q+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (incomingFamily_card_le S))
  calc
    _ = ∑ S ∈ A.attach, F S := by
      unfold nativeUVC3TopConnectedShellContraction
      simp only [map_sum, Finset.smul_sum]
      rfl
    _ = ∑ b ∈ Finset.range (r+q+1), ∑ S ∈ A.attach.filter (fun S => S.val.card = b), F S :=
      (Finset.sum_fiberwise_of_maps_to hA F).symm
    _ = _ := rfl

/-- The labelled allocation count pays for every compatible occupied
family with the same arity. The resulting product uses independent
incoming coupling and source orders and the actual C.3 upper band. -/
theorem nativeUVC3TopShellArity_steinerNorm_le
    {r q d b : ℕ} (hb : 2 ≤ b)
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (j : ∀ u : U, Fin u.val.card ⊕ Fin q)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ) :
    let Γ : ℝ := 1000 * (2 : ℝ)^h
    let R := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    let B := 2*(r+q)
    (b.factorial : ℝ≥0∞) *
      (∑ u : U, ENNReal.ofReal (a^u.val.card) *
        ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (nativeUVC3TopShellArityCoefficient (r := r) L hL top M ((h : ℤ)-1) h b
              (nativeUVTorusPotential L width hL hw) χ u.val α (j u)).variation) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1)) *
        (∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1),
          ∏ i, nativeUVC3TopSteinerInputMass L width hL hw top M h δ A (e i) (s i) (f i).val) := by
  classical
  intro Γ R Q B
  let Z := referenceUV_incomingFamilies (r := r) (q := q)
  let P := Z.attach.filter (fun S => S.val.card = b)
  let c := ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1))
  let mass (r q : ℕ) (f : Fin (2*B+1)) := nativeUVC3TopSteinerInputMass L width hL hw top M h δ A r q f.val
  let v := nativeUVTorusPotential L width hL hw
  let layout (S : Z) := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
  let W (S : Z) :=
    ENNReal.ofReal ((∏ i : S.val, (((layout S).couplingOrder i).factorial : ℝ) *
      (((layout S).sourceOrder i).factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ))) *
      ∏ i : S.val, mass ((layout S).couplingOrder i) ((layout S).sourceOrder i) i.val.2
  let H (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u)
      (nativeUVC3TopShellBlockContraction L hL top M (M+1) ((h : ℤ)-1) h v S.val
        (layout S) χ u.val α)
  let N (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(H S u χ α).variation
  have hsum (S : Z) (hS : S ∈ P) :
      (∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α, N S u χ α) ≤ c * W S := by
    have hs : S.val.card = b := (Finset.mem_filter.mp hS).2
    have hp := nativeUVC3TopShellBlock_summedDegrees_le L hL hL₁ width hw v hv rfl
      top M h hM S.val (hs ▸ hb) (layout S) U hU j δ μ a A hδ hμ ha hreserve hη
    dsimp only at hp
    rwa [hs] at hp
  have halloc : (b.factorial : ℝ≥0∞) * (∑ S ∈ P, W S) ≤
      ∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1), ∏ i, mass (e i) (s i) (f i) := by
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
    exact referenceUV_torusBlockAllocations_le b mass
  change (b.factorial : ℝ≥0∞) *
    (∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α,
      ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(∑ S ∈ P, H S u χ α).variation) ≤ _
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
