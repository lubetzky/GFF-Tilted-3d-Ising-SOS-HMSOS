-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellDegrees
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellAritySum
import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import TiltedIsing.Impl.RG.ReferenceUVTorusBlockAllocation

/-! # Summation of signed native shell input differences -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The signed native shell on pinned inputs, grouped by occupied arity. -/
@[expose] noncomputable def nativeUVC3PinnedInputShellArity
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (lo hi : ℤ) (b : ℕ) (K : NativeUVC3PinnedCoefficients)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ :=
  ∑ S ∈ (referenceUV_incomingFamilies (r := r) (q := q)).attach.filter (fun S => S.val.card = b),
    let layout := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
    let ι := (Fintype.equivFin S.val).symm
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j
      (nativeUVC3PinnedInputShellBlock L hL (M+1) lo hi S.val layout u α
        (fun β i => K (layout.couplingOrder (ι i)) (layout.sourceOrder (ι i)) (ι i).val.2.val
          (χ ∘ layout.sourceLabels (ι i)) (β i)))

set_option backward.isDefEq.respectTransparency false in
/-- At fixed orders and arity the degree-summed difference is bounded by
the marked allocation with a single child difference. -/
private theorem pinnedInputShellArity_steinerNorm_le
    {r q d b : ℕ} (hb : 2 ≤ b)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L) (M h : ℕ) (hM : h ≤ M)
    (K J : NativeUVC3PinnedCoefficients)
    (hK : ∀ r q f χ β, IsFiniteMeasure (K r q f χ β).variation)
    (hJ : ∀ r q f χ β, IsFiniteMeasure (J r q f χ β).variation)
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
    let mass r q f := nativeUVC3PinnedInputMass L δ A K r q f +
      nativeUVC3PinnedInputMass L δ A J r q f
    let diff := nativeUVC3PinnedInputMass L δ A (fun r q f χ β => K r q f χ β - J r q f χ β)
    (b.factorial : ℝ≥0∞) *
      (∑ u : U, ENNReal.ofReal (a^u.val.card) *
        ∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h b K χ u.val α (j u) -
             nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h b J χ u.val α (j u)).variation) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)) *
        (∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1),
          referenceUV_markedAllocationProduct (fun i => mass (e i) (s i) (f i).val)
            (fun i => diff (e i) (s i) (f i).val)) := by
  classical
  intro Γ R Q B mass diff
  let Z := referenceUV_incomingFamilies (r := r) (q := q)
  let P := Z.attach.filter (fun S => S.val.card = b)
  let c := ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1))
  let layout (S : Z) := referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S)
  let W (S : Z) :=
    ENNReal.ofReal ((∏ i : S.val, (((layout S).couplingOrder i).factorial : ℝ) *
      (((layout S).sourceOrder i).factorial : ℝ)) / ((r.factorial : ℝ)*(q.factorial : ℝ))) *
      referenceUV_markedAllocationProduct
        (fun i : S.val => mass ((layout S).couplingOrder i) ((layout S).sourceOrder i) i.val.2.val)
        (fun i : S.val => diff ((layout S).couplingOrder i) ((layout S).sourceOrder i) i.val.2.val)
  let B' (V : NativeUVC3PinnedCoefficients) (S : Z) (u : U)
      (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    let ι := (Fintype.equivFin S.val).symm
    nativeUVC3PinnedInputShellBlock L hL (M+1) ((h : ℤ)-1) h S.val
      (layout S) u.val α
      (fun β i => V ((layout S).couplingOrder (ι i)) ((layout S).sourceOrder (ι i)) (ι i).val.2.val
        (χ ∘ (layout S).sourceLabels (ι i)) (β i))
  let H (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L (j u)
      (B' K S u χ α - B' J S u χ α)
  let N (S : Z) (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :=
    ∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(H S u χ α).variation
  have hsum (S : Z) (hS : S ∈ P) :
      (∑ u : U, ENNReal.ofReal (a^u.val.card) * ∑ χ, ∑ α, N S u χ α) ≤ c * W S := by
    have hs : S.val.card = b := (Finset.mem_filter.mp hS).2
    have hp := nativeUVC3PinnedInputShellBlock_summedDegrees_le L hL hL₁ M h hM
      K J hK hJ S.val (hs ▸ hb) (layout S) U hU j δ μ a A hδ hμ ha hreserve hη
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
  have hEq (u : U) (χ : Fin q → Bool) (α : Fin u.val.card → Bool × Bool) :
      nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h b K χ u.val α (j u) -
        nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h b J χ u.val α (j u) =
        ∑ S ∈ P, H S u χ α := by
    unfold nativeUVC3PinnedInputShellArity
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [← smul_sub, ← map_sub]
    rfl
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

/-- At every nonlinear arity the native input difference contributes one
signed incoming mass and an absolute mass for each of the remaining children. -/
theorem nativeUVC3PinnedInputShellArity_summedNorm_le
    (b : ℕ) (hb : 2 ≤ b) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M) (K J : NativeUVC3PinnedCoefficients)
    (hK : ∀ r q f χ β, IsFiniteMeasure (K r q f χ β).variation)
    (hJ : ∀ r q f χ β, IsFiniteMeasure (J r q f χ β).variation)
    (δ μ a A : ℝ) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A)
    (hμbound : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ ENNReal.ofReal μ)
    (γ ζ : ℝ≥0∞) (d : ℕ → ℕ → ℕ)
    (U : ∀ r q, Finset (Finset (Fin (2*d r q))))
    (hU : ∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ)
      (↑(U r q) : Set (Finset (Fin (2*d r q)))))
    (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q) :
    let Γ := 1000 * (2 : ℝ)^h
    let V (r q : ℕ) :=
      ∑ u : U r q, ENNReal.ofReal (a^u.val.card) *
        (∑ χ : Fin q → Bool, ∑ α : Fin u.val.card → Bool × Bool,
          ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂
            (nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h b K χ u.val α (j r q u) -
             nativeUVC3PinnedInputShellArity (r := r) L hL M ((h : ℤ)-1) h b J χ u.val α (j r q u)).variation)
    let W r q f := nativeUVC3PinnedInputMass L δ A K r q f + nativeUVC3PinnedInputMass L δ A J r q f
    let D₀ := nativeUVC3PinnedInputMass L δ A (fun r q f χ β => K r q f χ β - J r q f χ β)
    let N := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * W r q f
    let D := ∑' r, ∑' q, ∑' f, γ^r * ζ^q * D₀ r q f
    (b.factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * V r q) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)) * ((b : ℝ≥0∞) * (D * N^(b-1))) := by
  classical
  intro Γ V W D₀ N D
  let R := fun r => (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
  let Q := fun q => (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
  let B := fun r q => 2*(r+q)
  let Γ₁ := ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1))
  let G (r q : ℕ) := ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*B r q+1),
    referenceUV_markedAllocationProduct (fun i => W (e i) (s i) (f i).val)
      (fun i => D₀ (e i) (s i) (f i).val)
  have hi (r q : ℕ) : (b.factorial : ℝ≥0∞) * V r q ≤ Γ₁ * G r q :=
    pinnedInputShellArity_steinerNorm_le hb L hL hL₁ M h hM K J hK hJ
      (U r q) (hU r q) (j r q) δ μ a A hδ hμ ha hreserve hμbound
  calc
    _ = ∑' r, ∑' q, (γ^r * ζ^q) * ((b.factorial : ℝ≥0∞) * V r q) := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ ∑' r, ∑' q, (γ^r * ζ^q) * (Γ₁ * G r q) :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hi r q)
    _ = Γ₁ * ∑' r, ∑' q, γ^r * ζ^q * G r q := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (referenceUV_shellArity_markedOrderSum_le b B γ ζ W D₀)

end TiltedIsing.Impl.Reference
