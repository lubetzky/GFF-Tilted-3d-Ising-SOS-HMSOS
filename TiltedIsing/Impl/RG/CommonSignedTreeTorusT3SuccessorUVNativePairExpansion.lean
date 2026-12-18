-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativePairFold
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativePairImage
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeQuarticCoefficient

import Mathlib.Tactic

/-! # Unary UV image expansion in native order -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private abbrev Img {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    {F : UVQuotientCutoff T E} {n d : ℕ} {k : ↥F.orders} (h : UVNativeWordHistory F k n)
    (images : Fin (2*d) → Finset Γ[T]) :=
  Fin (physicalT3OuterEmittedDegree h.val) → UVOutgoingImageAddress (T := T) images
private noncomputable def keepImg {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (F : UVQuotientCutoff T E) {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {images : Fin (2*d) → Finset Γ[T]} (W : UVJointImageWindow E images) (v : QuotientWord T)
    (k : ↥F.orders) (h : UVNativeWordHistory F k v.1) : Finset (Img h images) :=
  (W k.val h.val v).filter (fun z => ∀ i, (out (z i).1).2 = decide (((uvEmittingLabel h.val) i).2 = 0))

private theorem distributeImageRows {A : Type*} [Fintype A] {H : A → Type*} [∀ a, Fintype (H a)]
    {I : ∀ a, H a → Type*} (W : ∀ a h, Finset (I a h))
    (B : ∀ a, H a → ℂ) (S L rhs : ∀ a h, I a h → ℂ) (n w : ℂ)
    (h : ∀ a b i, n * (w * (B a b * (S a b i * L a b i))) = rhs a b i) :
    n * (w * (∑ a, ∑ b, B a b * ∑ i ∈ W a b, S a b i * L a b i)) =
      ∑ a, ∑ b, ∑ i ∈ W a b, rhs a b i := by
  simp only [Finset.mul_sum, h]
/-- At a unary upper vertex and fixed surviving word, distribute its signed
weight over the native UV histories and image tuples. Each tuple is read
in upper Wick order for the contracted pair and in the upper permutation
order for the surviving legs. The original image window is evaluated at
the exact child word, before any regrouping of internal sites. -/
private theorem UVQuotientCutoff.nativeImageCoefficient_mul_unaryVertex_staged
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (W : UVJointImageWindow E images)
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (ha : (a.words 0).length = 4)
    (R : Finset (Fin (1 + 1) → JetLeg × Q[T]))
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (α : Fin 2 → JetLeg) (x : Fin 2 → Q[T])
    (p : PhysicalT3ProductionVertex a [] (physicalT3QuotientWindow Γ[T] R)) :
    let p' := physicalT3QuotientProductionEquiv Γ[T] a [] R p
    let z := p'.2.2.1.val
    let v := physicalT3CutoffVertexEquiv a [] (physicalT3QuotientWindow Γ[T] R)
      α (fun i => (x i).out) p
    let child : QuotientWord T := ⟨_, physicalT3QuotientLeg Γ[T] ∘ v.children 0⟩
    let weight := physicalT3CutoffVertexFactor ([] : SourceWord) p.1 p.2.1 *
      jetKernelOneStepDatumNormalization a *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z)
        p.2.2.2.1.val p.2.2.2.2.val

    let hist (k : ↥F.orders) := UVNativeWordHistory F k (a.words 0).length
    let bb (k : ↥F.orders) (h : hist k) := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
      (Fin.elim0 : Fin 0 → E) h.val Fin.elim0
    let recv₀ (k : ↥F.orders) (h : hist k) (b : Img h images)
        (i : Fin (physicalT3OuterEmittedDegree h.val)) (u : JetLeg × Q[T]) :=
      physicalT3UVReceivingCoefficient G S O 0 (uvEmittingLabel h.val i).2 (out (b i).1).1 u.1.1 u.2
    let ln (k : ↥F.orders) (h : hist k) (b : Img h images) (i : Fin (physicalT3OuterEmittedDegree h.val)) :=
      let l := uvEmittingLabel h.val i
      physicalT3OuterSiteLine cut G.twist r l.2 (o (rgBerezinCoordinateIndex T l.1))
        (o (out (b i).1).1) (b i).2.val
    let rhs (k : ↥F.orders) (h : hist k) (b : Img h images) :=
      let e := (finCongr h.property.2.2).trans (unaryUVChildSlots a ha)
      let rc (t : Fin 4) := recv₀ k h b (e.symm t)
      ((((Equiv.Perm.sign p.2.1 : ℂ) * a.wickSign) / (Nat.factorial 2 : ℂ)) *
        bb k h * ((rc 0 (z 0) * g (z 0) (z 1)) * rc 1 (z 1)) *
          (rc 2 (α (p.2.1 0), x (p.2.1 0)) * rc 3 (α (p.2.1 1), x (p.2.1 1)))) *
            (∏ i, ln k h b i)
    (Nat.factorial 2 : ℂ)⁻¹ * (weight * F.nativeImageCoefficient D β ξ hT G S O cut r out o C W child) =
      ∑ k : ↥F.orders, ∑ h : hist k, ∑ b ∈ keepImg F out W child k h, rhs k h b := by
  intro p' z v child weight hist bb recv₀ ln rhs
  let K (k : ↥F.orders) (h : hist k) (b : Img h images) :=
    ∏ i, recv₀ k h b i (child.2 ((finCongr h.property.2.2) i))
  let n : ℂ := (Nat.factorial 2 : ℂ)⁻¹
  let B (k : ↥F.orders) (h : hist k) := (child.1.factorial : ℂ) * bb k h
  let L (k : ↥F.orders) (h : hist k) (b : Img h images) := ∏ i, ln k h b i
  have hp (k : ↥F.orders) (h : hist k) (b : Img h images) :
      n * (weight * (B k h * (K k h b * L k h b))) = rhs k h b := by
    change (Nat.factorial 2 : ℂ)⁻¹ * (weight * (((child.1.factorial : ℂ) * bb k h) * (K k h b * L k h b))) = _

    have hfac : (child.1.factorial : ℂ) = (Nat.factorial 4 : ℂ) :=
      congrArg (fun n : ℕ => (n.factorial : ℂ)) ha
    rw [hfac, ← mul_assoc ((Nat.factorial 4 : ℂ) * bb k h)]
    exact physicalT3_unaryQuotientVertex_eq_imagePair a ha R g α x p (finCongr h.property.2.2)
      (recv₀ k h b) (ln k h b) (bb k h)
  have hn : F.nativeImageCoefficient D β ξ hT G S O cut r out o C W child =
      ∑ k : ↥F.orders, ∑ h : hist k, B k h *
        ∑ b ∈ keepImg F out W child k h, K k h b * L k h b := by rfl
  exact (congrArg (fun c : ℂ => n * (weight * c)) hn).trans
    (distributeImageRows (keepImg F out W child) B K L rhs n weight hp)
theorem UVQuotientCutoff.nativeImageCoefficient_mul_unaryVertex_eq_pairRows
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (W : UVJointImageWindow E images)
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (ha : (a.words 0).length = 4)
    (R : Finset (Fin (1 + 1) → JetLeg × Q[T]))
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (α : Fin 2 → JetLeg) (x : Fin 2 → Q[T])
    (p : PhysicalT3ProductionVertex a [] (physicalT3QuotientWindow Γ[T] R)) :
    let p' := physicalT3QuotientProductionEquiv Γ[T] a [] R p
    let z := p'.2.2.1.val
    let v := physicalT3CutoffVertexEquiv a [] (physicalT3QuotientWindow Γ[T] R)
      α (fun i => (x i).out) p
    let child : QuotientWord T := ⟨_, physicalT3QuotientLeg Γ[T] ∘ v.children 0⟩
    let weight := physicalT3CutoffVertexFactor ([] : SourceWord) p.1 p.2.1 *
      jetKernelOneStepDatumNormalization a *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z)
        p.2.2.2.1.val p.2.2.2.2.val
    (Nat.factorial 2 : ℂ)⁻¹ *
      (weight * F.nativeImageCoefficient D β ξ hT G S O cut r out o C W child) =
      ∑ k : ↥F.orders, ∑ h : UVNativeWordHistory F k child.1,
        let l := uvEmittingLabel h.val
        let e := (finCongr h.property.2.2).trans (unaryUVChildSlots a ha)
        let B := physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
          (Fin.elim0 : Fin 0 → E) h.val Fin.elim0
        ∑ b ∈ (W k.val h.val child).filter
            (fun b => ∀ i, (out (b i).1).2 = decide ((l i).2 = 0)),
          let recv (t : Fin (1 + 1 + 2)) (u : JetLeg × Q[T]) :=
            let i := e.symm t
            physicalT3UVReceivingCoefficient G S O 0 (l i).2 (out (b i).1).1 u.1.1 u.2
          let line := ∏ i, physicalT3OuterSiteLine cut G.twist r (l i).2
            (o (rgBerezinCoordinateIndex T (l i).1)) (o (out (b i).1).1) (b i).2.val
          ((((Equiv.Perm.sign p.2.1 : ℂ) * a.wickSign) / (Nat.factorial 2 : ℂ)) *
            B * ((recv 0 (z 0) * g (z 0) (z 1)) * recv 1 (z 1)) *
              (recv 2 (α (p.2.1 0), x (p.2.1 0)) * recv 3 (α (p.2.1 1), x (p.2.1 1)))) *
            line := by

  exact F.nativeImageCoefficient_mul_unaryVertex_staged D β ξ hT G S O cut r out o C W a ha R g α x p

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
