-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativePairExpansion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3GroupedOrdinaryPrimitiveReceiving
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler

import Mathlib.Tactic

/-! # The native unary UV receiving row and its signed split -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

theorem physicalT3_quadraticReceivingWeight_mul_eq_f54_of_lift
    {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (ζ : ℂ) (u₀ : Fin F.degree → JetLeg × Q[T]) (y₀ : Fin F.degree → Q[T])
    (r r' : ℂ) (he : r = r')
    (hd : F.degree = 2)
    (hb : (∑ i : Fin 2, (u₀ (Fin.cast hd.symm i)).1.2.order) < 2)
    (root z : Pt)
    (hroot : (root : Q[T]) = (u₀ (Fin.cast hd.symm 0)).2)
    (hz : (z : Q[T]) = (u₀ (Fin.cast hd.symm 1)).2 -
      (u₀ (Fin.cast hd.symm 0)).2) (W : Finset Pt) :
    let u i := u₀ (Fin.cast hd.symm i)
    let y i := y₀ (Fin.cast hd.symm i)
    let α i := (u i).1.1
    let b i := (u i).1.2
    let X (i : Fin 2) := (![0, z] : Fin 2 → Pt) i + root
    let τ := G.flavorTwist (physicalNativeShellChart A)
    F.receivingWeight G A k ζ u₀ y₀ ⟨_, physicalT3PreparedReceivingWord u₀ y₀⟩ * r =
      ((∏ i, absoluteSitePhase τ (α i) (X i))⁻¹ * r') *
        (physicalT3OrdinaryQuadraticLocalTest G A k ζ α b root z y +
          (∑ m : JetMultiIndex, ∑ t ∈ W,
            physicalT3OrdinaryQuadraticReceivingSample G A k ζ α b hb root z y m t) +
          ∑ m : JetMultiIndex, ∑' t : {v : Pt // v ∉ W},
            physicalT3OrdinaryQuadraticReceivingSample G A k ζ α b hb root z y m t.val) := by
  intro u y α b X τ
  have hX (i : Fin 2) : (QuotientAddGroup.mk (X i) : Q[T]) = (u i).2 := by
    fin_cases i
    · change QuotientAddGroup.mk ((0 : Pt) + root) = (u 0).2
      simpa only [zero_add] using hroot
    · change QuotientAddGroup.mk (z + root) = (u 1).2
      rw [QuotientAddGroup.mk_add, hz, hroot, sub_add_cancel]
  let phase := ∏ i, absoluteSitePhase τ (α i) (X i)
  have hphase : phase ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    unfold absoluteSitePhase
    split_ifs
    · exact inv_ne_zero (AddChar.val_isUnit _ _).ne_zero
    · exact (AddChar.val_isUnit _ _).ne_zero
  have hfactor : physicalT3OrdinaryQuadraticProbe G A k ζ α root y b z =
      phase * ∏ i, physicalT3PreparedSiteSlot G A k ζ (u i) (y i) := by
    change phase * (∏ i, physicalT3PreparedSiteSlot G A k ζ
      ((α i, b i), QuotientAddGroup.mk (X i)) (y i)) = _
    apply congrArg (phase * ·)
    apply Finset.prod_congr rfl
    intro i _
    simp only [hX, α, b, Prod.mk.eta]
  rw [← physicalT3_ordinaryQuadraticPrimitive_receiving_eq_local_add_sample G A k ζ α b hb root z y W,
    hfactor]
  rw [he]
  unfold QuotientProductionCutoff.receivingWeight
  rw [ite_eq_left rfl]
  change (∏ j, physicalT3PreparedSiteSlot G A k ζ (u₀ j) (y₀ j)) * r' =
    (phase⁻¹ * r') * (phase * ∏ i, physicalT3PreparedSiteSlot G A k ζ (u i) (y i))
  rw [show (∏ i, physicalT3PreparedSiteSlot G A k ζ (u i) (y i)) =
    ∏ j, physicalT3PreparedSiteSlot G A k ζ (u₀ j) (y₀ j) from
    Equiv.prod_comp (finCongr hd.symm) (fun j =>
      physicalT3PreparedSiteSlot G A k ζ (u₀ j) (y₀ j))]
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hphase, one_mul, mul_comm]

theorem UVQuotientCutoff.nativeImageCoefficient_mul_unaryReceivingWeight_eq_f54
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
    (p : PhysicalT3ProductionVertex a [] (physicalT3QuotientWindow Γ[T] R))
    (P : QuotientProductionCutoff T) (hd : P.degree = 2) (ζ : ℂ)
    (y₀ : Fin P.degree → Q[T]) (hb : (∑ i, (α i).2.order) < 2)
    (root sep : Pt) (hroot : (root : Q[T]) = x 0)
    (hsep : (sep : Q[T]) = x 1 - x 0) (Ws : Finset Pt) :
    let p' := physicalT3QuotientProductionEquiv Γ[T] a [] R p
    let z := p'.2.2.1.val
    let v := physicalT3CutoffVertexEquiv a [] (physicalT3QuotientWindow Γ[T] R)
      α (fun i => (x i).out) p
    let child : QuotientWord T := ⟨_, physicalT3QuotientLeg Γ[T] ∘ v.children 0⟩
    let weight := physicalT3CutoffVertexFactor ([] : SourceWord) p.1 p.2.1 *
      jetKernelOneStepDatumNormalization a *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z)
        p.2.2.2.1.val p.2.2.2.2.val
    let raw := (Nat.factorial 2 : ℂ)⁻¹ *
      (weight * F.nativeImageCoefficient D β ξ hT G S O cut r out o C W child)
    let grouped := ∑ k : ↥F.orders, ∑ h : UVNativeWordHistory F k child.1,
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
            line
    let A := movingNativeChart O
    let u (i : Fin P.degree) := (α (Fin.cast hd i), x (Fin.cast hd i))
    let y (i : Fin 2) := y₀ (Fin.cast hd.symm i)
    let X (i : Fin 2) := (![0,sep] : Fin 2 → Pt) i + root
    let τ := G.flavorTwist (physicalNativeShellChart A)
    let phase := ∏ i, absoluteSitePhase τ (α i).1 (X i)
    let j i := (α i).2
    let label i := (α i).1
    let sample := physicalT3OrdinaryQuadraticReceivingSample G A 1 ζ label j hb root sep y
    P.receivingWeight G A 1 ζ u y₀ ⟨_,physicalT3PreparedReceivingWord u y₀⟩ * raw =
      (phase⁻¹ * grouped) * (physicalT3OrdinaryQuadraticLocalTest G A 1 ζ label j root sep y +
        (∑ m, ∑ t ∈ Ws, sample m t) + ∑ m, ∑' t : {t : Pt // t ∉ Ws}, sample m t.val) := by
  intro p' z v child weight raw grouped A u y X τ phase j label sample
  have he : raw = grouped :=
    F.nativeImageCoefficient_mul_unaryVertex_eq_pairRows D β ξ hT G S O cut r out o C W a ha R g α x p
  have hh := physicalT3_quadraticReceivingWeight_mul_eq_f54_of_lift P G A 1 ζ u y₀ raw grouped he hd
    (by simpa only [u, Fin.cast_cast, Fin.cast_refl, id_eq] using hb) root sep
    (by simpa only [u, Fin.cast_cast, Fin.cast_refl, id_eq] using hroot)
    (by simpa only [u, Fin.cast_cast, Fin.cast_refl, id_eq] using hsep) Ws
  simpa only [u, y, X, τ, phase, j, label, sample, Fin.cast_cast, Fin.cast_refl, id_eq,
    Function.comp_apply] using hh

theorem physicalT3_pinnedUVInternalPair_receivingWeight_eq_f54
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p)
    (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x)
    (b w : Fin 2) (F : QuotientProductionCutoff T) (hd : F.degree = 2)
    (σ : Equiv.Perm (Fin 2)) (ζ : ℂ) (y₀ : Fin F.degree → Q[T]) (sampleWindow : Finset Pt)
    (root z : Pt)
    {I : Type*} (images : Finset I) (out : I → Fin 4 → X[T])
    (amplitude : I → ℂ) (W : Fin 2 → Fin 2 → Finset (Q[T] × Q[T]))
    (keep : I → Fin 2 → Fin 2 → Q[T] × Q[T] → Prop) :
    let X (i : Fin 2) := (![0,z] : Fin 2 → Pt) i + root
    let q : Q[T] × Q[T] := (↑(X (σ.symm 0)), ↑(X (σ.symm 1)))
    let α (i : Fin 2) := (![jetBlackLabel b, jetWhiteLabel w] : Fin 2 → Fin 4) (σ i)
    let j (_ : Fin 2) := JetMultiIndex.zero
    let hj : (∑ i, (j i).order) < 2 := by simp [j, JetMultiIndex.order, JetMultiIndex.zero]
    let l (i : Fin 2) : JetLeg × Q[T] := ((α i, j i), ↑(X i))
    let u₀ := l ∘ Fin.cast hd
    let y (i : Fin 2) := y₀ (Fin.cast hd.symm i)
    let A := movingNativeChart O
    let τ := G.flavorTwist (physicalNativeShellChart A)
    let phase := ∏ i, absoluteSitePhase τ (α i) (X i)
    let sample := physicalT3OrdinaryQuadraticReceivingSample G A 1 ζ α j hj root z y
    let c : Fin 4 → Fin 2 := ![1,0,1,0]
    let recv i (l : Fin 4) := physicalT3UVReceivingCoefficient G S O 0 (c l) (out i l)
    let g (a d : Fin 2) (t : Q[T] × Q[T]) := quotientShellPairing G (movingNativeChart O) V 0
      ((jetBlackLabel a, JetMultiIndex.zero), t.1)
      ((jetWhiteLabel d, JetMultiIndex.zero), t.2)
    let raw := (∑ a : Fin 2, ∑ d : Fin 2, ∑ t ∈ W a d, ∑ i ∈ images.filter (fun i => keep i a d t),
      amplitude i * ((∏ l, recv i l (![jetBlackLabel b, jetWhiteLabel w, jetBlackLabel a,
        jetWhiteLabel d] l) (![q.1,q.2,t.1,t.2] l)) * g a d t))
    let grouped := ∑ i ∈ images, amplitude i *
        ((recv i 0 (jetBlackLabel b) q.1 * recv i 1 (jetWhiteLabel w) q.2) *
          physicalT3PinnedUVInternalPair G S O V (torusFirstStepModeCoordinates (o (out i 2)))
            (torusFirstStepModeCoordinates (o (out i 3)))
            (fun a d => (W a d).filter (fun t => keep i a d t)))
    phase * (F.receivingWeight G A 1 ζ u₀ y₀ ⟨_, physicalT3PreparedReceivingWord u₀ y₀⟩ * raw) =
      grouped * (physicalT3OrdinaryQuadraticLocalTest G A 1 ζ α j root z y +
        (∑ m, ∑ t ∈ sampleWindow, sample m t) +
        ∑ m, ∑' t : {t : Pt // t ∉ sampleWindow}, sample m t.val) := by
  intro X q α j hj l u₀ y A τ phase sample c recv g raw grouped
  have h := uvJointOutgoing_sum_internal_imageFibres_eq_pinnedPair
    G S O V o ho q b w images out amplitude W keep
  have slots := (finCongr hd.symm).prod_comp
    (fun i => physicalT3PreparedSiteSlot G A 1 ζ (u₀ i) (y₀ i))
  change raw = grouped at h
  rw [h, ← physicalT3_ordinaryQuadraticPrimitive_receiving_eq_local_add_sample G A 1 ζ α j hj root z y sampleWindow]
  simp only [QuotientProductionCutoff.receivingWeight, ite_true, ← slots]
  change phase * ((∏ i, physicalT3PreparedSiteSlot G A 1 ζ (l i) (y i)) * grouped) =
    grouped * (phase * ∏ i, physicalT3PreparedSiteSlot G A 1 ζ (l i) (y i))
  rw [mul_comm grouped, mul_assoc]

theorem QuotientProductionCutoff.sum_receivingWeight_eq_wordFibre {T : RGTorusShape} (F : QuotientProductionCutoff T)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (ζ : ℂ) (u v : Fin F.degree → JetLeg × Q[T])
    (Y : Finset (Fin F.degree → Q[T])) (r : (Fin F.degree → Q[T]) → ℂ) :
    let y := Prod.snd ∘ v
    (∑ t ∈ Y, F.receivingWeight G A k ζ u t ⟨_,v⟩ * r t) =
      if y ∈ Y then F.receivingWeight G A k ζ u y ⟨_,v⟩ * r y else 0 := by
  intro y
  have hz (t) (hne : t ≠ y) : F.receivingWeight G A k ζ u t ⟨_,v⟩ * r t = 0 := by
    have hn : (⟨_, physicalT3PreparedReceivingWord u t⟩ : QuotientWord T) ≠ ⟨_,v⟩ := by
      intro h
      exact hne (congrArg (fun f => Prod.snd ∘ f) (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
    rw [QuotientProductionCutoff.receivingWeight, ite_eq_right hn, zero_mul]
  by_cases hy : y ∈ Y
  · rw [ite_eq_left hy, Finset.sum_eq_single_of_mem y hy (fun t _ h => hz t h)]
  · rw [ite_eq_right hy]
    exact Finset.sum_eq_zero fun t ht => hz t (fun e => hy (e ▸ ht))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
