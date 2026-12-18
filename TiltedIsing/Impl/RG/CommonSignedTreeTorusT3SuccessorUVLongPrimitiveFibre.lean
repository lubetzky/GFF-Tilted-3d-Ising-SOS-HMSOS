-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongReceiving
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVJointReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVModeAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVLocalFibre
import Mathlib.Tactic

/-! # Joint image windows in the original ordered UV atom fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- At the actual joint UV address, sum the admissible mode assignments
at the fixed ordered receiving word. Each outgoing image tuple keeps the
same allocated patch and the raw degree factorial. -/
theorem uvJointPrimitive_sum_modes_eq_siteReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2 * d) → Finset Γ[T]}
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (k : ↥F.orders) (h : PhysicalTorusOuterHistory J[T,E] (k.val + 1) 1)
    (hh : ∀ i, h.1 i ∈ F.inputs) (hdeg : physicalT3OuterEmittedDegree h ≠ 0)
    (α : Fin (physicalT3OuterEmittedDegree h) → Fin 4)
    (x : Fin (physicalT3OuterEmittedDegree h) → Q[T])
    (W : Finset (Fin (physicalT3OuterEmittedDegree h) → UVOutgoingImageAddress images)) :
    let n := physicalT3OuterEmittedDegree h
    let v : QuotientWord T := ⟨n, fun i => ((α i, JetMultiIndex.zero), x i)⟩
    let I := {u : Fin n → Fin (2 * G.modes) // ∀ i, physicalT3AssignedSlotLabel G (u i) = α i}
    let a (u : I) : UVJointPointwiseAddress F G v :=
      ⟨k, ⟨⟨⟨h.withModeAssignment u.val, hh⟩, x⟩, hdeg,
        congrArg (Sigma.mk n) (funext fun i =>
          congrArg (fun l => ((l, JetMultiIndex.zero), x i)) (u.property i))⟩⟩
    (∑ u : I, ∑ b ∈ W,
      uvJointPrimitiveWeight D β ξ hT cut G S O r out o C F [] v
        (a u) (fun i => i.elim0) Fin.elim0 b) =
      ((n.factorial : ℂ) * physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
        (Fin.elim0 : Fin 0 → E) h Fin.elim0) *
        ∑ b ∈ W, ∏ i, physicalT3AssignedSiteReadout G
          (fun l => uvRetainedImageEntry G S O cut r out 0 o (uvEmittingLabel h i) l (b i))
          (α i) (x i)
    := by
  intro n v I a
  let p := uvEmittingLabel h
  let B := (n.factorial : ℂ) * physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
    (Fin.elim0 : Fin 0 → E) h Fin.elim0
  let ok (u : Fin n → Fin (2 * G.modes)) := ∀ i, physicalT3AssignedSlotLabel G (u i) = α i
  let weight (u : Fin n → Fin (2 * G.modes)) :=
    (B * ∏ i, physicalT3AssignedSlotSiteCoefficient G (u i) (x i)) *
      uvJointOutgoingTest G S O cut r out 0 o p u W
  have hrow (u : I) :
      (∑ b ∈ W, uvJointPrimitiveWeight D β ξ hT cut G S O r out o C F [] v
        (a u) (fun i => i.elim0) Fin.elim0 b) = weight u.val := by
    rw [show weight u.val = (B * ∏ i, physicalT3AssignedSlotSiteCoefficient G
        (u.val i) (x i)) * uvJointOutgoingTest G S O cut r out 0 o p u.val W from rfl,
      uvJointOutgoingTest_eq_sum_entries, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change (((n.factorial : ℂ) * ∏ i, physicalT3AssignedSlotSiteCoefficient G (u.val i) (x i)) *
      (uvAllocatedFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
          (h.withModeAssignment (b := G.modes) u.val) Fin.elim0 *
        ∏ i, uvRetainedImageEntry G S O cut r out 0 o (p i) (u.val i) (b i))) = _
    rw [show uvAllocatedFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
        (h.withModeAssignment (b := G.modes) u.val) Fin.elim0 =
        physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C
          (Fin.elim0 : Fin 0 → E) h Fin.elim0 from rfl]
    dsimp only [B]
    ac_rfl
  simp only [hrow]
  have hfilter : (∑ u : I, weight u.val) = ∑ u, if ok u then weight u else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun _ => by simp [ok]) weight).symm
  rw [hfilter]
  exact uvJointOutgoingTest_sum_modes_eq_siteReadout G S O cut r out 0 o p α x W B

/-- Read the only child's slots in Wick occurrence order. The inverse
keeps labelled occurrences distinct even at coincident sites. -/
@[expose] noncomputable def unaryUVChildSlots
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (ha : (a.words 0).length = 4) : Fin (a.words 0).length ≃ Fin (1 + 1 + 2) :=
  by
    have hsurj : Function.Surjective (a.words 0).get := by
      intro t
      have h := a.exists_word_slot t
      rwa [Subsingleton.elim (a.owner t) (0 : Fin 1)] at h
    exact Equiv.ofBijective _ ⟨(Finite.injective_iff_surjective_of_equiv (finCongr ha)).mpr
      hsurj, hsurj⟩

/-- At the native torus vertex the ordered child product separates into
its two internal lines and its two surviving lines. The raw quartic
factorial comes from the UV mode sum, and the upper exterior factor
divides by the output factorial once. The same formula applies at every
internal assignment of a retained window or its complement. -/
theorem physicalT3_unaryQuotientVertex_eq_orderedPair
    {T : RGTorusShape} (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (ha : (a.words 0).length = 4)
    (R : Finset (Fin (1 + 1) → JetLeg × Q[T]))
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (α : Fin 2 → JetLeg) (x : Fin 2 → Q[T])
    (p : PhysicalT3ProductionVertex a [] (physicalT3QuotientWindow Γ[T] R))
    (f : Fin (a.words 0).length → (JetLeg × Q[T]) → ℂ) (B : ℂ) :
    let p' := physicalT3QuotientProductionEquiv Γ[T] a [] R p
    let v := physicalT3CutoffVertexEquiv a [] (physicalT3QuotientWindow Γ[T] R)
      α (fun i => (x i).out) p
    let z := p'.2.2.1.val
    let F (t : Fin (1+1+2)) := f ((unaryUVChildSlots a ha).symm t)
    let child := (Nat.factorial 4 : ℂ) * B *
      ∏ j, f j (physicalT3QuotientLeg Γ[T] (v.children 0 j))
    (Nat.factorial 2 : ℂ)⁻¹ *
      ((physicalT3CutoffVertexFactor ([] : SourceWord) p.1 p.2.1 *
          jetKernelOneStepDatumNormalization a *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z)
            p.2.2.2.1.val p.2.2.2.2.val) * child) =
      (((Equiv.Perm.sign p.2.1 : ℂ) * a.wickSign) / (Nat.factorial 2 : ℂ)) *
        B * ((F 0 (z 0) * g (z 0) (z 1)) * F 1 (z 1)) *
          (F 2 (α (p.2.1 0), x (p.2.1 0)) * F 3 (α (p.2.1 1), x (p.2.1 1))) := by
  intro p' v z F child
  let y := jetKernelOneStepOccurrences z (α ∘ p.2.1) (x ∘ p.2.1)
  have hword (j : Fin (a.words 0).length) :
      physicalT3QuotientLeg Γ[T] (v.children 0 j) = y ((a.words 0).get j) :=
    physicalT3QuotientProductionEquiv_child Γ[T] a [] R α x p 0 j
  have hprod : (∏ j, f j (physicalT3QuotientLeg Γ[T] (v.children 0 j))) =
      ∏ t, F t (y t) := by
    simp only [hword]
    rw [← (unaryUVChildSlots a ha).prod_comp (fun t => F t (y t))]
    apply Finset.prod_congr rfl
    intro j _
    rw [show (a.words 0).get j = (unaryUVChildSlots a ha) j from rfl]
    simp only [F, Equiv.symm_apply_apply]
  have hf (i : Fin 1) : (subword ([] : SourceWord) p.1 i).length = 0 := rfl
  have hlen (i : Fin 1) : (a.words i).length = 4 := (Subsingleton.elim i 0) ▸ ha
  have hnorm : jetKernelOneStepDatumNormalization a = (2 : ℂ) / 24 := by
    simp [jetKernelOneStepDatumNormalization, hlen, Nat.factorial]
  dsimp only [child]
  rw [hprod, hnorm, physicalT3_unaryOnePairChannel_eq_pairing _ _ _ p.2.2.2.1.property]
  rw [Fin.prod_univ_four]
  change _ = (((Equiv.Perm.sign p.2.1 : ℂ) * a.wickSign) / (Nat.factorial 2 : ℂ)) *
    B * ((F 0 (y 0) * g (z 0) (z 1)) * F 1 (y 1)) * (F 2 (y 2) * F 3 (y 3))
  simp only [jetKernelOneStepCovariance, show Fin.castAdd 1 (0 : Fin 1) = 0 from rfl,
    show Fin.natAdd 1 (0 : Fin 1) = 1 from rfl]
  norm_num [physicalT3CutoffVertexFactor, hf, Nat.factorial]
  ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
