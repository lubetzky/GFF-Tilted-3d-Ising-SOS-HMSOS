-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleLength
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongHistory
import Mathlib.Tactic

/-! # Testing the native tuple profile at one raw outgoing site -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The complete lower connecting length of a regular native tuple is
nonnegative, including when the selected tree is empty. -/
theorem uvNativeTuple_regularLength_nonneg
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
    (q : Fin (k+1) → TorusFirstTreesSmallPattern D T)
    (h : UVNativeTupleHistory (J := J) (fun i => .inl (q i).val)) :
    0 ≤ h.regularLength D hT q :=
  add_nonneg (Finset.sum_nonneg fun _ _ => vacuumInputConnectingLength_nonneg _)
    (Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _)

/-- The directed root profile of the regular quartic lower tuples is
paid by their reserved absolute history mass. Restricting to a window
and to degree four preserves each primitive tuple and each contraction
history once. The estimate accepts any choice of the original marked slot. -/
theorem uvNativeTuple_quarticRootProfile_le_of_reservedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (E : Finset CoefficientRgEdge)
    {s sMax a η t : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (ha : 0 ≤ a) (hη : 0 < η)
    (g : Pt → ℝ) (hg : ∀ z, 0 ≤ g z) (root : X[T]) (cap : ℝ≥0∞) :
    let input (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
        Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let H k (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) := {h : UVNativeTupleHistory P // 0 < h.degree}
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (input k q) // h.degree = 4}
    let bb k P (h : UVNativeTupleHistory (k := k) P) :=
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C (Fin.elim0 : Fin 0 → E)
        (h.assign (n := 1) (fun _ => 0)) Fin.elim0
    let extra (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * vacuumTorusInputSize p))
    (∀ slot : ∀ k P, (h : H k P) → Fin h.val.degree,
      (∑' k, ∑' P, ∑' h : H k P,
        ((∏ i, extra (P i)) * (ENNReal.ofReal (t^h.val.degree) *
          ENNReal.ofReal (h.val.selectedReserve (a * Real.sqrt s))) * ‖bb k P h.val‖ₑ) *
          vacuumShortSupportLine T g (root, false) (h.val.emitter (slot k P h)).2) ≤ cap) →
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, ((ENNReal.ofReal (t^4) * ENNReal.ofReal
        (Real.exp (a * Real.sqrt (s * j.2.2.val.regularLength D hT j.2.1)))) *
        ‖bb j.1 (input j.1 j.2.1) j.2.2.val‖ₑ) *
        ENNReal.ofReal (vacuumShortQuotientLine T g (j.2.2.val.emitter (slot j)).2.1 root)) ≤ cap := by
  classical
  intro input H A bb extra hcap slot
  let U := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesInput T J[T,E], H k P
  let incl (j : A) : U := ⟨j.1, input j.1 j.2.1, ⟨j.2.2.val, by rw [j.2.2.property]; decide⟩⟩
  have hinput (k : ℕ) : Function.Injective (input k) := by
    intro q q' h
    funext i
    exact Subtype.ext (Sum.inl.inj (congrFun h i))
  have hincl : Function.Injective incl := by
    rintro ⟨k,q,h⟩ ⟨k',q',h'⟩ he
    have hk : k = k' := congrArg Sigma.fst he
    subst k'
    have he' : (⟨input k q, (incl ⟨k,q,h⟩).2.2⟩ : Σ P, H k P) =
        ⟨input k q', (incl ⟨k,q',h'⟩).2.2⟩ := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have hp : input k q = input k q' := congrArg Sigma.fst he'
    have hq := hinput _ hp
    subst q'
    have hh := eq_of_heq (Sigma.mk.inj_iff.mp he').2
    have hv : h.val = h'.val := congrArg (fun z : H k (input k q) => z.val) hh
    exact congrArg (fun a => (⟨k,q,a⟩ : A)) (Subtype.ext hv)
  let mark (j : U) : Fin j.2.2.val.degree :=
    if h : ∃ i, incl i = j then
      (congrArg (fun z : U => z.2.2.val.degree) h.choose_spec) ▸ slot h.choose
    else ⟨0, j.2.2.property⟩
  have hmark (j : A) : mark (incl j) = slot j := by
    have h : ∃ i, incl i = incl j := ⟨j,rfl⟩
    have he : h.choose = j := hincl h.choose_spec
    have hcongr (u v : A) (e : u = v) : HEq (slot u) (slot v) := by cases e; rfl
    have hcast {m n : ℕ} (e : m = n) (x : Fin m) : HEq (e ▸ x : Fin n) x := by
      subst n
      rfl
    simp only [mark, dite_eq_left h]
    exact eq_of_heq ((hcast _ _).trans (hcongr _ _ he))
  let mass (j : U) :=
    ((∏ i, extra (j.2.1 i)) * (ENNReal.ofReal (t^j.2.2.val.degree) *
      ENNReal.ofReal (j.2.2.val.selectedReserve (a * Real.sqrt s))) *
      ‖bb j.1 j.2.1 j.2.2.val‖ₑ) *
      vacuumShortSupportLine T g (root,false) (j.2.2.val.emitter (mark j)).2
  refine le_trans (b := ∑' j : A, mass (incl j)) ?_ ?_
  · apply ENNReal.tsum_le_tsum
    intro j
    let h := j.2.2.val
    let q := j.2.1
    let ex (i : Fin (j.1+1)) := Real.exp (a^2*sMax/(2*η)) *
      Real.exp (η*(rgTorusPatternSize (q i).val : ℝ))
    have hreserve := ENNReal.ofReal_le_ofReal (h.regularLength_weight_le_of_sizeReserve
      D hT q hs hMax ha hη)
    change ENNReal.ofReal (Real.exp (a * Real.sqrt (s * h.regularLength D hT q))) ≤
      ENNReal.ofReal ((∏ i, ex i) * h.selectedReserve (a*Real.sqrt s)) at hreserve
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))] at hreserve
    change _ ≤ (∏ i, extra (input j.1 q i)) *
      ENNReal.ofReal (h.selectedReserve (a*Real.sqrt s)) at hreserve
    let emit := (h.emitter (slot j)).2
    have hline : ENNReal.ofReal (vacuumShortQuotientLine T g emit.1 root) ≤
        vacuumShortSupportLine T g (root,false) emit :=
      ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (tsum_nonneg fun z => hg _))
    change _ ≤ ((∏ i, extra (input j.1 q i)) *
      (ENNReal.ofReal (t^h.degree) * ENNReal.ofReal (h.selectedReserve (a * Real.sqrt s))) *
      ‖bb j.1 (input j.1 q) h‖ₑ) *
      vacuumShortSupportLine T g (root,false) (h.emitter (mark (incl j))).2
    have ht : t^h.degree = t^4 := congrArg (t^·) j.2.2.property
    rw [hmark, ht]
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hreserve) le_rfl) hline).trans_eq ?_
    ac_rfl
  · refine (ENNReal.tsum_comp_le_tsum_of_injective hincl mass).trans ?_
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma']
    exact hcap (fun k P h => mark ⟨k,P,h⟩)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
