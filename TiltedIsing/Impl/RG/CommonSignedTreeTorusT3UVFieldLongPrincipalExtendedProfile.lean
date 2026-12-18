-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalRootedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLengthBinding
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleRootProfileGeneral
import Mathlib.Tactic

/-! # The extended principal profile for every connected order and degree -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The extra distance in the physical section length is charged to the pinned
receiver. The size reserve pays only the regular length. This transports the
all-degree principal history budget while retaining the same history mask,
receiver, and chosen pin on every retained tuple. -/
theorem uvPrincipalTuple_extendedRootProfile_le_of_reservedMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (E : Finset CoefficientRgEdge)
    {s sMax a η t : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (ha : 0 ≤ a) (hη : 0 < η)
    (root : HexCoord) (pin : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (cap : ℝ≥0∞)
    (keep : ∀ (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]),
      UVNativeTupleHistory P → Prop) :
    let input (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
        Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let H k (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) := {h : UVNativeTupleHistory P // 0 < h.degree}
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (input k q) // 0 < h.degree}
    let bb k P (h : UVNativeTupleHistory (k := k) P) :=
      if keep k P h then physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C (Fin.elim0 : Fin 0 → E)
        (h.assign (n := 1) (fun _ => 0)) Fin.elim0 else 0
    let extra (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * vacuumTorusInputSize p))
    let leg x := ENNReal.ofReal (Real.exp (a * Real.sqrt (s * (uvSectionEmitterDistance T root x + 1)))) * pin x
    (∀ slot : ∀ k P, (h : H k P) → Fin h.val.degree,
      (∑' k, ∑' P, ∑' h : H k P,
        ((∏ i, extra (P i)) * (ENNReal.ofReal (t^h.val.degree) *
          ENNReal.ofReal (h.val.selectedReserve (a * Real.sqrt s))) * ‖bb k P h.val‖ₑ) *
          leg (h.val.emitter (slot k P h)).2) ≤ cap) →
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, ((ENNReal.ofReal (t^j.2.2.val.degree) * ENNReal.ofReal
        (Real.exp (a * Real.sqrt (s * (j.2.2.val.regularLength D hT j.2.1 +
          (uvSectionEmitterDistance T root (j.2.2.val.emitter (slot j)).2 + 1)))))) *
        ‖bb j.1 (input j.1 j.2.1) j.2.2.val‖ₑ) *
        pin (j.2.2.val.emitter (slot j)).2) ≤ cap := by
  classical
  intro input H A bb extra leg hcap slot
  let U := Σ k : ℕ, Σ P : Fin (k+1) → TorusFirstTreesInput T J[T,E], H k P
  let incl (j : A) : U := ⟨j.1, input j.1 j.2.1, j.2.2⟩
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
      leg (j.2.2.val.emitter (mark j)).2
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
    have hL := uvNativeTuple_regularLength_nonneg D hT q h
    have hmargin : 0 ≤ uvSectionEmitterDistance T root emit + 1 :=
      add_nonneg (momentumNorm_nonneg _) zero_le_one
    have hsplit :
        Real.sqrt (s * (h.regularLength D hT q + (uvSectionEmitterDistance T root emit + 1))) ≤
          Real.sqrt (s * h.regularLength D hT q) +
            Real.sqrt (s * (uvSectionEmitterDistance T root emit + 1)) := by
      rw [mul_add]
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      have h₁ := Real.sq_sqrt (mul_nonneg hs hL)
      have h₂ := Real.sq_sqrt (mul_nonneg hs hmargin)
      have h₃ := mul_nonneg (Real.sqrt_nonneg (s * h.regularLength D hT q))
        (Real.sqrt_nonneg (s * (uvSectionEmitterDistance T root emit + 1)))
      nlinarith only [h₁, h₂, h₃]
    have hsplit' :
        ENNReal.ofReal (Real.exp (a * Real.sqrt
          (s * (h.regularLength D hT q + (uvSectionEmitterDistance T root emit + 1))))) ≤
          ENNReal.ofReal (Real.exp (a * Real.sqrt (s * h.regularLength D hT q))) *
            ENNReal.ofReal (Real.exp (a * Real.sqrt (s * (uvSectionEmitterDistance T root emit + 1)))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← mul_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsplit ha))
    have hmark' := hmark j
    change _ ≤ ((∏ i, extra (input j.1 q i)) *
      (ENNReal.ofReal (t^h.degree) * ENNReal.ofReal (h.selectedReserve (a * Real.sqrt s))) *
      ‖bb j.1 (input j.1 q) h‖ₑ) *
      leg (h.emitter (mark (incl j))).2
    rw [hmark']
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hsplit') le_rfl) le_rfl).trans ?_
    refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hreserve le_rfl)) le_rfl) le_rfl).trans_eq ?_
    dsimp only [leg, emit]
    ac_rfl
  · refine (ENNReal.tsum_comp_le_tsum_of_injective hincl mass).trans ?_
    rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_sigma']
    exact hcap (fun k P h => mark ⟨k,P,h⟩)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
