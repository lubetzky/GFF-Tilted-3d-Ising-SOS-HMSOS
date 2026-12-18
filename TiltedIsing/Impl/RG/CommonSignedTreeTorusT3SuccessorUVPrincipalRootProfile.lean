-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalTuplePin
import TiltedIsing.Impl.Interface.InterfaceMarkedGasSelectionProduct
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortSupportLine
import Mathlib.Tactic

/-! # The regular principal quartet profile on the common forest -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- A bound on each reserved principal BBF row and a bound on the
principal selected-support line give the regular quartet root profile.
The principal matrix is used in the residual integral and on the
original selected forest. The internal-length reserve is the same one
used for the native rows. The mask can restrict the estimate to the
original histories covered by the section. -/
theorem uvPrincipalTuple_quarticRootProfile_le_of_historyPrices
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (E : Finset CoefficientRgEdge)
    {s sMax a η K v : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (ha : 0 ≤ a) (hη : 0 < η)
    (hK : 1 ≤ K) (hv : 0 < v)
    (g : Pt → ℝ) (hg : ∀ z, 0 ≤ g z) (hgs : Summable g) (root : X[T])
    (activity : TorusFirstTreesInput T J[T,E] → ℝ≥0∞) (δ L : ℝ≥0∞)
    (keep : ∀ (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]),
      UVNativeTupleHistory P → Prop) :
    let input (k : ℕ) (q : Fin (k+1) → TorusFirstTreesSmallPattern D T) :
        Fin (k+1) → TorusFirstTreesInput T J[T,E] := fun i => .inl (q i).val
    let H k (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) := {h : UVNativeTupleHistory P // h.degree = 4}
    let A := Σ k : ℕ, Σ q : Fin (k+1) → TorusFirstTreesSmallPattern D T,
      {h : UVNativeTupleHistory (input k q) // h.degree = 4}
    let full k P (h : UVNativeTupleHistory (k := k) P) :=
      physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C (Fin.elim0 : Fin 0 → E)
        (h.assign (n := 1) (fun _ => 0)) Fin.elim0
    let bb k P h := if keep k P h then full k P h else 0
    let extra (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp (a^2 * sMax / (2*η)) * Real.exp (η * vacuumTorusInputSize p))
    let priced (p : TorusFirstTreesInput T J[T,E]) := extra p * activity p
    let line x y := ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T (a * Real.sqrt s) C x y)
    let leg := vacuumShortSupportLine T g (root, false)
    (∀ x, (∑' y, line x y) ≤ L) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      ENNReal.ofReal (Real.exp ((s*K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        priced p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    (∀ k P (h : H k P), keep k P h.val →
      ENNReal.ofReal (h.val.selectedReserve (a * Real.sqrt s)) * ‖full k P h.val‖ₑ ≤
        (h.val.selectedMass (a * Real.sqrt s) C * (ENNReal.ofReal (K^(k+2)) * ∏ i, activity (P i))) /
          ((k+1).factorial : ℝ≥0∞)) →
    ∀ (slot : ∀ j : A, Fin j.2.2.val.degree),
      (∑' j : A, ((ENNReal.ofReal (s^4) * ENNReal.ofReal
        (Real.exp (a * Real.sqrt (s * j.2.2.val.regularLength D hT j.2.1)))) *
        ‖bb j.1 (input j.1 j.2.1) j.2.2.val‖ₑ) *
        ENNReal.ofReal (vacuumShortQuotientLine T g (j.2.2.val.emitter (slot j)).2.1 root)) ≤
        (δ / (1-4*(L*δ/ENNReal.ofReal v))) * ENNReal.ofReal (4 * ∑' z, g z) := by
  classical
  intro input H A full bb extra priced line leg hline hactivity hprice slot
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
    else ⟨0, by rw [j.2.2.property]; decide⟩
  have hmark (j : A) : mark (incl j) = slot j := by
    have h : ∃ i, incl i = incl j := ⟨j,rfl⟩
    have he : h.choose = j := hincl h.choose_spec
    have hcongr (u v : A) (e : u = v) : HEq (slot u) (slot v) := by cases e; rfl
    have hcast {m n : ℕ} (e : m = n) (x : Fin m) : HEq (e ▸ x : Fin n) x := by
      subst n
      rfl
    simp only [mark, dite_eq_left h]
    exact eq_of_heq ((hcast _ _).trans (hcongr _ _ he))
  let row (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) (h : H k P) :=
    (∏ i, extra (P i)) *
      (ENNReal.ofReal (h.val.selectedReserve (a * Real.sqrt s)) * ‖bb k P h.val‖ₑ)
  have hrow (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) (h : H k P) :
      row k P h ≤ h.val.selectedMass (a * Real.sqrt s) C *
        (ENNReal.ofReal (K^(k+2)) * ∏ i, priced (P i)) /
          ((k+1).factorial : ℝ≥0∞) := by
    by_cases hk : keep k P h.val
    · have hp := hprice k P h hk
      have hprod : (∏ i, extra (P i)) * (∏ i, activity (P i)) = ∏ i, priced (P i) := by
        simp [priced, Finset.prod_mul_distrib]
      simp only [row, bb, if_pos hk]
      calc
        _ = (∏ i, extra (P i)) *
            (ENNReal.ofReal (h.val.selectedReserve (a * Real.sqrt s)) * ‖full k P h.val‖ₑ) := by ac_rfl
        _ ≤ (∏ i, extra (P i)) *
            ((h.val.selectedMass (a * Real.sqrt s) C *
              (ENNReal.ofReal (K^(k+2)) * ∏ i, activity (P i))) /
                ((k+1).factorial : ℝ≥0∞)) :=
          mul_le_mul' le_rfl hp
        _ = _ := by rw [← hprod]; simp [row, div_eq_mul_inv]; ac_rfl
    · simp [row, bb, hk]
  let slotAll (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) (h : H k P) : Fin h.val.degree :=
    mark ⟨k,P,h⟩
  have hcap := TiltedIsing.Impl.RG.Packet3.uvPrincipalTuple_quartetPinnedMass_le_of_historyPrices
    C (a * Real.sqrt s) priced hs hK hv δ L 1 leg hline hactivity slotAll row
    (by
      intro k P h
      simpa only [one_mul] using hrow k P h)
  let mass (j : U) :=
    (∏ i, extra (j.2.1 i)) *
      (ENNReal.ofReal (s^4) *
        (ENNReal.ofReal (j.2.2.val.selectedReserve (a * Real.sqrt s)) *
          ‖bb j.1 j.2.1 j.2.2.val‖ₑ)) *
      leg ((j.2.2.val.emitter (mark j)).2)
  have hmassSum :
      (∑' j : U, mass j) =
        ∑' k, ∑' P : Fin (k+1) → TorusFirstTreesInput T J[T,E],
          ∑' h : H k P, ENNReal.ofReal (s^4) * row k P h *
            leg ((h.val.emitter (slotAll k P h)).2) := by
    simp only [U, ENNReal.tsum_sigma']
    refine tsum_congr fun k => ?_
    refine tsum_congr fun P => ?_
    apply tsum_congr
    intro h
    dsimp [mass, row, slotAll]
    ac_rfl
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
    have hleg : ENNReal.ofReal (vacuumShortQuotientLine T g emit.1 root) ≤
        leg emit := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (tsum_nonneg fun z => hg _))
    have hmark' := hmark j
    have hsite : (h.emitter (mark (incl j))).2 = (h.emitter (slot j)).2 :=
      congrArg (fun i => (h.emitter i).2) hmark'
    have hsite' :
        (h.emitter (mark ⟨j.1, input j.1 q, j.2.2⟩)).2 = (h.emitter (slot j)).2 := by
      simpa only [incl] using hsite
    calc
      _ = (ENNReal.ofReal (s^4) *
          (ENNReal.ofReal (Real.exp (a * Real.sqrt (s * h.regularLength D hT q))) *
            ‖bb j.1 (input j.1 q) h‖ₑ)) *
          ENNReal.ofReal (vacuumShortQuotientLine T g emit.1 root) := by ac_rfl
      _ ≤ (ENNReal.ofReal (s^4) *
          ((∏ i, extra (input j.1 q i)) *
            ENNReal.ofReal (h.selectedReserve (a*Real.sqrt s)) *
            ‖bb j.1 (input j.1 q) h‖ₑ)) * leg emit :=
          mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' hreserve le_rfl)) hleg
      _ = mass (incl j) := by
          dsimp [mass, leg, incl]
          rw [hsite']
          ac_rfl
  · refine (ENNReal.tsum_comp_le_tsum_of_injective hincl mass).trans ?_
    rw [hmassSum]
    calc
      _ ≤ δ / (1-4*(L*δ/ENNReal.ofReal v)) * ∑' x, leg x := by
        simpa only [one_mul] using hcap
      _ ≤ δ / (1-4*(L*δ/ENNReal.ofReal v)) * ENNReal.ofReal (4 * ∑' z, g z) :=
        mul_le_mul' le_rfl (vacuumShortSupportLine_row_le T g hg hgs (root,false))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
