-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYFieldTaylorAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllocationMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MovingUnaryProduction
import TiltedIsing.Impl.RG.JetKernelOneStepWickRegionClasses
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget

/-! # Sum the signed physical Y field tests on the original root addresses -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

private theorem orderedField_tested_eq_tsum_roots
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (U : SourceWord → Raw) (e : SourceWord) (n : ℕ) (φ : JetLowFamily Real.pi n)
    (hRoot : ∀ α x, Summable fun i => ‖orderedFieldRoot g U e i n α x‖)
    (hJoint : ∀ α, Summable fun z : (Fin n → Pt) × OrderedFieldRoot =>
      ‖orderedFieldRoot g U e z.2 n α z.1 * ∏ l, φ.jetValue l (α l) (z.1 l)‖) :
    (∑ α, ∑' x, orderedField g U e n α x * ∏ l, φ.jetValue l (α l) (x l)) =
      ∑' i, ∑ α, ∑' x, orderedFieldRoot g U e i n α x * ∏ l, φ.jetValue l (α l) (x l) := by
  let f (α : Fin n → JetLeg) (x : Fin n → Pt) (i : OrderedFieldRoot) :=
    orderedFieldRoot g U e i n α x * ∏ l, φ.jetValue l (α l) (x l)
  have hf (α : Fin n → JetLeg) :
      Summable (fun z : (Fin n → Pt) × OrderedFieldRoot => f α z.1 z.2) :=
    (hJoint α).of_norm
  have h (α : Fin n → JetLeg) :
      (∑' x, orderedField g U e n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑' i, ∑' x, f α x i := by
    calc
      _ = ∑' x, ∑' i, f α x i := tsum_congr fun x => by
        rw [orderedField_eq_tsum_roots_of_summable g U e n α x (hRoot α x)]
        exact tsum_mul_right.symm
      _ = _ := (Summable.tsum_comm (f := f α) (hf α)).symm
  rw [Finset.sum_congr rfl (fun α _ => h α)]
  have hrow (α : Fin n → JetLeg) : Summable (fun i => ∑' x, f α x i) :=
    (hf α).prod_symm.prod
  change (∑ α, ∑' i, ∑' x, f α x i) = ∑' i, ∑ α, ∑' x, f α x i
  exact (Summable.tsum_finsetSum (fun α _ => hrow α)).symm

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The colour invariant identifies the tested untrimmed field after its
carry, self-contraction and branching terms are summed in the same order. -/
theorem p8YOrderedField_tested_eq_of_colorInvariant_and_rootMass (j : ℕ)
    {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (hn : 2 ≤ n) (he : Even n)
    (φ : JetLowFamily Real.pi n)
    (hφ : ∀ t a, ∀ᵐ p ∂(φ t a).spectralMeasure, p ∈ jetAdaptedLowRegion T.native (j+1)) :
    let g := sourceRGPairing T.native T.shells j
    let U := (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared j
    let V : SourceWord → Raw := fun l n α x => T.signedLatticeReadout j n α x l.get
    let l := List.ofFn e
    (∀ W ∈ ({U,V} : Set (SourceWord → Raw)), ∀ α x,
      Summable fun i => ‖orderedFieldRoot g W l i n α x‖) →
    (∀ W ∈ ({U,V} : Set (SourceWord → Raw)), ∀ α,
      Summable fun z : (Fin n → Pt) × OrderedFieldRoot =>
        ‖orderedFieldRoot g W l z.2 n α z.1 * ∏ t, φ.jetValue t (α t) (z.1 t)‖) →
    (∑ α, ∑' x, orderedField g U l n α x * ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ α, ∑' x, orderedField g V l n α x * ∏ t, φ.jetValue t (α t) (x t) := by
  classical
  intro g U V l hRoot hJoint
  have hU : U ∈ ({U,V} : Set (SourceWord → Raw)) := by simp
  have hNative : V ∈ ({U,V} : Set (SourceWord → Raw)) := by simp
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hAssign (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set (SourceWord → Raw)))
      {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (o : Fin l.length → Fin (r+1)) α :
      Summable fun x => sourceRGRawColorContraction g (r+1) c (fun i => W (subword l o i))
        n α x * ∏ t, φ.jetValue t (α t) (x t) := by
    have hlen (i : Fin (r+1)) : 2 ≤ (c.family.words i).length := by rw [c.length]; omega
    have hChoice : W = U ∨ W = V := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hW
    have hMix (i : Fin (r+1)) :
        W (subword l o i) = U (subword l o i) ∨ W (subword l o i) = V (subword l o i) :=
      hChoice.imp (congrFun · (subword l o i)) (congrFun · (subword l o i))
    have hMass := p8YColorAllocation_completeMajorant T j H hs hρ hI hK hV e c.family
      o hlen c.mask (fun i => W (subword l o i)) hMix
      (Real.sqrt (cΓ * infraredScale T.native.shell j)) (Real.sqrt_nonneg _)
    exact sourceRGRawColorContraction_test_summable_of_completeMajorant c G hs _ hMass α φ
  rw [orderedField_tested_eq_tsum_roots g U l n φ (hRoot U hU) (hJoint U hU),
    orderedField_tested_eq_tsum_roots g V l n φ (hRoot V hNative) (hJoint V hNative)]
  apply tsum_congr
  intro root
  have hAt {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (o : Fin l.length → Fin (r+1)) :
      (∑ α : Fin n → JetLeg, ∑' x,
        sourceRGRawColorContraction g (r+1) c (fun i => U (subword l o i)) n α x *
          ∏ t, φ.jetValue t (α t) (x t)) =
      ∑ α : Fin n → JetLeg, ∑' x,
        sourceRGRawColorContraction g (r+1) c (fun i => V (subword l o i)) n α x *
          ∏ t, φ.jetValue t (α t) (x t) := by
    by_cases h : n = c.external
    · subst n
      exact p8YFieldAllocation_tested_eq_of_colorInvariant T j H hs hρ hI hK hV e c o φ hφ
    · simp only [sourceRGRawColorContraction_eq_zero_of_ne_degree _ _ _ _ _ h, zero_mul]
  have hAllocated {r : ℕ} (c : JetKernelOneStepColorDatum (r+1)) (z : ℂ) :
      (∑ α, ∑' x, z * allocate l U (fun K => sourceRGRawColorContraction g (r+1) c K n α x) *
        ∏ t, φ.jetValue t (α t) (x t)) =
        ∑ α, ∑' x, z * allocate l V (fun K => sourceRGRawColorContraction g (r+1) c K n α x) *
          ∏ t, φ.jetValue t (α t) (x t) := by
    let weight (o : Fin l.length → Fin (r+1)) :=
      z * (l.length.factorial : ℂ)⁻¹ * ∏ i, ((subword l o i).length.factorial : ℂ)
    let f (W : SourceWord → Raw) (o : Fin l.length → Fin (r+1))
        (α : Fin n → JetLeg) (x : Fin n → Pt) :=
      sourceRGRawColorContraction g (r+1) c (fun i => W (subword l o i)) n α x *
        ∏ t, φ.jetValue t (α t) (x t)
    have hRepack (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set (SourceWord → Raw))) :
        (∑ α, ∑' x, z * allocate l W (fun K => sourceRGRawColorContraction g (r+1) c K n α x) *
          ∏ t, φ.jetValue t (α t) (x t)) =
          ∑ o, weight o * ∑ α, ∑' x, f W o α x := by
      calc
        _ = ∑ α, ∑ o, weight o * ∑' x, f W o α x := by
          apply Finset.sum_congr rfl
          intro α _
          calc
            _ = ∑' x, ∑ o, weight o * f W o α x := tsum_congr fun x => by
              simp only [allocate, weight, f, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            _ = _ := by
              rw [Summable.tsum_finsetSum (fun o _ => (hAssign W hW c o α).mul_left _)]
              simp only [tsum_mul_left, f]
        _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    rw [hRepack U hU, hRepack V hNative]
    exact Finset.sum_congr rfl fun o _ => congrArg (weight o * ·) (hAt c o)
  rcases root with _ | (r | ⟨k,c⟩)
  · have hin (t a) : ∀ᵐ q ∂(φ t a).spectralMeasure, q ∈ jetAdaptedLowRegion T.native j :=
      (hφ t a).mono (fun _ hp => jetAdaptedLowRegion_antitone T.native (Nat.le_succ j) hp)
    have hlen : 0 < l.length := by simpa only [l, List.length_ofFn] using Nat.succ_pos m
    have hCarry := P8YColorAdaptedPairingAt.masked_eq_native T hI.2.2
      hlen l.get hn he (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) φ hin
    simpa only [orderedFieldRoot, ite_true, U, V, List.ofFn_get] using hCarry
  · -- The unique owner at a self-contraction receives the entire source word.
    let o : Fin l.length → Fin 1 := fun _ => 0
    have hw (i : Fin 1) : subword l o i = l := subword_fin_one l o i
    simpa only [orderedFieldRoot, hw] using hAt r.datum o
  · exact hAllocated c ((k+2).factorial : ℂ)⁻¹

end TiltedIsing.Impl.RG
