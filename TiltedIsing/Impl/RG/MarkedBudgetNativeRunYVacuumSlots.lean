-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYVacuumShell
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYMixedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumProductionSlices
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysicalRestore
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Bilinear
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
import all TiltedIsing.Impl.RG.CoefficientRgSourceAction
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

private theorem ordinaryMaskedPair_eq
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (hAct : (sourceRGActionSetoid D j).r K L) {κ ρ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    {n : ℕ} (hn : 2 ≤ n) (mask : (Fin n → JetLeg) → Prop) (ok : Fin n → Fin 4 → Prop)
    (hmask : ∀ α, mask α ↔ ∀ t, ok t (α t).1)
    (φ : JetLowFamily Real.pi n)
    (hφ : ∀ t a, ∀ᵐ p ∂(φ t a).spectralMeasure, p ∈ jetAdaptedLowRegion D j)
    (hanchor : ∃ t, ∀ a, Summable (fun x => ‖φ.jetValue t a x‖)) :
    (∑ α : Fin n → JetLeg, ∑' x,
      (if mask α then K.value n α x else 0) * ∏ t, φ.jetValue t (α t) (x t)) =
    ∑ α : Fin n → JetLeg, ∑' x,
      (if mask α then L.value n α x else 0) * ∏ t, φ.jetValue t (α t) (x t) := by
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := ⟨n - 2, by omega⟩
  obtain ⟨p, hp⟩ := hanchor
  let ψ : JetLowFamily Real.pi (l+2) :=
    fun t a => if ok t a then φ t a else JetLowFunction.zeroSpectral Real.pi a
  have hs (t : Fin (l+2)) (a : Fin 4) :
      ∀ᵐ q ∂(ψ t a).spectralMeasure, q ∈ jetAdaptedLowRegion D j := by
    unfold ψ
    split_ifs
    · exact hφ t a
    · simp [JetLowFunction.zeroSpectral]
  have hv (t : Fin (l+2)) (a : JetLeg) (x : ℤ × ℤ) :
      ψ.jetValue t a x = (φ.restrictLabels ok).jetValue t a x := by
    rw [JetLowFamily.restrictLabels_jetValue]
    unfold JetLowFamily.jetValue ψ
    split_ifs
    · rfl
    · rw [JetLowFunction.value_eq_integral_phase, (jetKernelOneStep_jet_spectrum _ _).1]
      exact integral_zero_measure _
  have h := sourceRGAction_fullLowPairing_of_summable_occurrence D j hAct
    hκ hρ hK hL ψ hs p (fun a => by
      simpa only [hv] using φ.restrictLabels_summable ok p hp a)
  have he (U : SourceRGRawKernel) (α : Fin (l+2) → JetLeg) (x : Fin (l+2) → ℤ × ℤ) :
      U (l+2) α x * (∏ t, (φ.restrictLabels ok).jetValue t (α t) (x t)) =
        (if mask α then U (l+2) α x else 0) * ∏ t, φ.jetValue t (α t) (x t) := by
    rw [JetLowFamily.restrictLabels_product]
    by_cases h : mask α
    · rw [ite_eq_left h, ite_eq_left ((hmask α).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hmask α).mpr h')), mul_zero, zero_mul]
  simpa only [hv, he] using h

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- At fixed depth, the full adapted pairing invariant gives all vacuum
slot replacements. Empty allocations retain a different marked child
as the absolute anchor. -/
theorem p8YSlotReplacementAt_of_invariant (j : ℕ)
    {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j)) :
    P8YSlotReplacementAt (T := T) j := by
  classical
  unfold P8YSlotReplacementAt
  dsimp only
  intro m e r c o
  let l := List.ofFn e
  let B := (packet8NativeRunYPhysical T).toPrimitive
  let D := physicalKernelChart (movingNativeChart T.outer) false
  let P := D.input (B.state j).1 (B.state j).2
  let N := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
  let g := sourceRGPairing T.native T.shells j
  let word (i : Fin (r+1)) := subword l o i
  let U (i : Fin (r+1)) := B.sourcePrepared j (word i)
  let V (i : Fin (r+1)) : SourceRGRawKernel :=
    fun n α x => T.signedLatticeReadout j n α x (word i).get
  let marked := (Finset.univ : Finset (Fin (r+1))).filter fun i => word i ≠ []
  have hmarked (i : Fin (r+1)) : i ∈ marked ↔ word i ≠ [] := by simp [marked]
  let t : Fin l.length := ⟨0, by simp [l]⟩
  let root := o t
  have hroot : root ∈ marked :=
    (hmarked root).mpr (Item5PrimitivePrefix.subword_ownerAt_ne_nil l o t)
  have hOrd (i : Fin (r+1)) (hi : i ∉ marked) :
      U i = P.value ∧ V i = N.value := by
    have hw : word i = [] := by simpa only [hmarked, not_not] using hi
    have hu : U i = P.value := by
      simp only [U, hw, Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput, P, D]
    have hv : V i = N.value := by
      funext n α x
      exact (congrArg (fun w : SourceWord => T.signedLatticeReadout j n α x w.get) hw).trans
        (T.signedLatticeReadout_zero_order j n α x ([] : SourceWord).get)
    exact ⟨hu, hv⟩
  let mass (W : SourceRGRawKernel) : Prop :=
    Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell j) 0 z *
        ‖W z.1 z.2.1 z.2.2‖)
  have hMark (i : Fin (r+1)) (hi : i ∈ marked) : mass (U i) ∧ mass (V i) := by
    have hm := List.length_pos_iff.mpr ((hmarked i).mp hi)
    simpa only [mass, U, V, List.ofFn_get] using hI.2.1 hm (word i).get
  have hlen (i : Fin (r+1)) : 2 ≤ (c.family.words i).length := by rw [c.length]; omega
  have heven (i : Fin (r+1)) : Even (c.family.words i).length := (c.length i).symm ▸ c.even i
  have hmass (K : Fin (r+1) → SourceRGRawKernel)
      (hKmix : ∀ i, K i = U i ∨ K i = V i) (C : ℝ) (hC : 0 ≤ C) :
      Summable (jetKernelOneStepCompleteMajorant c.family g.value
        (sourceRGRawMaskedInput c.family c.mask K) C (fun _ _ => 1)) := by
    obtain ⟨_, ⟨G⟩⟩ := H.1
    refine sourceRGRawCompleteMajorant_of_mixed_discMass G hs hρ c.family hlen
      c.mask K marked root hroot ?_ ?_ C hC
    · intro k hk
      rcases hKmix k with h | h
      · exact ⟨P, hK, h.trans (hOrd k hk).1⟩
      · exact ⟨N, hV, h.trans (hOrd k hk).2⟩
    · intro k hk
      rcases hKmix k with h | h
      · rw [h]
        exact (hMark k hk).1
      · rw [h]
        exact (hMark k hk).2
  have hstep (i : Fin (r+1)) (K : Fin (r+1) → SourceRGRawKernel)
      (hKmix : ∀ k, K k = U k ∨ K k = V k) :
      sourceRGVacuumContraction g (r+1) c (Function.update K i (U i)) =
      sourceRGVacuumContraction g (r+1) c (Function.update K i (V i)) := by
    let pin := if i ∈ marked then i else root
    unfold sourceRGVacuumContraction
    refine sourceRGRawVacuumOccurrence_eq_of_adapted_tests T.native T.shells j H c.vacuum
      c.family c.arity_pos heven i pin c.mask K (U i) (V i) ?_ ?_
    · intro ψ hψ hpin
      by_cases hi : i ∈ marked
      · have hm := List.length_pos_iff.mpr ((hmarked i).mp hi)
        have h := hI.2.2 hm (word i).get (hlen i) (heven i) (c.mask i) ψ hψ
        have hread (α : Fin (c.family.words i).length → JetLeg) x :
            T.runningVacuumChild j (c.mask i) α x (word i).get =
              if c.mask i α then V i _ α x else 0 := by
          rw [show V i _ α x = T.signedLatticeReadout j _ α x (word i).get from rfl,
            T.signedLatticeReadout_eq_fieldDifference j _ α x hm (word i).get]
          simp only [Packet8NativeTrajectoryAt.runningVacuumChild, hm.ne', ite_false]
        simpa only [List.ofFn_get, hread, U] using h
      · have hne : i ≠ pin := by
          simp only [pin, ite_eq_right hi]
          intro he
          exact hi (he ▸ hroot)
        rw [(hOrd i hi).1, (hOrd i hi).2]
        exact ordinaryMaskedPair_eq T.native j (K := P) (L := N) hI.1.1
          (by obtain ⟨_, ⟨G⟩⟩ := H.1; exact G.kappa_nonneg) hρ hK hV (hlen i)
          (c.mask i) (fun t a => a.val % 2 = 0 ↔ c.color i (Fin.cast (c.length i) t) = true)
          (fun _ => Iff.rfl) ψ hψ (hpin hne)
    · intro W hW C hC
      apply hmass _ (fun k => ?_) C hC
      by_cases hk : k = i
      · subst k
        rcases (show W = U i ∨ W = V i from by simpa using hW) with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      · simpa only [Function.update_of_ne hk] using hKmix k
  let mix (S : Finset (Fin (r+1))) (i : Fin (r+1)) : SourceRGRawKernel :=
    if i ∈ S then V i else U i
  have heq (S : Finset (Fin (r+1))) :
      sourceRGVacuumContraction g (r+1) c U = sourceRGVacuumContraction g (r+1) c (mix S) := by
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | @insert i S hi ih =>
      have hU : Function.update (mix S) i (U i) = mix S := by
        rw [Function.update_eq_self_iff]
        simp [mix, hi]
      have hV' : Function.update (mix S) i (V i) = mix (insert i S) := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [mix]
        · simp [mix, Function.update_of_ne hk, hk]
      have h := hstep i (mix S) (fun k => by by_cases hk : k ∈ S <;> simp [mix, hk])
      rw [hU, hV'] at h
      exact ih.trans h
  change sourceRGVacuumContraction g (r+1) c U = sourceRGVacuumContraction g (r+1) c V
  exact (heq Finset.univ).trans (by simp [mix])

end TiltedIsing.Impl.RG

end
