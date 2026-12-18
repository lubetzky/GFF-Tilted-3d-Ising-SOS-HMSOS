-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorInvariant
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYFieldShell
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYVacuumSlots
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYVacuumSlots

/-! # Signed allocated-child replacement with colour masks -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- Each fixed owner map has an absolute occurrence sum. The majorant
works for any mixture of the physical and native child kernels. -/
theorem p8YColorAllocation_completeMajorant (j : ℕ)
    {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m r q n : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (o : Fin (List.ofFn e).length → Fin (r+1))
    (hlen : ∀ i, 2 ≤ (a.words i).length)
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r+1) → SourceRGRawKernel)
    (hMix : ∀ i,
      K i = (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared j (subword (List.ofFn e) o i) ∨
      K i = fun n α x => T.signedLatticeReadout j n α x (subword (List.ofFn e) o i).get)
    (C : ℝ) (hC : 0 ≤ C) :
    Summable (jetKernelOneStepCompleteMajorant a (sourceRGPairing T.native T.shells j).value
      (sourceRGRawMaskedInput a mask K) C (fun _ _ => 1)) := by
  classical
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
  obtain ⟨_, ⟨G⟩⟩ := H.1
  refine sourceRGRawCompleteMajorant_of_mixed_discMass G hs hρ a hlen
    mask K marked root hroot ?_ ?_ C hC
  · intro k hk
    rcases hMix k with h | h
    · exact ⟨P, hK, h.trans (hOrd k hk).1⟩
    · exact ⟨N, hV, h.trans (hOrd k hk).2⟩
  · intro k hk
    rcases hMix k with h | h
    · rw [h]
      exact (hMark k hk).1
    · rw [h]
      exact (hMark k hk).2

/-- A fixed allocation has the same read after replacing all children.
The occurrence replacement may use any marked root, including a different
marked child when the replaced child's source word is empty. -/
theorem p8YColorAllocation_read_eq_of_occurrences (j : ℕ)
    {κ ρ c₁ cΓ : ℝ}
    (H : SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hs : infraredScale T.native.shell j ≤ 1) (hρ : 0 < ρ)
    (hI : P8YColorInductionInvariantAt T j κ ρ)
    (hK : let B := (packet8NativeRunYPhysical T).toPrimitive
      let D := physicalKernelChart (movingNativeChart T.outer) false
      (D.input (B.state j).1 (B.state j).2).FiniteAt κ ρ (infraredScale T.native.shell j))
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {m r q n : ℕ} (e : Fin (m+1) → CoefficientRgEdge)
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (o : Fin (List.ofFn e).length → Fin (r+1))
    (hlen : ∀ i, 2 ≤ (a.words i).length) (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (ok : (i : Fin (r+1)) → Fin (a.words i).length → Fin 4 → Prop)
    (hmask : ∀ i α, mask i α ↔ ∀ t, ok i t (α t).1)
    (read : (Fin (r+1) → SourceRGRawKernel) → ℂ)
    (hReplace : ∀ (i pin : Fin (r+1)) (K : Fin (r+1) → SourceRGRawKernel) (U V : SourceRGRawKernel),
      (∀ ψ : JetLowFamily Real.pi (a.words i).length,
        (∀ t l, ∀ᵐ p ∂(ψ t l).spectralMeasure, p ∈ jetAdaptedLowRegion T.native j) →
        (i ≠ pin → ∃ t, ∀ l, Summable (fun x => ‖ψ.jetValue t l x‖)) →
        (∑ α : Fin (a.words i).length → JetLeg, ∑' x,
          (if mask i α then U (a.words i).length α x else 0) * ∏ t, ψ.jetValue t (α t) (x t)) =
        ∑ α : Fin (a.words i).length → JetLeg, ∑' x,
          (if mask i α then V (a.words i).length α x else 0) * ∏ t, ψ.jetValue t (α t) (x t)) →
      (∀ Y ∈ ({U,V} : Set SourceRGRawKernel), ∀ C : ℝ, 0 ≤ C →
        Summable (jetKernelOneStepCompleteMajorant a (sourceRGPairing T.native T.shells j).value
          (sourceRGRawMaskedInput a mask (Function.update K i Y)) C (fun _ _ => 1))) →
      read (Function.update K i U) = read (Function.update K i V)) :
    let l := List.ofFn e
    let B := (packet8NativeRunYPhysical T).toPrimitive
    read (fun i => B.sourcePrepared j (subword l o i)) =
      read (fun i n α x => T.signedLatticeReadout j n α x (subword l o i).get) := by
  classical
  intro l B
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
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hmass (K : Fin (r+1) → SourceRGRawKernel)
      (hKmix : ∀ i, K i = U i ∨ K i = V i) (C : ℝ) (hC : 0 ≤ C) :
      Summable (jetKernelOneStepCompleteMajorant a g.value
        (sourceRGRawMaskedInput a mask K) C (fun _ _ => 1)) :=
    p8YColorAllocation_completeMajorant T j H hs hρ hI hK hV e a o hlen mask K hKmix C hC
  have hstep (i : Fin (r+1)) (K : Fin (r+1) → SourceRGRawKernel)
      (hKmix : ∀ k, K k = U k ∨ K k = V k) :
      read (Function.update K i (U i)) = read (Function.update K i (V i)) := by
    let pin := if i ∈ marked then i else root
    refine hReplace i pin K (U i) (V i) ?_ ?_
    · intro ψ hψ hpin
      by_cases hi : i ∈ marked
      · have hm := List.length_pos_iff.mpr ((hmarked i).mp hi)
        have h := P8YColorAdaptedPairingAt.masked_eq_native T hI.2.2 hm (word i).get
          (hlen i) (heven i) (mask i) (fun colors => ∀ t, ok i t (colors t)) (hmask i) ψ hψ
        simpa only [List.ofFn_get, U, V] using h
      · have hne : i ≠ pin := by
          simp only [pin, ite_eq_right hi]
          intro he
          exact hi (he ▸ hroot)
        rw [(hOrd i hi).1, (hOrd i hi).2]
        exact ordinaryMaskedPair_eq T.native j hI.1.1 G.kappa_nonneg hρ hK hV
          (hlen i) (mask i) (ok i) (hmask i) ψ hψ (hpin hne)
    · intro Y hY C hC
      apply hmass _ (fun k => ?_) C hC
      by_cases hk : k = i
      · subst k
        rcases (show Y = U i ∨ Y = V i from by simpa using hY) with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
      · simpa only [Function.update_of_ne hk] using hKmix k
  let mix (S : Finset (Fin (r+1))) (i : Fin (r+1)) : SourceRGRawKernel :=
    if i ∈ S then V i else U i
  have heq (S : Finset (Fin (r+1))) : read U = read (mix S) := by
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
        · simp [mix, hk]
      have h := hstep i (mix S) (fun k => by by_cases hk : k ∈ S <;> simp [mix, hk])
      rw [hU, hV'] at h
      exact ih.trans h
  exact (heq Finset.univ).trans (by simp [mix, U, V, word])

end TiltedIsing.Impl.RG
