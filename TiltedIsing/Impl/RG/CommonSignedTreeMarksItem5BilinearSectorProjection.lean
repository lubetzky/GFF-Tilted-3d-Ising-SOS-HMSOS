-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearCutoffProjection
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryPathMass
import Mathlib.Tactic

/-! # Embed the entrywise bilinear estimate in the joined sector norm -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

private def pinnedSingletonEquiv (y : Pt) : Fin 3 ≃ Item5PinnedSources 0 y where
  toFun d := ⟨fun _ => item5SourceAt y d, item5SourceAt_anchor y d⟩
  invFun p := (p.val 0).2
  left_inv d := item5SourceAt_direction y d
  right_inv p := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := by
      apply Fin.ext
      have h := i.isLt
      change i.val = 0
      omega
    subst i
    change item5SourceAt y (p.val 0).2 = p.val 0
    exact (congrArg (fun x => item5SourceAt x (p.val 0).2) p.property.symm).trans
      (item5SourceAt_reconstruct (p.val 0))

/-- A uniform entry bound for the actual singleton bilinear gives its
degree-two sector bound. The source root still ranges over the three
edge directions, and all nonzero coefficients are at the source site. -/
theorem jointSectorMass_bilinear_le_of_entries (read : Item5Observation → ℂ)
    {κ b s C : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (h : ∀ e v w, ‖read (.bilinear e v w)‖ ≤ C) :
    jointSectorMass (kernel read 2) κ b s 2 0 ≤
      ENNReal.ofReal (3 * (Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * C) := by
  unfold jointSectorMass
  refine iSup_le fun y => ?_
  let E := pinnedSingletonEquiv y
  rw [← E.tsum_eq, tsum_fintype]
  let B := ENNReal.ofReal (b ^ 2 * C)
  have hlocal (p : Item5PinnedSources 0 y) (l : Fin 2 → JetLeg) :
      (∑' x : Fin 2 → Pt, ENNReal.ofReal
        (‖kernel read 2 (List.ofFn p.val) 2 l x‖ * (b ^ 2 / (2 : ℕ).factorial) *
          s ^ (-engineeringDimension 2 1) * s ^ jetWordOrder l *
          Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ p.val))))) ≤ B := by
    let e := p.val 0
    let x₀ : Fin 2 → Pt := fun _ => anchor e
    have hp : List.ofFn p.val = [e] := by rw [List.ofFn_succ]; rfl
    have hker : kernel read 2 [e] = sourceLocal e (fun v w => read (.bilinear e v w)) := rfl
    rw [hp, hker, tsum_eq_single x₀]
    · by_cases hl : (fun i => (l i).2) = (fun _ => JetMultiIndex.zero)
      · have hjet : jetWordOrder l = 0 := by
          unfold jetWordOrder
          simp only [show ∀ i, (l i).2 = JetMultiIndex.zero from congrFun hl,
            JetMultiIndex.order, JetMultiIndex.zero, Pi.zero_apply, Finset.sum_const_zero]
        have hdim : -engineeringDimension 2 1 = 0 := by norm_num [engineeringDimension]
        have hx : ∀ i j, Fin.append x₀ (anchor ∘ p.val) i =
            Fin.append x₀ (anchor ∘ p.val) j := by
          have hconst (i : Fin (2 + 1)) : Fin.append x₀ (anchor ∘ p.val) i = anchor e := by
            refine Fin.addCases (fun i => ?_) (fun i => ?_) i
            · simp [x₀]
            · have hi : i = 0 := by
                apply Fin.ext
                have hi := i.isLt
                change i.val = 0
                omega
              subst i
              rw [Fin.append_right]
              rfl
          exact fun i j => (hconst i).trans (hconst j).symm
        have hlen := conditionalRGPositionTreeLength_le_zero_of_diag s hx
        have hexp : Real.exp (κ * conditionalRGPositionTreeLength s
            (Fin.append x₀ (anchor ∘ p.val))) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hκ hlen)
        simp only [hjet, pow_zero, hdim, Real.rpow_zero, mul_one, Nat.factorial_two, Nat.cast_ofNat]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (2 * C * (b ^ 2 / 2)) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (item5_sourceLocal_norm_le e _ C (h e) l x₀) (by positivity)) hexp
              (Real.exp_nonneg _) (by positivity)
          _ = b ^ 2 * C := by ring
      · have hz : sourceLocal e (fun v w => read (.bilinear e v w)) 2 l x₀ = 0 :=
          item5_sourceLocal_eq_zero_of_unsupported e _ l x₀ (fun H => hl H.1)
        simp [hz]
    · intro x hx
      have hz : sourceLocal e (fun v w => read (.bilinear e v w)) 2 l x = 0 :=
        item5_sourceLocal_eq_zero_of_unsupported e _ l x (fun H => hx H.2)
      simp [hz]
  simp only [tsum_fintype (f := fun l : Fin 2 → JetLeg => _)]
  refine ((Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun l _ => hlocal (E d) l)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold B
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg 3)]
  congr 1
  ring

/-- Sum the chronological bilinear estimates on the original cutoff and
transport them to the joint sector. The address selector may charge any
of the recorded path segments and may require a tagged endpoint. -/
theorem weightedBilinear_le_of_switchMass {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff)
    {κ b τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hτ : 0 ≤ τ)
    (tag : List (Option ℕ) → Prop)
    (keep : ∀ o : Item5Observation, (addressChronological X Y j o).Ix → Prop)
    (path : ∀ o : Item5Observation, (addressChronological X Y j o).ConnectingSegments)
    (hkeep : ∀ o i, keep o i → tag ((addressChronological X Y j o).ordinaryEndpoints i))
    (cap : Option (Fin (j + 1)) → ℝ) (hcap : ∀ i, 0 ≤ cap i) :
    let old (i : Option (Fin (j + 1))) := i.elim X (fun k => X.replaceBefore Y k.val)
    let new (i : Option (Fin (j + 1))) := X.replaceBefore Y (i.elim 0 (fun k => k.val + 1))
    let weight := Item5AddressFamily.allSegmentsWeight D τ tag
    (∀ i e v w, ENNReal.ofReal (b ^ 2 / 2) *
      (addressBilinear (old i) (new i) j e v w).cutoffMass F weight ≤ ENNReal.ofReal (cap i)) →
    jointSectorMass (kernel (fun o =>
      ((addressChronological X Y j o).markedMass D F τ (keep o) (path o) : ℂ)) 2)
      κ b (infraredScale D.shell (j + 1)) 2 0 ≤
      ENNReal.ofReal (6 * (Fintype.card (Fin 2 → JetLeg) : ℝ) * ∑ i, cap i) := by
  intro old new weight hmass
  let C := ∑ i, cap i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hcap i
  let g := b ^ 2 / 2
  have hg : 0 < g := by unfold g; positivity
  let read (o : Item5Observation) : ℂ :=
    ((addressChronological X Y j o).markedMass D F τ (keep o) (path o) : ℂ)
  have hentry (e : CoefficientRgEdge) (v w : Fin 2) : ‖read (.bilinear e v w)‖ ≤ C / g := by
    let o : Item5Observation := .bilinear e v w
    let A := addressChronological X Y j o
    let value := A.markedMass D F τ (keep o) (path o)
    have hval : 0 ≤ value := by
      unfold value Item5AddressFamily.markedMass
      positivity
    have hsum : A.cutoffMass F weight =
        ∑ i : Option (Fin (j + 1)), (addressBilinear (old i) (new i) j e v w).cutoffMass F weight := by
      unfold A addressChronological
      rw [Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_congr rfl
      intro i _
      cases i <;> rfl
    have hweighted : ENNReal.ofReal (g * value) ≤ ENNReal.ofReal C := by
      rw [ENNReal.ofReal_mul hg.le]
      calc
        _ ≤ ENNReal.ofReal g * A.cutoffMass F weight := mul_le_mul_right
          (A.ofReal_markedMass_le_cutoffMass D F hτ tag (keep o) (path o) (hkeep o)) _
        _ ≤ _ := by
          rw [hsum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hcap i)]
          exact Finset.sum_le_sum fun i _ => hmass i e v w
    have hv : g * value ≤ C := (ENNReal.ofReal_le_ofReal_iff hC).mp hweighted
    change ‖(value : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg hval]
    exact (le_div_iff₀ hg).mpr (by rwa [mul_comm])
  refine (jointSectorMass_bilinear_le_of_entries read hκ hb.le (div_nonneg hC hg.le) hentry).trans_eq ?_
  congr 1
  unfold g C
  field_simp [hb.ne']
  ring

end TiltedIsing.Impl.RG.Packet3.Item5Observation
