-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeAllocatedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeColorMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedEngineering
import TiltedIsing.Impl.RG.JetKernelOneStepSelectedHistoryCount
import all TiltedIsing.Impl.RG.CoefficientRgSourceOutgoingWickRetained
import Mathlib.Tactic

/-! # Native mass at a fixed complete and retained degree profile -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem emittedNative_maskedRelativeMass_cast
    (U : SourceWord → Raw) {f f' m : ℕ} (h : f' = f)
    (pin : Fin f) (typ : Fin m → Fin 3) (κ s : ℝ)
    (P : (Fin f → JetLeg) → Prop) (P' : (Fin f' → JetLeg) → Prop)
    (hP : ∀ a : Fin f → JetLeg, P' (a ∘ Fin.cast h) ↔ P a) :
    let F (z : CorrectionRetainedWord pin m) :=
      if P (Prod.fst ∘ z.1.val) then correctionRelativeSourceMass U pin typ κ s z else 0
    let F' (z : CorrectionRetainedWord (Fin.cast h.symm pin) m) :=
      if P' (Prod.fst ∘ z.1.val) then
        correctionRelativeSourceMass U (Fin.cast h.symm pin) typ κ s z else 0
    Summable F → Summable F' ∧ (∑' z, F' z) = ∑' z, F z := by
  subst f'
  intro F F' hs
  have hEq : F' = F := by
    funext z
    have hP' := hP (Prod.fst ∘ z.1.val)
    simp only [Fin.cast_refl, Function.comp_id] at hP'
    simp only [F', F, hP']
    rfl
  rw [hEq]
  exact ⟨hs, rfl⟩

/-- When one retained selection is fixed, the canonical colour sum
charges each relative child word once and uses the history count of
the actual contracted complements. -/
theorem emittedNative_profileColor_mass_le_of_relativeChildren
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Ci Cg Cp ρ : ℝ}
    (G : SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp)
    (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (U : SourceWord → Raw)
    (hU : ∀ (t : Pt) w n a x,
      ‖U (w.map (fun f => (f.1 + selectedPatchFourierCoord t,f.2))) n a (fun j => x j+t)‖ =
        ‖U w n a x‖)
    {r m : ℕ} (degree retained : Fin (r+1) → ℕ)
    (S : JetKernelOneStepSelections (fun i => degree i + 2) retained)
    (typ : Fin m → Fin 3) (owner : Fin m → Fin (r+1))
    (count : Fin (r+1) → ℕ) (labels : ∀ i, Fin (count i) ≃ {j : Fin m // owner j = i})
    (hList : ∀ (v : Fin m → CoefficientRgEdge) i,
      List.ofFn (fun j => v (labels i j).val) =
        sourceAllocatedDirections owner v i) :
    let t (i : Fin (r+1)) := fun j => typ (labels i j).val
    let child (i : Fin (r+1)) := correctionRelativeSourceMass U (0 : Fin (degree i+2)) (t i) κ s
    (∀ i, Summable (child i)) →
    let D := JetKernelOneStepColorFiber degree retained S
    let datum (b : D) := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let pin (b : D) : Fin (datum b).external := ⟨0, lt_of_lt_of_le Nat.zero_lt_two (datum b).nonconstant⟩
    let row (b : D) := emittedNativeAllocatedDatumRow g U (datum b) (pin b) typ owner κ s
    let n := ∑ i, retained i
    let lineRatio := Ci / Cg
    let τ := Real.sqrt Cg / ρ
    (∀ b, Summable (row b)) ∧
    (∑ b, ∑' z, row b z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i+2-retained i)) : ℝ) *
      (s^2 / (ρ*Real.sqrt s)^n * lineRatio^r * ∏ i, τ^(degree i+2-retained i)) *
      ∏ i, ((ρ*Real.sqrt s)^(degree i+2) * (∑' z, child i z) / s^2) := by
  intro t child hChild D datum pin row n lineRatio τ
  have hs := G.scale_pos
  let f (i : Fin (r+1)) := degree i+2
  let masked (b : D) (i : Fin (r+1)) (z : CorrectionRetainedWord (0 : Fin (f i)) (count i)) :=
    if jetKernelOneStepWordColorMask (b.val i) (Prod.fst ∘ z.1.val) then child i z else 0
  have hMasked (b : D) (i : Fin (r+1)) : Summable (masked b i) :=
    (emittedNativeChild_colorPartition U (0 : Fin (degree i+2)) (t i) hs.le (hChild i)).1 _
  let K := (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i-retained i)) : ℝ) *
    (s^2 / (ρ*Real.sqrt s)^n * lineRatio^r * ∏ i, τ^(f i-retained i))
  let w (i : Fin (r+1)) := (ρ*Real.sqrt s)^(f i) / s^2
  have hK : 0 ≤ K := by unfold K lineRatio τ; positivity
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have hOne (b : D) : Summable (row b) ∧ (∑' z, row b z) ≤
      K * ∏ i, w i * ∑' z, masked b i z := by
    let d := datum b
    let start (i : Fin (r+1)) : Fin (d.family.words i).length :=
      Fin.cast (d.length i).symm (0 : Fin (f i))
    have hCast (i : Fin (r+1)) := emittedNative_maskedRelativeMass_cast U (d.length i)
      (0 : Fin (f i)) (t i) κ s (jetKernelOneStepWordColorMask (b.val i)) (d.mask i)
      (d.mask_original i) (hMasked b i)
    have hb := emittedNativeAllocatedDatumRow_mass_le_of_relativeChildren G U hU d (pin b)
      typ owner count labels hList start (fun i => (hCast i).1)
    let J := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let M (i : Fin (r+1)) := ∑' z : CorrectionRetainedWord (start i) (count i),
      if d.mask i (Prod.fst ∘ z.1.val) then correctionRelativeSourceMass U (start i) (t i) κ s z
      else 0
    have hM : M = fun i => ∑' z, masked b i z := funext fun i => (hCast i).2
    have hb' : Summable (row b) ∧ (∑' z, row b z) ≤
        (Fintype.card J : ℝ) * ((Cg*s)^(d.pairs-r) * (Ci*s)^r * (∏ i, M i) / (s^2)^r) := hb
    rw [hM] at hb'
    refine ⟨hb'.1, hb'.2.trans ?_⟩
    by_cases hJ : Nonempty J
    · obtain ⟨hist⟩ := hJ
      have hq := wickHistory_arity_le_pairs d hist
      have hdn : d.external = n := d.external_eq
      have htot : ∑ i, f i = d.pairs + d.pairs + n := d.total_degree.trans (by rw [hdn])
      have hrle (i) : retained i ≤ f i := by
        rw [← (S i).property]
        exact (S i).val.card_le_univ.trans_eq (Fintype.card_fin _)
      have hrem : (∑ i, (f i - retained i)) = d.pairs+d.pairs := by
        have he : (∑ i, (f i - retained i)) + n = ∑ i, f i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hrle i))
        omega
      have hCount : (Fintype.card J : ℝ) ≤
          Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i-retained i)) := by
        rw [← Nat.card_eq_fintype_card]
        have hc := jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex
        have he : (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
            Sum.elim d.family.blackVertex d.family.whiteVertex j = v}) =
            (fun i => f i-retained i) := funext d.capacity
        have hTree := congrArg (fun c : Fin (r+1) → ℕ =>
          Nat.card (JetKernelOneStepAssignedWickTrees c)) he
        exact_mod_cast hc.trans_eq hTree
      have hMasked₀ (i) (z) : 0 ≤ masked b i z := by
        unfold masked child correctionRelativeSourceMass correctionRetainedWordWeight
        split_ifs <;> positivity
      have hprod₀ : 0 ≤ ∏ i, ∑' z, masked b i z :=
        Finset.prod_nonneg fun i _ => tsum_nonneg (hMasked₀ i)
      refine (mul_le_mul_of_nonneg_right hCount (by positivity)).trans_eq ?_
      have hprod : ∏ i, w i = (ρ*Real.sqrt s)^(d.pairs+d.pairs+n) / (s^2)^(r+1) := by
        unfold w
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, htot,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      let H : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i-retained i))
      let M₀ := ∏ i, ∑' z, masked b i z
      let P₀ := (Cg*s)^(d.pairs-r) * (Ci*s)^r / (s^2)^r
      have hE := emittedField_engineeringFactor (n := n) hq hρ hs hCg (Cint := Ci)
      calc
        _ = H * P₀ * M₀ := by unfold P₀ M₀ H; ring
        _ = H * (s^2 / (ρ*Real.sqrt s)^n * lineRatio^r * τ^(d.pairs+d.pairs)) *
            ((∏ i, w i) * M₀) := by
          rw [hprod]
          change _ = H * (s^2 / (ρ*Real.sqrt s)^n * (Ci/Cg)^r *
            (Real.sqrt Cg/ρ)^(d.pairs+d.pairs)) * _
          rw [← hE]
          have hbase : (ρ * Real.sqrt s)^(d.pairs+d.pairs+n) ≠ 0 := by positivity
          have hscale : (s^2)^(r+1) ≠ 0 := by positivity
          unfold P₀
          field_simp
        _ = _ := by
          unfold K H M₀
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hrem]
    · let : IsEmpty J := not_nonempty_iff.mp hJ
      rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]
      exact mul_nonneg hK (Finset.prod_nonneg fun i _ =>
        mul_nonneg (hw i) (tsum_nonneg fun z => by
          unfold masked child correctionRelativeSourceMass correctionRetainedWordWeight
          split_ifs <;> positivity))
  refine ⟨fun b => (hOne b).1, ?_⟩
  refine (Finset.sum_le_sum fun b _ => (hOne b).2).trans ?_
  have hChildEq (i : Fin (r+1)) :
      ((ρ * Real.sqrt s)^(degree i+2) * (∑' z, child i z) / s^2) =
        w i * ∑' z, child i z := by
    unfold w f
    ring
  change (∑ b, K * ∏ i, w i * ∑' z, masked b i z) ≤
    K * ∏ i, ((ρ * Real.sqrt s)^(degree i+2) * (∑' z, child i z) / s^2)
  simp only [hChildEq, Finset.prod_mul_distrib, ← Finset.mul_sum, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (Finset.prod_nonneg fun i _ => hw i))
  exact emittedNativeChild_colorFiber_mass_le U degree retained S count t hs.le hChild

end TiltedIsing.Impl.RG.Packet3

